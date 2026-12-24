import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Threshold-16 Reduction Closing `n ≤ 81` and `n ≥ 105`

Unconditional closure of all orders `n ≤ 81` and all orders `n ≥ 105` for `Erdos151.H n = 16`
in the lone-edge branch `R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H3` (`16 ≤ Erdos151.H n`), reducing
it to two strictly simpler hypotheses:
- `H1`: lone-edge `H(n) = 16` restricted to the 23 finite orders `82 ≤ n ≤ 104`;
- `H2`: lone-edge `17 ≤ Erdos151.H n`.

Mathematical & formalization credits:
- Lower bound `R(3, 16) ≥ 82` (`n ≤ 81` closed): symmetry-reduced pure-kernel certificate on
  Exoo's 81-vertex 14-regular Cayley graph on `ℤ/27ℤ × ℤ/3ℤ` (`3-16-81-1`, using vertex-transitivity
  and an order-6 stabilizer in `Aut(ℤ/27ℤ × ℤ/3ℤ)`).
- Upper bound `n ≥ 105` closed: augmented pivot-charge + rank-inequality + non-8-regular core
  method, `exists_selected_host`, `outsider_deficit`, `rebate`, and pure-extra switching due to
  `@Exten298` (PR 20460 / 46596), with core self-contained Lean 4 graph, incidence-rank, 8-vertex
  link-form, small-Ramsey, and pivot-loss modules adapted from `@volcase` (`R3.H3.lean`), scaled
  to threshold `16` (`cap = 15`) with `ramsey26`/`ramsey36` bounds, `rebate_at_fourteen`
  (`allowance16 14 = 58`), and a certificate-free pure-extra exchange proof eliminating the
  single surviving order-105 exception (`c = 9, d = 15, |P| = 6, budget ≤ 3`).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

section
namespace Erdos151Threshold16

private def Free {V : Type} (E : V → V → Prop) (l : List V) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, E a b → ∃ z, E a z ∧ E b z) ∧
  (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, E a b → E a c → ¬ E b c)

private def Eligible {V : Type} (E : V → V → Prop) (l : List V) (x : V) : Prop :=
  (∀ a ∈ l, E x a → ∃ z, E x z ∧ E a z) ∧
  (∀ a ∈ l, ∀ b ∈ l, E x a → E x b → ¬ E a b)

private theorem freeCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) {l : List V} {x : V}
    (base : Free E l) (eligible : Eligible E l x) : Free E (x :: l) := by
  constructor
  · intro a ha b hb edge
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact False.elim (irr _ edge)
    · exact eligible.1 _ inB edge
    · obtain ⟨z,hb,ha'⟩ := eligible.1 _ inA (symm edge)
      exact ⟨z,ha',hb⟩
    · exact base.1 a inA b inB edge
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB <;>
      rcases List.mem_cons.mp hc with rfl | inC
    · exact irr _ ab
    · exact irr _ ab
    · exact irr _ ac
    · exact eligible.2 b inB c inC ab ac bc
    · exact irr _ bc
    · exact eligible.2 a inA c inC (symm ab) bc ac
    · exact eligible.2 a inA b inB (symm ac) (symm bc) ab
    · exact base.2 a inA b inB c inC ab ac bc

private theorem eligibleCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) {l : List V} {x y : V}
    (ok : Eligible E l x) (pair : E x y → ∃ z, E x z ∧ E y z)
    (tri : ∀ a ∈ l, E x y → E x a → ¬ E y a) : Eligible E (y :: l) x := by
  constructor
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact pair
    · exact ok.1 a ha
  · intro a ha b hb xa xb ab
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact irr _ ab
    · exact tri b inB xa xb ab
    · exact tri a inA xb xa (symm ab)
    · exact ok.2 a inA b inB xa xb ab

/-- A regular helper `w` and two pivot representatives would add three
vertices after deleting two. An exact representative `u` has no neighbors
among the retained labels. Only a bare representative edge can block this. -/
private theorem regularForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (u v w : V)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length + 2)
    (distinct : (v :: u :: w :: r).Nodup) (base : Free E r)
    (uOK : Eligible E r u) (vOK : Eligible E r v) (wOK : Eligible E r w)
    (uw : ¬ E u w) (vw : ¬ E v w) (exactU : ∀ a ∈ r, ¬ E u a) :
    E v u ∧ ¬ ∃ z, E v z ∧ E u z := by
  classical
  apply Classical.byContradiction
  intro nonbare
  have witnessed : E v u → ∃ z, E v z ∧ E u z := by
    intro h; apply Classical.byContradiction; exact fun hn => nonbare ⟨h,hn⟩
  have addW := freeCons (E := E) symm irr base wOK
  have u1 := eligibleCons (E := E) symm irr uOK (fun e => False.elim (uw e))
      (fun _ _ e => False.elim (uw e))
  have v1 := eligibleCons (E := E) symm irr vOK (fun e => False.elim (vw e))
      (fun _ _ e => False.elim (vw e))
  have v2 := eligibleCons (E := E) symm irr v1 witnessed (by
    intro a ha _ _; rcases List.mem_cons.mp ha with rfl | ha
    · exact uw
    · exact exactU _ ha)
  have h := cap _ distinct (freeCons (E := E) symm irr (freeCons (E := E) symm irr addW u1) v2)
  simp at h

/-- Simultaneously adjoin pairwise nonadjacent outsiders, each of which is
eligible on the retained anchors. The helper can be one of the outsiders. -/
private theorem appendIndependent {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r w : List V)
    (base : Free E r) (ok : ∀ x ∈ w, Eligible E r x)
    (indep : ∀ x ∈ w, ∀ y ∈ w, ¬ E x y) : Free E (w ++ r) := by
  induction w with
  | nil => exact base
  | cons x w ih =>
    have tail := ih (fun a ha => ok a (by simp [ha]))
      (fun a ha b hb => indep a (by simp [ha]) b (by simp [hb]))
    have xOK := ok x (by simp)
    have ne : ∀ a ∈ w, ¬ E x a := fun a ha => indep x (by simp) a (by simp [ha])
    apply freeCons (E := E) symm irr tail
    constructor
    · intro a ha edge; rcases List.mem_append.mp ha with inW | inR
      · exact False.elim (ne a inW edge)
      · exact xOK.1 a inR edge
    · intro a ha b hb xa xb ab
      rcases List.mem_append.mp ha with inW | inR
      · exact ne a inW xa
      rcases List.mem_append.mp hb with inW | inR'
      · exact ne b inW xb
      · exact xOK.2 a inR b inR' xa xb ab

private theorem independentFree {V : Type} {E : V → V → Prop} {r : List V}
    (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b) : Free E r := by
  constructor
  · intro a ha b hb ab; exact False.elim (indep a ha b hb ab)
  · intro a ha b hb _ _ ab; exact False.elim (indep a ha b hb ab)

/-- An outsider to an independent set attaining the safe-set cap has a
bare neighbor there. Applied to a pure extra's neighborhood, this gives
the helper required for every core--extra pair. -/
private theorem independentForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (x : V)
    (nd : r.Nodup) (out : x ∉ r) (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length) :
    ∃ a ∈ r, E x a ∧ ¬ ∃ z, E x z ∧ E a z := by
  classical
  apply Classical.byContradiction
  intro none
  have eligible : Eligible E r x := by
    constructor
    · intro a ha edge; apply Classical.byContradiction
      exact fun h => none ⟨a,ha,edge,h⟩
    · intro a ha b hb _ _; exact indep a ha b hb
  have h := cap (x :: r) (List.nodup_cons.mpr ⟨out,nd⟩)
    (freeCons (E := E) symm irr (independentFree indep) eligible)
  simp only [List.length_cons] at h; omega

/-- If two outsiders have only a common deleted anchor as their possible
bare neighbor, their bare spokes make them nonadjacent, and both enter.
In a pure neighborhood this forbids two missing helper pairs at one extra. -/
private theorem uniqueBareCollision {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (v x y : V)
    (distinct : (x :: y :: r).Nodup) (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b)
    (noCommon : ∀ z, E v z → ¬ E x z) (vy : E v y)
    (xEdges : ∀ a ∈ r, E x a → ∃ z, E x z ∧ E a z)
    (yEdges : ∀ a ∈ r, E y a → ∃ z, E y z ∧ E a z)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length + 1) : False := by
  have xy : ¬ E x y := noCommon y vy
  have xOK : Eligible E r x := ⟨xEdges,fun a ha b hb _ _ => indep a ha b hb⟩
  have yOK : Eligible E r y := ⟨yEdges,fun a ha b hb _ _ => indep a ha b hb⟩
  have newX := eligibleCons (E := E) symm irr xOK (fun e => False.elim (xy e))
    (fun _ _ e => False.elim (xy e))
  have f := freeCons (E := E) symm irr (freeCons (E := E) symm irr (independentFree indep) yOK) newX
  have h := cap _ distinct f
  simp only [List.length_cons] at h; omega

/-- A sole exact core representative `t` has no neighbor among retained
anchors. A blocking edge from it to the independent representatives and
helper must be bare. This is the exchange rule used in the marker certificate. -/
private theorem soleCoreBlocks {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r w : List V) (t : V)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ (w ++ r).length)
    (distinct : (t :: (w ++ r)).Nodup) (base : Free E r)
    (ok : ∀ x ∈ w, Eligible E r x) (indep : ∀ x ∈ w, ∀ y ∈ w, ¬ E x y)
    (miss : ∀ a ∈ r, ¬ E t a) : ∃ x ∈ w, E t x ∧ ¬ ∃ z, E t z ∧ E x z := by
  classical
  apply Classical.byContradiction
  intro none
  have tOK : Eligible E (w ++ r) t := by
    constructor
    · intro a ha ta; rcases List.mem_append.mp ha with inW | inR
      · apply Classical.byContradiction
        exact fun h => none ⟨a,inW,ta,h⟩
      · exact False.elim (miss a inR ta)
    · intro a ha b hb ta tb ab
      rcases List.mem_append.mp ha with aw | ar <;> rcases List.mem_append.mp hb with bw | br
      · exact indep a aw b bw ab
      · exact miss b br tb
      · exact miss a ar ta
      · exact miss b br tb
  have result := freeCons (E := E) symm irr (appendIndependent (E := E) symm irr r w base ok indep) tOK
  have bad := cap _ distinct result
  simp only [List.length_cons] at bad
  omega



private structure Center where
  coreDegree : Nat
  ambientDegree : Nat
  linkEdges : Nat

private def allowance16 (d : Nat) : Nat :=
  if d = 9 then 204 else if d = 10 then 171 else if d = 11 then 141
  else if d = 12 then 113 else if d = 13 then 86 else if d = 14 then 58 else 30

/-- The unique positive-surplus exception for orders n >= 105 at threshold 16:
order 105, core degree 9, ambient degree 15, at least 14 core-link edges. -/
private def Exceptional105 (n : Nat) (p : Center) : Prop :=
  n = 105 ∧ p.coreDegree = 9 ∧ p.ambientDegree = 15 ∧ 14 ≤ p.linkEdges

private theorem centerBound16 {n : Nat} (p : Center) (order : 105 ≤ n)
    (coreMin : 8 ≤ p.coreDegree) (sub : p.coreDegree ≤ p.ambientDegree)
    (maxDeg : p.ambientDegree ≤ 15) (eight : p.coreDegree = 8 → p.linkEdges ≤ 12)
    (pivot : 9 ≤ p.ambientDegree → 2*p.linkEdges + 7*p.coreDegree + 4*(n-1-p.ambientDegree)
      ≤ 28*p.ambientDegree + allowance16 p.ambientDegree)
    (excluded : ¬ Exceptional105 n p) :
    2*p.linkEdges ≤ 3*p.coreDegree ∧ (2*p.linkEdges = 3*p.coreDegree → p.coreDegree = 8) := by
  rcases p with ⟨c,d,e⟩
  simp only [Exceptional105] at *
  by_cases hc : c = 8
  · have := eight hc; omega
  · have hd : d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
    have budget := pivot (by omega)
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allowance16] at budget <;> omega

private theorem centerContradiction (centers : List Center)
    (rank : (centers.map (fun p => 3*p.coreDegree)).sum ≤ (centers.map (fun p => 2*p.linkEdges)).sum)
    (someOther : ∃ p ∈ centers, p.coreDegree ≠ 8)
    (localBound : ∀ p ∈ centers, 2*p.linkEdges ≤ 3*p.coreDegree ∧
      (2*p.linkEdges = 3*p.coreDegree → p.coreDegree = 8)) : False := by
  have sumBound : ∀ l : List Center, (∀ p ∈ l, 2*p.linkEdges ≤ 3*p.coreDegree) →
      (l.map (fun p => 2*p.linkEdges)).sum ≤ (l.map (fun p => 3*p.coreDegree)).sum := by
    intro l h
    induction l with
    | nil => simp
    | cons x xs ih =>
      have head := h x (by simp)
      have tail := ih (fun p hp => h p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons]; omega
  induction centers with
  | nil => simp at someOther
  | cons x xs ih =>
    obtain ⟨p,hp,hne⟩ := someOther
    have head := localBound x (by simp)
    have tail := fun p (hp : p ∈ xs) => localBound p (by simp [hp])
    simp only [List.map_cons, List.sum_cons] at rank
    rcases List.mem_cons.mp hp with rfl | hp
    · have hsum := sumBound xs (fun v hv => (tail v hv).1)
      have strict : 2*p.linkEdges < 3*p.coreDegree := by
        have := head.2; omega
      omega
    · apply ih (by omega) ⟨p,hp,hne⟩ tail



end Erdos151Threshold16
end

section
namespace Erdos151GraphRows

private def Bare {V : Type} (E : V → V → Prop) (w x : V) : Prop :=
  E w x ∧ ¬ ∃ z, E w z ∧ E x z

end Erdos151GraphRows
end

section
namespace Erdos151PivotLoss
noncomputable section
open Erdos151Threshold16
open Erdos151GraphRows (Bare)

variable {V : Type} {E : V → V → Prop}

private def total (xs : List V) (f : V → Nat) : Nat := (xs.map f).sum

@[simp] private theorem total_nil (f : V → Nat) : total [] f = 0 := rfl
@[simp] private theorem total_cons (x : V) (xs : List V) (f : V → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

private theorem total_le {xs : List V} {f g : V → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem total_add (xs : List V) (f g : V → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih]; omega

private theorem total_const (xs : List V) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

private theorem total_swap {W : Type} (xs : List V) (ys : List W) (f : V → W → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons,ih,total_add]

private noncomputable def select (xs : List V) (p : V → Prop) : List V := by
  classical exact xs.filter (fun x => decide (p x))

@[simp] private theorem mem_select {xs : List V} {p : V → Prop} {x : V} :
    x ∈ select xs p ↔ x ∈ xs ∧ p x := by classical simp [select]

private theorem total_select (xs : List V) (p : V → Prop) (f : V → Nat)
    (zero : ∀ x ∈ xs, ¬ p x → f x = 0) : total xs f = total (select xs p) f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have ht := ih (fun a ha => zero a (by simp [ha]))
    by_cases h : p x
    · simpa [select,h] using congrArg (f x + ·) ht
    · simpa [select,h,zero x (by simp) h] using ht

private def nbrs (E : V → V → Prop) (S : List V) (x : V) := select S (E x)

private def cost (E : V → V → Prop) (S : List V) (x : V) : Nat :=
  let ns := nbrs E S x
  ns.length + (select ns (Bare E x)).length

private def Clear (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  (∀ a ∈ ns, a ≠ s → ¬ Bare E x a) ∧
  (∀ a ∈ ns, a ≠ s → ∀ b ∈ ns, b ≠ s → ¬ E a b)

private def Exact (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s ∧ ∀ a ∈ ns, a = s

private def Strong (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s ∨ ∀ a ∈ ns, a ≠ s → E s a

private noncomputable def weight (E : V → V → Prop) (ns : List V) (x s : V) : Nat := by
  classical
  exact if s ∈ ns ∧ Clear E ns x s then
    if Exact E ns x s then 4 else if Strong E ns x s then 2 else 1 else 0

private def charge (E : V → V → Prop) (S : List V) (x s : V) :=
  weight E (nbrs E S x) x s

private theorem positive_iff (ns : List V) (x s : V) :
    0 < weight E ns x s ↔ s ∈ ns ∧ Clear E ns x s := by
  classical
  unfold weight
  split <;> rename_i h
  · simp only [h]; split <;> first | decide | split <;> decide
  · simp [h]

private theorem eligible_of_clear {S : List V} {x s : V} (cl : Clear E (nbrs E S x) x s) :
    Eligible E (select S (· ≠ s)) x := by
  classical
  constructor
  · intro a ha edge
    obtain ⟨inside,ne⟩ := mem_select.mp ha
    exact Classical.byContradiction (fun no =>
      cl.1 a (mem_select.mpr ⟨inside,edge⟩) ne ⟨edge,no⟩)
  · intro a ha b hb ea eb
    obtain ⟨ma,na⟩ := mem_select.mp ha
    obtain ⟨mb,nb⟩ := mem_select.mp hb
    exact cl.2 a (mem_select.mpr ⟨ma,ea⟩) na b (mem_select.mpr ⟨mb,eb⟩) nb

private theorem obstruction_of_ineligible {S : List V} {x : V} (bad : ¬ Eligible E S x) :
    (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b) := by
  classical
  apply Classical.byContradiction
  intro none
  apply bad
  constructor
  · intro a ha edge
    exact Classical.byContradiction (fun no =>
      none (.inl ⟨a, mem_select.mpr ⟨ha,edge⟩, edge,no⟩))
  · intro a ha b hb ea eb ab
    exact none (.inr ⟨a,mem_select.mpr ⟨ha,ea⟩,b,mem_select.mpr ⟨hb,eb⟩,ab⟩)

/-- The safe-set cap forces an actual obstruction in every exterior row. -/
private theorem row_obstruction (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x ∉ S)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ S.length) :
    (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b) := by
  apply obstruction_of_ineligible
  intro ok
  have h := cap _ (List.nodup_cons.mpr ⟨out,nd⟩) (freeCons (E := E) symm irr safe ok)
  simp at h

private theorem small_row (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (ns : List V) (x : V) (nd : ns.Nodup)
    (tri : ∀ a ∈ ns, ∀ b ∈ ns, ∀ c ∈ ns, E a b → E a c → ¬ E b c)
    (bad : (∃ a ∈ ns, Bare E x a) ∨ (∃ a ∈ ns, ∃ b ∈ ns, E a b)) :
    2 * (4 - (ns.length + (select ns (Bare E x)).length)) ≤ total ns (weight E ns x) := by
  classical
  by_cases high : 4 ≤ ns.length + (select ns (Bare E x)).length
  · have : 4 - (ns.length + (select ns (Bare E x)).length) = 0 := by omega
    simp [this]
  obtain _ | ⟨a,tail⟩ := ns
  · simp at bad
  obtain _ | ⟨b,tail⟩ := tail
  · have bare : Bare E x a := by simpa [irr] using bad
    simp [select,weight,Clear,Exact,bare]
  obtain _ | ⟨c,tail⟩ := tail
  · have ne : a ≠ b := by simpa using nd
    have rev : E b a ↔ E a b := ⟨symm,symm⟩
    by_cases ba : Bare E x a <;> by_cases bb : Bare E x b <;> by_cases ab : E a b <;>
      simp_all [select,weight,Clear,Exact,Strong,Ne.symm ne]
  obtain _ | ⟨d,tail⟩ := tail
  · have nab : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nac : a ≠ c := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [h])
    have rab : E b a ↔ E a b := ⟨symm,symm⟩
    have rac : E c a ↔ E a c := ⟨symm,symm⟩
    have rbc : E c b ↔ E b c := ⟨symm,symm⟩
    have noTri := tri a (by simp) b (by simp) c (by simp)
    have none : ¬ Bare E x a ∧ ¬ Bare E x b ∧ ¬ Bare E x c := by
      by_cases ha : Bare E x a <;> by_cases hb : Bare E x b <;> by_cases hc : Bare E x c <;>
        simp_all [select]
    obtain ⟨ba,bb,bc⟩ := none
    by_cases ab : E a b <;> by_cases ac : E a c <;> by_cases ed : E b c <;>
      simp_all [select,weight,Clear,Strong,Exact,Ne.symm nab,Ne.symm nac,Ne.symm nbc]
  · simp at high; omega

/-- Each outsider pays its entire positive deficit from actual possible
one-pivot exchanges. A two- or three-neighbor row is handled explicitly. -/
private theorem deficit_of_obstruction (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup)
    (bad : (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b)) :
    2 * (4 - cost E S x) ≤ total S (charge E S x) := by
  classical
  have hn : (nbrs E S x).Nodup := nd.sublist List.filter_sublist
  have ht := small_row (E := E) symm irr (nbrs E S x) x hn
    (fun a ha b hb c hc => safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1)
    bad
  rw [total_select S (E x) _ (by
    intro a _ na
    have : a ∉ nbrs E S x := fun h => na (mem_select.mp h).2
    simp [charge,weight,this])]
  exact ht

private theorem row_deficit (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x ∉ S)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ S.length) :
    2 * (4 - cost E S x) ≤ total S (charge E S x) :=
  deficit_of_obstruction (E := E) symm irr safe nd (row_obstruction (E := E) symm irr safe nd out cap)

private structure Neighborhood (E : V → V → Prop) (S X : List V) (capacity : Nat := S.length) : Prop where
  symm : ∀ {a b}, E a b → E b a
  irr : ∀ a, ¬ E a a
  four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b
  distinct : S.Nodup
  distinctOutside : X.Nodup
  exterior : ∀ x ∈ X, x ∉ S
  safe : Free E S
  cap : ∀ l, l.Nodup → Free E l → l.length ≤ capacity

private theorem free_of_common_center {v : V} {S : List V}
    (symm : ∀ {a b}, E a b → E b a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (spokes : ∀ a ∈ S, E a v) : Free E S := by
  exact ⟨fun a ha b hb _ => ⟨v,spokes a ha,spokes b hb⟩,
    fun a ha b hb c hc => four (symm (spokes a ha)) (symm (spokes b hb)) (symm (spokes c hc))⟩

/-- Every open neighborhood is safe, so its size is bounded by the safe-set cap. -/
private theorem Neighborhood.degree_le_cap {S X world : List V} {k : Nat}
    (G : Neighborhood E S X k) (distinct : world.Nodup) (s : V) :
    (nbrs E world s).length ≤ k :=
  G.cap _ (distinct.sublist List.filter_sublist) (free_of_common_center (E := E) G.symm G.four
    (fun _ hx => G.symm (mem_select.mp hx).2))


/-- Any safe list of size at least fourteen supplies its first fourteen
vertices. The neighborhood used as a starting set may be smaller. -/
private theorem neighborhood_under_no_sixteen {v : V} {S X : List V}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S ++ X)).Nodup) (spokes : ∀ a ∈ S, E a v)
    (no : ¬ ∃ L : List V, L.Nodup ∧ L.length = 16 ∧ Free E L) : Neighborhood E S X 15 := by
  have partition := List.nodup_append.mp (List.nodup_cons.mp world).2
  have safe := free_of_common_center (E := E) symm four spokes
  refine ⟨symm,irr,four,partition.1,partition.2.1,
    fun x hx hs => partition.2.2 x hs x hx rfl,safe,?_⟩
  intro L nd free
  apply Nat.le_of_not_gt; intro large
  let T := L.take 16
  have sub {x : V} (h : x ∈ T) : x ∈ L := List.mem_of_mem_take h
  have len : T.length = 16 := by simp [T,List.length_take,Nat.min_eq_left (show 16 ≤ L.length by omega)]
  exact no ⟨T,nd.sublist (List.take_sublist ..),len,
    fun a ha b hb => free.1 a (sub ha) b (sub hb),
    fun a ha b hb c hc => free.2 a (sub ha) b (sub hb) c (sub hc)⟩

private theorem neighborhood_of_no_sixteen {v : V} {S X : List V}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S ++ X)).Nodup) (fifteen : S.length = 15) (spokes : ∀ a ∈ S, E a v)
    (no : ¬ ∃ L : List V, L.Nodup ∧ L.length = 16 ∧ Free E L) : Neighborhood E S X := by
  rw [fifteen]
  exact neighborhood_under_no_sixteen (E := E) symm irr four world spokes no


private def Full (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, Exact E (nbrs E S x) x s

private def Active (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, 0 < charge E S x s

private def Pure (E : V → V → Prop) (s : V) := ∀ x, E x s → Bare E x s

private theorem select_omit_length {S : List V} (nd : S.Nodup) {s : V} (hs : s ∈ S) :
    (select S (· ≠ s)).length + 1 = S.length := by
  classical
  have same : select S (· ≠ s) = S.erase s := by
    rw [nd.erase_eq_filter]; unfold select
    apply List.filter_congr; intro x _; by_cases h : x = s <;> simp [h]
  have nonempty := List.length_pos_of_mem hs
  rw [same,List.length_erase_of_mem hs]; omega

/-- Two distinct outsiders that both fit after dropping one pivot must
be adjacent. Neither can have a bare spoke or have all remaining
neighbors adjacent to the pivot. In each such case both would fit. -/
private theorem participant_pair {S X : List V} (G : Neighborhood E S X) {s x y : V}
    (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (px : 0 < charge E S x s) (py : 0 < charge E S y s) :
    E x y ∧ ¬ Strong E (nbrs E S x) x s := by
  classical
  obtain ⟨xs,cx⟩ := (positive_iff (E := E) _ _ _).mp px
  obtain ⟨ys,cy⟩ := (positive_iff (E := E) _ _ _).mp py
  have ex := (mem_select.mp xs).2
  have ey := (mem_select.mp ys).2
  let kept := select S (· ≠ s)
  have has {a : V} (h : a ∈ kept) : a ∈ S ∧ a ≠ s := mem_select.mp h
  have safe : Free E kept := ⟨fun a ha b hb => G.safe.1 a (has ha).1 b (has hb).1,
    fun a ha b hb c hc => G.safe.2 a (has ha).1 b (has hb).1 c (has hc).1⟩
  have nd : kept.Nodup := G.distinct.sublist List.filter_sublist
  have fresh {w : V} (hw : w ∈ X) : w ∉ kept := fun h => G.exterior w hw (has h).1
  have nd2 : (x :: y :: kept).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,fresh hx],List.nodup_cons.mpr ⟨fresh hy,nd⟩⟩
  have impossible (noTri : ∀ a ∈ kept, E x y → E x a → ¬ E y a) : False := by
    have yok := freeCons (E := E) G.symm G.irr safe (eligible_of_clear cy)
    have xok := eligibleCons (E := E) G.symm G.irr (eligible_of_clear cx)
      (fun _ => ⟨s,ex,ey⟩) noTri
    have bound := G.cap _ nd2 (freeCons (E := E) G.symm G.irr yok xok)
    have len := select_omit_length G.distinct hs
    change kept.length + 1 = S.length at len
    simp only [List.length_cons] at bound; omega
  constructor
  · exact Classical.byContradiction (fun no => impossible (fun _ _ e => False.elim (no e)))
  · intro strong
    apply impossible
    intro a ha xy xa ya
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm ey⟩
    · have sa := joined a (mem_select.mpr ⟨(has ha).1,xa⟩) (has ha).2
      exact G.four (G.symm ex) (G.symm ey) sa xy xa ya

private theorem weight_le (ns : List V) (x s : V) :
    weight E ns x s ≤ 4 ∧ (¬ Exact E ns x s → weight E ns x s ≤ 2) ∧
    (¬ Strong E ns x s → weight E ns x s ≤ 1) := by
  classical
  have h : Exact E ns x s → Strong E ns x s := fun ex => .inl ex.1
  unfold weight
  split <;> (first | split <;> (first | split | skip) | skip) <;> simp_all

/-- Every pivot has load at most two units. A pivot with no singleton
bare representative loses at least one unit; an inactive pivot loses two. -/
private theorem pivot_caps {S X : List V} (G : Neighborhood E S X) {s : V} (hs : s ∈ S) :
    let load := total X (fun x => charge E S x s)
    load ≤ 4 ∧ (¬ Full E S X s → load ≤ 2) ∧ (¬ Active E S X s → load = 0) := by
  classical
  let part := select X (fun x => 0 < charge E S x s)
  have elem {x : V} (h : x ∈ part) : x ∈ X ∧ 0 < charge E S x s := mem_select.mp h
  have distinct : part.Nodup := G.distinctOutside.sublist List.filter_sublist
  have adjacent {x y : V} (hx : x ∈ part) (hy : y ∈ part) (ne : x ≠ y) :=
    participant_pair G hs (elem hx).1 (elem hy).1 ne (elem hx).2 (elem hy).2
  have spoke {x : V} (hx : x ∈ part) : E s x := G.symm
    (mem_select.mp ((positive_iff (E := E) _ _ _).mp (elem hx).2).1).2
  have eq := total_select X (fun x => 0 < charge E S x s) (fun x => charge E S x s)
    (fun _ _ hn => by omega)
  change _ = total part _ at eq
  dsimp only; rw [eq]
  cases h : part with
  | nil => simp
  | cons x tail =>
    have hx : x ∈ part := by simp [h]
    have active : Active E S X s := ⟨x,(elem hx).1,(elem hx).2⟩
    cases ht : tail with
    | nil =>
      have lim := weight_le (E := E) (nbrs E S x) x s
      simpa [active,charge] using And.intro lim.1
        (fun (no : ¬ Full E S X s) => lim.2.1 (fun ex => no ⟨x,(elem hx).1,ex⟩))
    | cons y rest =>
      have hy : y ∈ part := by simp [h,ht]
      have nd : (x :: y :: rest).Nodup := by simpa [h,ht] using distinct
      have xy : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      cases hr : rest with
      | nil =>
        have wx := (weight_le (E := E) (nbrs E S x) x s).2.2 (adjacent hx hy xy).2
        have wy := (weight_le (E := E) (nbrs E S y) y s).2.2 (adjacent hy hx xy.symm).2
        simp [charge,active]; omega
      | cons z more =>
        have hz : z ∈ part := by simp [h,ht,hr]
        have xz : x ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [hr,e])
        have yz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [hr,e])
        exact False.elim (G.four (spoke hx) (spoke hy) (spoke hz)
          (adjacent hx hy xy).1 (adjacent hx hz xz).1 (adjacent hy hz yz).1)

/-- An active pure pivot has a unique participant, with a bare spoke and
an eligible exchange. An exact representative has no other anchor neighbor. -/
private theorem pure_representative {S X : List V} (G : Neighborhood E S X) {s : V}
    (hs : s ∈ S) (pure : Pure E s) (active : Active E S X s) :
    ∃ x ∈ X, Bare E x s ∧ Eligible E (select S (· ≠ s)) x ∧
      ∀ y ∈ X, 0 < charge E S y s → y = x := by
  classical
  obtain ⟨x,hx,px⟩ := active
  obtain ⟨xs,clear⟩ := (positive_iff (E := E) _ _ _).mp px
  have bare := pure x (mem_select.mp xs).2
  refine ⟨x,hx,bare,eligible_of_clear clear,?_⟩
  intro y hy py
  exact Classical.byContradiction (fun ne =>
    (participant_pair G hs hx hy (Ne.symm ne) px py).2 (.inl bare))

private def flag (p : Prop) : Nat := by classical exact if p then 1 else 0

@[simp] private theorem total_append (xs ys : List V) (f : V → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total,List.sum_append]

private theorem total_scale (xs : List V) (k : Nat) (f : V → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem total_flag (xs : List V) (p : V → Prop) :
    total xs (fun x => flag (p x)) = (select xs p).length := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,flag,h,Nat.add_comm] at ih ⊢ <;> exact ih

private theorem select_mono {xs : List V} {p q : V → Prop} (incl : ∀ x, p x → q x) :
    (select xs p).length ≤ (select xs q).length := by
  rw [← total_flag,← total_flag]
  apply total_le
  intro x _; classical
  by_cases h : p x
  · simp [flag,h,incl x h]
  · simp [flag,h]

private theorem cost_counts (S : List V) (x : V) :
    cost E S x = total S (fun s => flag (E x s)) + total S (fun s => flag (Bare E x s)) := by
  classical
  rw [total_flag,total_flag]
  change (select S (E x)).length + (select (select S (E x)) (Bare E x)).length =
    (select S (E x)).length + (select S (Bare E x)).length
  apply congrArg ((select S (E x)).length + ·)
  unfold select; rw [List.filter_filter]; apply congrArg List.length; apply List.filter_congr
  intro s _; by_cases h : Bare E x s <;> first | simp [h,h.1] | simp [h]

private theorem transpose_counts {R : V → V → Prop} (symm : ∀ {x y}, R x y → R y x)
    (S X : List V) :
    total X (fun x => total S (fun s => flag (R x s))) =
      total S (fun s => (select X (R s)).length) := by
  rw [total_swap]
  apply Nat.le_antisymm
  all_goals
    apply total_le; intro s _
    rw [← total_flag]
    apply total_le; intro x _
    have h : R x s ↔ R s x := ⟨symm,symm⟩
    rw [h]

private theorem total_cost_by_anchor (symm : ∀ {x y}, E x y → E y x) (S X : List V) :
    total X (cost E S) = total S (fun s => (nbrs E X s).length) +
      total S (fun s => (select X (Bare E s)).length) := by
  have per : cost E S = fun x => total S (fun s => flag (E x s)) + total S (fun s => flag (Bare E x s)) :=
    funext (cost_counts S)
  rw [per,total_add,transpose_counts (R := E) symm,
    transpose_counts (R := Bare E) (fun h => ⟨symm h.1, fun ⟨z,ey,ex⟩ => h.2 ⟨z,ex,ey⟩⟩)]
  rfl



private theorem exterior_degree15 {v s : V} (S X : List V) (spoke : E s v)
    (degree : (nbrs E (v :: (S ++ X)) s).length ≤ 15) :
    (nbrs E X s).length + (nbrs E S s).length ≤ 14 := by
  classical
  simp [nbrs,select,spoke] at degree
  dsimp [nbrs,select]; omega

/-- Number of incident edges that belong to at least one triangle. -/
private def nonbareDegree (E : V → V → Prop) (world : List V) (s : V) : Nat :=
  (select world (fun y => E s y ∧ ¬ Bare E s y)).length

private theorem bare_exterior_add_nonbare {v s : V} (S X : List V) :
    (select X (Bare E s)).length + nonbareDegree E (v :: (S ++ X)) s ≤
      (nbrs E (v :: (S ++ X)) s).length := by
  classical
  let world := v :: (S ++ X)
  have splitEdge : total world (fun y => flag (Bare E s y) + flag (E s y ∧ ¬ Bare E s y)) ≤
      total world (fun y => flag (E s y)) := by
    apply total_le; intro y _
    by_cases b : Bare E s y
    · simp [flag,b,b.1]
    · simp [flag,b]
  rw [total_add,total_flag,total_flag,total_flag] at splitEdge
  have small : (select X (Bare E s)).length ≤ (select world (Bare E s)).length := by
    dsimp [world,select]; by_cases h : Bare E s v <;> simp [h]; omega
  change (select X (Bare E s)).length + (select world _).length ≤ (select world (E s)).length
  omega



private theorem core_bare15 {v s : V} (S X : List V)
    (degree : (nbrs E (v :: (S ++ X)) s).length ≤ 15)
    (nonbare : 8 ≤ (select (v :: (S ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length) :
    (select X (Bare E s)).length ≤ 7 := by
  have bound := bare_exterior_add_nonbare (E := E) (v := v) (s := s) S X
  change 8 ≤ nonbareDegree E (v :: (S ++ X)) s at nonbare
  omega

private def degreeGap15 (E : V → V → Prop) (world : List V) (p : V) : Nat :=
  15 - (nbrs E world p).length

private theorem total_cost_with_nonbare_degrees_105 {A P X : List V} {v : V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (sixP : P.length = 6)
    (spoke : ∀ s ∈ A ++ P, E s v)
    (degree : ∀ s ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) s).length ≤ 15)
    (coreNonbare : ∀ s ∈ A, 8 ≤
      (select (v :: ((A ++ P) ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length)
    (link : 28 ≤ total (A ++ P) (fun s => (nbrs E (A ++ P) s).length)) :
    let S := A ++ P
    let world := v :: (S ++ X)
    total X (cost E S) + 2 * total P (degreeGap15 E world) +
      total P (fun p => nonbareDegree E world p - 1) ≤ 329 := by
  classical
  let S := A ++ P
  let gap := degreeGap15 E (v :: (S ++ X))
  let paid := fun s => nonbareDegree E (v :: (S ++ X)) s - 1
  have ord (s : V) (hs : s ∈ S) :
      (nbrs E X s).length + (nbrs E S s).length + gap s ≤ 14 := by
    have d := degree s hs
    change (nbrs E (v :: (S ++ X)) s).length ≤ 15 at d
    simp [gap,degreeGap15,nbrs,select,spoke s hs] at d ⊢
    omega
  have bare7 (s : V) (hs : s ∈ A) : (select X (Bare E s)).length ≤ 7 :=
    core_bare15 S X (degree s (List.mem_append_left _ hs)) (coreNonbare s hs)
  have bare14 (s : V) (hs : s ∈ P) : (select X (Bare E s)).length + gap s + paid s ≤ 14 := by
    have o := ord s (List.mem_append_right _ hs)
    have b := select_mono (xs := X) (p := Bare E s) (q := E s) (fun _ h => h.1)
    change (select X (Bare E s)).length ≤ (nbrs E X s).length at b
    have d := degree s (List.mem_append_right _ hs)
    change (nbrs E (v :: (S ++ X)) s).length ≤ 15 at d
    have counts := bare_exterior_add_nonbare (E := E) (v := v) (s := s) S X
    dsimp only [paid,gap,degreeGap15] at o ⊢
    omega
  have o := total_le (xs := S) (g := fun _ => 14) ord
  rw [total_add,total_add,total_const] at o
  have b₁ := total_le (xs := A) (g := fun _ => 7) bare7
  have b₂ := total_le (xs := P) (g := fun _ => 14) bare14
  rw [total_const,nine] at b₁
  rw [total_add,total_add,total_const,sixP] at b₂
  have sl : S.length = 15 := by simp [S,nine,sixP]
  rw [sl] at o
  have splitGap : total S gap = total A gap + total P gap := total_append A P gap
  have calcCost := total_cost_by_anchor (E := E) G.symm S X
  change _ = total S (fun s => (nbrs E X s).length) +
    total (A ++ P) (fun s => (select X (Bare E s)).length) at calcCost
  rw [total_append A P (fun s => (select X (Bare E s)).length)] at calcCost
  change 28 ≤ total S (fun s => (nbrs E S s).length) at link
  change total X (cost E S) + 2 * total P gap + total P paid ≤ 329
  omega

private def excess (E : V → V → Prop) (S X : List V) := total X (fun x => cost E S x - 4)
private def nonexact (E : V → V → Prop) (S X A : List V) :=
  (select A (fun a => ¬ Full E S X a)).length
private def inactive (E : V → V → Prop) (S X P : List V) :=
  (select P (fun p => ¬ Active E S X p)).length

private theorem loss_from_total_cost_105 {A P X : List V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (sixP : P.length = 6) (outside : X.length = 89) :
    let S := A ++ P
    326 + excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ total X (cost E S) := by
  classical
  let S := A ++ P
  let load := fun s => total X (fun x => charge E S x s)
  have core (a : V) (ha : a ∈ A) :
      load a + 2 * flag (¬ Full E S X a) ≤ 4 := by
    obtain ⟨small,smaller,_⟩ := pivot_caps G (List.mem_append_left _ ha)
    by_cases h : Full E S X a
    · simpa [flag,h,load,S] using small
    · have t := smaller h; simp [flag,h,load,S] at *; omega
  have extra (p : V) (hp : p ∈ P) :
      load p + 4 * flag (¬ Active E S X p) ≤ 4 := by
    obtain ⟨small,_,zero⟩ := pivot_caps G (List.mem_append_right _ hp)
    by_cases h : Active E S X p
    · simpa [flag,h,load,S] using small
    · have t : load p = 0 := zero h
      simp [flag,h,t]
  have ca := total_le (xs := A) (g := fun _ => 4) core
  have cp := total_le (xs := P) (g := fun _ => 4) extra
  rw [total_add,total_scale,total_flag,total_const,nine] at ca
  rw [total_add,total_scale,total_flag,total_const,sixP] at cp
  have row (x : V) (hx : x ∈ X) :
      8 + 2 * (cost E S x - 4) ≤ 2 * cost E S x + total S (charge E S x) := by
    have h := row_deficit (E := E) G.symm G.irr G.safe G.distinct (G.exterior _ hx) G.cap
    change 2 * (4 - cost E S x) ≤ total S (charge E S x) at h
    omega
  have allRows := total_le (xs := X) row
  rw [total_add,total_add,total_const,outside,total_scale,total_scale,total_swap] at allRows
  change _ ≤ _ + total (A ++ P) load at allRows
  rw [total_append] at allRows
  change 326 + total X (fun x => cost E S x - 4) + (select A (fun a => ¬ Full E S X a)).length +
    2 * (select P (fun p => ¬ Active E S X p)).length ≤ total X (cost E S)
  omega


end
end Erdos151PivotLoss
end

section
namespace Erdos151MarkerExchange
open Erdos151Threshold16
open Erdos151GraphRows (Bare)
open Erdos151PivotLoss
noncomputable section
variable {V : Type} {E : V → V → Prop}

private def rep (E : V → V → Prop) (S X : List V) (s : V) : V := by
  classical
  exact if f : Full E S X s then Classical.choose f else
    if a : Active E S X s then Classical.choose a else s

private theorem exact_rep {S X : List V} {s : V} (f : Full E S X s) :
    rep E S X s ∈ X ∧ Exact E (nbrs E S (rep E S X s)) (rep E S X s) s := by
  classical
  simpa [rep,f] using Classical.choose_spec f

private theorem exact_clear {S : List V} {s x : V} (hs : s ∈ S)
    (ex : Exact E (nbrs E S x) x s) : 0 < charge E S x s := by
  apply (positive_iff _ _ _).mpr
  exact ⟨mem_select.mpr ⟨hs,ex.1.1⟩, fun a ha ne => False.elim (ne (ex.2 _ ha)),
    fun a ha ne => False.elim (ne (ex.2 _ ha))⟩

private theorem full_active {S X : List V} {s : V} (hs : s ∈ S) (full : Full E S X s) :
    Active E S X s := by
  obtain ⟨x,hx,ex⟩ := full
  exact ⟨x,hx,exact_clear hs ex⟩

private theorem active_rep {S X : List V} {s : V} (hs : s ∈ S) (a : Active E S X s) :
    rep E S X s ∈ X ∧ 0 < charge E S (rep E S X s) s := by
  classical
  by_cases h : Full E S X s
  · obtain ⟨out,ex⟩ := exact_rep h
    exact ⟨out,exact_clear hs ex⟩
  · simpa [rep,h,a] using Classical.choose_spec a

private def Reaches (E : V → V → Prop) (S X : List V) (marker s : V) : Prop :=
  Full E S X s ∧ Bare E marker (rep E S X s)


private theorem total_split (xs : List V) (p : V → Prop) (f : V → Nat) :
    total (select xs p) f + total (select xs (fun x => ¬ p x)) f = total xs f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,h] at * <;> omega

private theorem length_split (xs : List V) (p : V → Prop) :
    (select xs p).length + (select xs (fun x => ¬ p x)).length = xs.length := by
  simpa [total_const] using total_split xs p (fun _ => 1)

private theorem one_card {xs : List V} (nd : xs.Nodup) (y : V) :
    (select xs (fun x => x = y)).length ≤ 1 := by
  classical
  have same : select xs (fun x => x = y) = xs.filter (· == y) := by
    unfold select; apply List.filter_congr; intro x _; by_cases h : x = y <;> simp [h]
  rw [same,← List.count_eq_length_filter]
  exact (List.nodup_iff_count.mp nd) y

private theorem total_mem {xs : List V} {x : V} (mem : x ∈ xs) (f : V → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · have := ih h; simp only [total_cons]; omega

private theorem flag_mem {xs : List V} {x : V} {p : V → Prop} (hx : x ∈ xs) (yes : p x) :
    1 ≤ total xs (fun y => flag (p y)) := by
  simpa [flag,yes] using total_mem hx (fun y => flag (p y))

private theorem of_short {xs : List V} (len : xs.length ≤ 1) {a b : V} (ha : a ∈ xs) (hb : b ∈ xs) :
    a = b := by
  cases xs with
  | nil => simp at ha
  | cons c tail =>
    cases tail with
    | nil => simp_all
    | cons d more => simp at len

private theorem bare_symm (symm : ∀ {a b}, E a b → E b a) {a b : V}
    (h : Bare E a b) : Bare E b a := ⟨symm h.1,fun ⟨z,bz,az⟩ => h.2 ⟨z,az,bz⟩⟩


private theorem low_cost_eligible {S : List V} {w : V} (irr : ∀ a, ¬ E a a)
    (low : cost E S w ≤ 1) : Eligible E S w := by
  classical
  let ns := nbrs E S w
  change ns.length + (select ns (Bare E w)).length ≤ 1 at low
  constructor
  · intro a ha wa
    apply Classical.byContradiction
    intro no
    have h₁ : a ∈ ns := mem_select.mpr ⟨ha,wa⟩
    have h₂ : a ∈ select ns (Bare E w) := mem_select.mpr ⟨h₁,wa,no⟩
    have := List.length_pos_of_mem h₁; have := List.length_pos_of_mem h₂; omega
  · intro a ha b hb wa wb
    have eq := of_short (xs := ns) (by omega) (mem_select.mpr ⟨ha,wa⟩) (mem_select.mpr ⟨hb,wb⟩)
    rw [eq]; exact irr b

private theorem regular_after_drops {S D : List V} {w : V} (irr : ∀ a, ¬ E a a)
    (dS : S.Nodup) (dD : D.Nodup) (sub : ∀ a ∈ D, a ∈ S) (bare : ∀ a ∈ D, Bare E w a)
    (small : cost E S w ≤ 2 * D.length + 1) :
    let R := select S (fun a => a ∉ D)
    R.length + D.length = S.length ∧ Eligible E R w := by
  classical
  let K := select S (fun a => a ∈ D)
  let R := select S (fun a => a ∉ D)
  have ndK : K.Nodup := dS.sublist List.filter_sublist
  have perm : K.Perm D := (List.perm_ext_iff_of_nodup ndK dD).mpr (fun a => by
    constructor
    · exact fun h => (mem_select.mp h).2
    · exact fun h => mem_select.mpr ⟨sub a h,h⟩)
  have lens := length_split S (fun a => a ∈ D)
  change K.length + R.length = S.length at lens
  have klen := perm.length_eq
  refine ⟨by change R.length + D.length = S.length; omega,low_cost_eligible irr ?_⟩
  let edge := fun a => flag (E w a)
  let heavy := fun a => flag (Bare E w a)
  have same (f : V → Nat) (h : ∀ a ∈ K, 1 ≤ f a) : D.length ≤ total K f := by
    have t := total_le h; simpa [total_const,klen] using t
  have edges := same edge (fun a ha => by simp [edge,flag,(bare a (mem_select.mp ha).2).1])
  have bares := same heavy (fun a ha => by simp [heavy,flag,bare a (mem_select.mp ha).2])
  have e := total_split S (fun a => a ∈ D) edge
  have b := total_split S (fun a => a ∈ D) heavy
  change total K edge + total R edge = total S edge at e
  change total K heavy + total R heavy = total S heavy at b
  rw [cost_counts] at small ⊢
  change total S edge + total S heavy ≤ _ at small
  change total R edge + total R heavy ≤ 1
  omega

private theorem eligible_subset {S R : List V} {x : V} (ok : Eligible E S x)
    (sub : ∀ b ∈ R, b ∈ S) : Eligible E R x :=
  ⟨fun a ha => ok.1 a (sub a ha),fun a ha b hb => ok.2 a (sub a ha) b (sub b hb)⟩

private theorem free_subset {S R : List V} (safe : Free E S) (sub : ∀ b ∈ R, b ∈ S) :
    Free E R := ⟨fun a ha b hb => safe.1 a (sub a ha) b (sub b hb),
      fun a ha b hb c hc => safe.2 a (sub a ha) b (sub b hb) c (sub c hc)⟩

/-- For a missing marker--core edge, *every* exterior vertex bare to
both anchors must be heavy. The predicate uses the actual graph edges. -/
private theorem miss_requires_heavy {S X : List V} (G : Neighborhood E S X) {p a w : V}
    (hp : p ∈ S) (ha : a ∈ S) (ne : p ≠ a) (pure : Pure E p)
    (act : Active E S X p) (full : Full E S X a) (hw : w ∈ X)
    (wp : Bare E w p) (wa : Bare E w a)
    (miss : ¬ Reaches E S X (rep E S X p) a) : 6 ≤ cost E S w := by
  classical
  apply Nat.le_of_not_gt
  intro light
  let D := [p,a]
  let R := select S (fun s => s ∉ D)
  let u := rep E S X a
  let t := rep E S X p
  have dD : D.Nodup := by simp [D,ne]
  have sub : ∀ s ∈ D, s ∈ S := by simp [D,hp,ha]
  have bs : ∀ s ∈ D, Bare E w s := by simp [D,wp,wa]
  obtain ⟨len,wOK⟩ := regular_after_drops G.irr G.distinct dD sub bs (by simp [D]; omega)
  change R.length + 2 = S.length at len
  change Eligible E R w at wOK
  have inside {s : V} (h : s ∈ R) : s ∈ S ∧ s ≠ p ∧ s ≠ a := by
    simpa [R,D] using h
  have Rnd : R.Nodup := G.distinct.sublist List.filter_sublist
  obtain ⟨hu,ex⟩ := exact_rep full
  obtain ⟨ht,positive⟩ := active_rep hp act
  obtain ⟨tp,clear⟩ := (positive_iff (E := E) _ _ _).mp positive
  change u ∈ X at hu
  change t ∈ X at ht
  change Clear E (nbrs E S t) t p at clear
  have bt : Bare E t p := pure t (mem_select.mp tp).2
  have uOnly {b : V} (hb : b ∈ S) (ub : E u b) : b = a := ex.2 b (mem_select.mpr ⟨hb,ub⟩)
  have tu : t ≠ u := fun eq => ne (uOnly hp (eq ▸ bt.1))
  have uw : u ≠ w := fun eq => ne (uOnly hp (eq ▸ wp.1))
  have tw : t ≠ w := by
    intro eq
    have ta : E t a := eq ▸ wa.1
    exact clear.1 a (mem_select.mpr ⟨ha,ta⟩) ne.symm (eq ▸ wa)
  have fresh {x : V} (hx : x ∈ X) : x ∉ R := fun h => G.exterior x hx (inside h).1
  have nd : (t :: u :: w :: R).Nodup := by
    simp [Rnd,tu,uw,tw,fresh ht,fresh hu,fresh hw]
  have uIso : ∀ s ∈ R, ¬ E u s := fun s h e => (inside h).2.2 (uOnly (inside h).1 e)
  have uOK : Eligible E R u := ⟨fun s h e => False.elim (uIso s h e),
    fun s h _ _ e => False.elim (uIso s h e)⟩
  have tOK : Eligible E R t := eligible_subset (eligible_of_clear clear)
    (fun s h => mem_select.mpr ⟨(inside h).1,(inside h).2.1⟩)
  have forced := regularForcesBare (E := E) G.symm G.irr R u t w (fun l nd fr => len ▸ G.cap l nd fr)
    nd (free_subset G.safe (fun _ h => (inside h).1)) uOK tOK wOK
    (fun e => wa.2 ⟨u,G.symm e,G.symm ex.1.1⟩)
    (fun e => wp.2 ⟨t,G.symm e,G.symm bt.1⟩) uIso
  exact miss ⟨full,forced⟩

/-- In a pure degree-twelve neighborhood, the independent-set cap supplies
an exterior common bare helper for each nonbare core spoke. -/
private theorem pure_core_helper {S X : List V} (G : Neighborhood E S X) {v p s : V}
    (nd : (v :: (S ++ X)).Nodup) (hp : p ∈ S) (hs : s ∈ S)
    (spokes : ∀ a ∈ S, E a v) (pure : Pure E p) (coreSpoke : ¬ Bare E s v)
    (deg : (nbrs E (v :: (S ++ X)) p).length = S.length) :
    ∃ w ∈ X, Bare E w p ∧ Bare E w s := by
  classical
  let N := nbrs E (v :: (S ++ X)) p
  have ndN : N.Nodup := nd.sublist List.filter_sublist
  have noS {a : V} (ha : a ∈ S) : ¬ E p a := fun pa =>
    (pure v (G.symm (spokes p hp))).2 ⟨a,G.symm (spokes a ha),pa⟩
  have notIn : s ∉ N := fun h => noS hs (mem_select.mp h).2
  have ind : ∀ a ∈ N, ∀ b ∈ N, ¬ E a b := fun a ha b hb ab =>
    (pure a (G.symm (mem_select.mp ha).2)).2 ⟨b,ab,(mem_select.mp hb).2⟩
  obtain ⟨w,hw,bare⟩ := independentForcesBare (E := E) G.symm G.irr N s ndN notIn ind
    (fun l ld fr => deg.symm ▸ G.cap l ld fr)
  obtain ⟨mem,pw⟩ := mem_select.mp hw
  have outside : w ∈ X := by
    rcases List.mem_cons.mp mem with rfl | other
    · exact False.elim (coreSpoke bare)
    rcases List.mem_append.mp other with kept | out
    · exact False.elim (noS kept pw)
    · exact out
  exact ⟨w,outside,pure w (G.symm pw),bare_symm (E := E) G.symm bare⟩


private theorem total_eq {xs : List V} {f g : V → Nat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_le (fun x hx => Nat.le_of_eq (eq x hx)))
    (total_le (fun x hx => Nat.le_of_eq (eq x hx).symm))


private def hits (E : V → V → Prop) (w : V) (L : List V) :=
  total L (fun a => flag (Bare E w a))

private theorem weighted_hits {A P : List V} (w : V) :
    2 * (hits E w A + hits E w P) ≤ cost E (A ++ P) w := by
  classical
  have sub := total_le (xs := A ++ P) (f := fun a => flag (Bare E w a))
    (g := fun a => flag (E w a)) (fun a _ => by
      by_cases b : Bare E w a
      · simp [flag,b,b.1]
      · simp [flag,b])
  rw [cost_counts]
  change 2 * (total A _ + total P _) ≤ _
  rw [← total_append]
  omega

end
end Erdos151MarkerExchange
end

section
namespace Erdos151FourteenPivots
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}

private def Single (E : V → V → Prop) (S : List V) (x s : V) : Prop :=
  s ∈ nbrs E S x ∧ ∀ t ∈ nbrs E S x, t = s

private def points (E : V → V → Prop) (S : List V) (x s : V) : Nat := by
  classical exact if Single E S x s then 4 else charge E S x s

private def Double (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Single E S x s ∧ Single E S y s

private theorem Single.strong {x s : V} (h : Single E S x s) : Strong E (nbrs E S x) x s :=
  Or.inr (fun a ha ne => False.elim (ne (h.2 a ha)))

private theorem points_bounds {x s : V} :
    points E S x s ≤ 4 ∧ (¬ Single E S x s → points E S x s ≤ 2) ∧
      (¬ Strong E (nbrs E S x) x s → points E S x s ≤ 1) := by
  classical
  have old := weight_le (E := E) (nbrs E S x) x s
  by_cases h : Single E S x s
  · simp [points,h,h.strong]
  · by_cases mem : s ∈ nbrs E S x
    · have no : ¬ Exact E (nbrs E S x) x s := fun ex => h ⟨mem,ex.2⟩
      simp only [points,if_neg h,charge]
      exact ⟨old.1,fun _ => old.2.1 no,old.2.2⟩
    · simp [points,h,charge,weight,mem]

private theorem positive_info {x s : V} (pos : 0 < points E S x s) :
    s ∈ nbrs E S x ∧ Clear E (nbrs E S x) x s := by
  classical
  by_cases h : Single E S x s
  · exact ⟨h.1,fun a ha ne => False.elim (ne (h.2 a ha)),
      fun a ha ne => False.elim (ne (h.2 a ha))⟩
  · exact (positive_iff (E := E) _ _ _).mp (by simpa [points,h,charge] using pos)

private theorem charged_row (G : Neighborhood E S X 15) {x : V} (hit : ∃ s ∈ S, E x s) :
    2 * (4 - cost E S x) ≤ total S (points E S x) + 2 * flag (Eligible E S x) := by
  classical
  have upgraded := total_le (xs := S) (f := charge E S x) (g := points E S x) (by
    intro s _; by_cases h : Single E S x s
    · simpa only [points,if_pos h,charge] using (weight_le (E := E) (nbrs E S x) x s).1
    · simp [points,h])
  by_cases ok : Eligible E S x
  · let N := nbrs E S x
    obtain ⟨s,hs,edge⟩ := hit
    have mem : s ∈ N := mem_select.mpr ⟨hs,edge⟩
    have size : N.length ≤ cost E S x := Nat.le_add_right ..
    have count : N.length ≤ total S (points E S x) := by
      have per (t : V) (ht : t ∈ S) : flag (E x t) ≤ points E S x t := by
        by_cases xt : E x t
        · have tm : t ∈ N := mem_select.mpr ⟨ht,xt⟩
          have clear : Clear E N x t := ⟨fun a ha _ b => b.2 (ok.1 a (mem_select.mp ha).1 b.1),
            fun a ha _ b hb _ => ok.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1
              (mem_select.mp ha).2 (mem_select.mp hb).2⟩
          have pos := (positive_iff (E := E) N x t).mpr ⟨tm,clear⟩
          by_cases single : Single E S x t
          · simp [flag,xt,points,single]
          · simp only [flag,if_pos xt,points,if_neg single,charge]
            change 1 ≤ weight E N x t
            omega
        · simp [flag,xt]
      change (select S (E x)).length ≤ total S (points E S x)
      simpa only [total_flag] using total_le (xs := S) per
    by_cases one : N.length ≤ 1
    · have single : Single E S x s := ⟨mem,fun t ht => of_short one ht mem⟩
      have bound := total_mem hs (points E S x)
      have eq : points E S x s = 4 := by simp [points,single]
      have pos := List.length_pos_of_mem mem
      rw [eq] at bound
      simp only [flag,if_pos ok]; omega
    · simp only [flag,if_pos ok]; omega
  · have pay := deficit_of_obstruction (E := E) G.symm G.irr G.safe G.distinct (obstruction_of_ineligible ok)
    omega

private def PairOK (E : V → V → Prop) (S : List V) (s x y : V) : Prop :=
  Strong E (nbrs E S x) x s ∨ Strong E (nbrs E S y) y s ∨ ¬ E x y

/-- Three positive participants can join after deleting their shared
pivot if every adjacent pair includes a strong participant. -/
private theorem no_three (G : Neighborhood E S X 15) (twelve : S.length = 14)
    {s x y z : V} (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (px : 0 < points E S x s) (py : 0 < points E S y s) (pz : 0 < points E S z s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pairXY : PairOK E S s x y) (pairXZ : PairOK E S s x z) (pairYZ : PairOK E S s y z) : False := by
  classical
  let R := select S (· ≠ s)
  have spoke {a : V} (pa : 0 < points E S a s) : E a s := (mem_select.mp (positive_info pa).1).2
  have ok {a : V} (pa : 0 < points E S a s) : Eligible E R a := eligible_of_clear (positive_info pa).2
  have common {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) :
      E a b → ∃ t, E a t ∧ E b t := fun _ => ⟨s,spoke pa,spoke pb⟩
  have strongTriangle {a b t : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s)
      (strong : Strong E (nbrs E S a) a s) (ht : t ∈ R) (ab : E a b) (at' : E a t) (bt : E b t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨b,ab,G.symm (spoke pb)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke pa)) (G.symm (spoke pb)) (joined t (mem_select.mpr ⟨ts,at'⟩) ne) ab at' bt
  have mix {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) (h : PairOK E S s a b) :
      ∀ t ∈ R, E a b → E a t → ¬ E b t := by
    intro t ht ab ea eb; rcases h with sa | sb | no
    · exact strongTriangle pa pb sa ht ab ea eb
    · exact strongTriangle pb pa sb ht (G.symm ab) eb ea
    · exact no ab
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,
    fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safeZ := freeCons (E := E) G.symm G.irr safeR (ok pz)
  have yOK := eligibleCons (E := E) G.symm G.irr (ok py) (common py pz) (mix py pz pairYZ)
  have xOK := eligibleCons (E := E) G.symm G.irr (ok px) (common px pz) (mix px pz pairXZ)
  have xAll := eligibleCons (E := E) G.symm G.irr xOK (common px py) (by
    intro t ht ab at' bt
    rcases List.mem_cons.mp ht with rfl | h
    · exact G.four (G.symm (spoke px)) (G.symm (spoke py)) (G.symm (spoke pz)) ab at' bt
    · exact mix px py pairXY t h ab at' bt)
  have safe := freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr safeZ yOK) xAll
  have ndR : R.Nodup := G.distinct.sublist List.filter_sublist
  have out {a : V} (ha : a ∈ X) : a ∉ R := fun h => G.exterior a ha (mem_select.mp h).1
  have nd : (x :: y :: z :: R).Nodup := by simp [xy,xz,yz,out hx,out hy,out hz,ndR]
  have limit := G.cap _ nd safe
  have len := select_omit_length G.distinct hs
  change R.length + 1 = S.length at len
  simp only [List.length_cons] at limit; omega

/-- If no three distinct members can be picked, a nodup list has size
at most two. -/
private theorem at_most_two {L : List V} (nd : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → False) : L.length ≤ 2 := by
  match L with
  | a :: b :: c :: tail =>
    have ab : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have ac : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
    exact False.elim (h a (by simp) b (by simp) c (by simp) ab ac bc)
  | [] | [_] | [_,_] => simp

private theorem ramsey_six {L : List V} (nd : L.Nodup)
    (tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, E a b → E a c → ¬ E b c)
    (ind : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → ¬ E a b → ¬ E a c → ¬ E b c → False) :
    L.length ≤ 5 := by
  classical
  cases L with
  | nil => simp
  | cons a tail =>
    have dt := (List.nodup_cons.mp nd).2
    have ha : a ∈ a :: tail := by simp
    have inside {b : V} (hb : b ∈ tail) : b ∈ a :: tail := List.mem_cons_of_mem _ hb
    have ne {b : V} (hb : b ∈ tail) : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hb)
    let N := select tail (E a)
    let M := select tail (fun b => ¬ E a b)
    have near {b : V} (hb : b ∈ N) := mem_select.mp hb
    have far {b : V} (hb : b ∈ M) := mem_select.mp hb
    have noEdge {b c : V} (hb : b ∈ N) (hc : c ∈ N) := tri a ha b (inside (near hb).1)
      c (inside (near hc).1) (near hb).2 (near hc).2
    have nle := at_most_two (L := N) (dt.sublist List.filter_sublist)
      (fun b hb c hc d hd bc bd cd => ind b (inside (near hb).1) c (inside (near hc).1)
        d (inside (near hd).1) bc bd cd (noEdge hb hc) (noEdge hb hd) (noEdge hc hd))
    have edge {b c : V} (hb : b ∈ M) (hc : c ∈ M) (bc : b ≠ c) : E b c := by
      apply Classical.byContradiction; intro no
      exact ind a ha b (inside (far hb).1) c (inside (far hc).1) (ne (far hb).1) (ne (far hc).1) bc
        (far hb).2 (far hc).2 no
    have mle := at_most_two (L := M) (dt.sublist List.filter_sublist)
      (fun b hb c hc d hd bc bd cd => tri b (inside (far hb).1) c (inside (far hc).1)
        d (inside (far hd).1) (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
    have sum := length_split tail (E a)
    change N.length + M.length = tail.length at sum
    simp only [List.length_cons]; omega

/-- Four units of load are possible only with two singleton outsiders.
Without that pair the load is at most three units. -/
private theorem pivot_capacity (G : Neighborhood E S X 15) (twelve : S.length = 14) {s : V} (hs : s ∈ S) :
    let load := total X (fun x => points E S x s)
    load ≤ 8 ∧ (¬ Double E S X s → load ≤ 6) := by
  classical
  let f := fun x => points E S x s
  let D := select X (fun x => 0 < f x)
  have norm : total X f = total D f := total_select X _ f (fun _ _ h => by omega)
  have info {a : V} (ha : a ∈ D) : a ∈ X ∧ 0 < points E S a s := mem_select.mp ha
  have nd : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have forbid {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :=
    no_three G twelve hs (info ha).1 (info hb).1 (info hc).1 (info ha).2 (info hb).2 (info hc).2
  have spoke {a : V} (ha : a ∈ D) : E s a := G.symm (mem_select.mp (positive_info (info ha).2).1).2
  have tri {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :=
    G.four (spoke ha) (spoke hb) (spoke hc)
  change total X f ≤ 8 ∧ (¬ Double E S X s → total X f ≤ 6)
  rw [norm]
  have cap4 (a : V) : f a ≤ 4 := points_bounds.1
  by_cases small : D.length ≤ 2
  · have upper := total_le (xs := D) (fun a _ => cap4 a)
    rw [total_const] at upper
    refine ⟨by omega,?_⟩
    intro no
    cases hd : D with
    | nil => simp
    | cons a tail =>
      cases ht : tail with
      | nil => simpa using Nat.le_trans (cap4 a) (by decide : 4 ≤ 6)
      | cons b rest =>
        have eq : rest = [] := by
          have len : rest.length = 0 := by simp only [hd,ht,List.length_cons] at small; omega
          exact List.length_eq_zero_iff.mp len
        subst rest
        have ha : a ∈ D := by simp [hd]
        have hb : b ∈ D := by simp [hd,ht]
        have ab : a ≠ b := by simpa [hd,ht] using nd
        have low : f a ≤ 2 ∨ f b ≤ 2 := by
          by_cases sa : Single E S a s
          · exact .inr (points_bounds.2.1 (fun sb => no ⟨a,(info ha).1,b,(info hb).1,ab,sa,sb⟩))
          · exact .inl (points_bounds.2.1 sa)
        have := cap4 a; have := cap4 b
        simp only [total_cons,total_nil,Nat.add_zero]; omega
  have bound : total D f ≤ 6 := by
    by_cases someStrong : ∃ a ∈ D, Strong E (nbrs E S a) a s
    · obtain ⟨a,ha,strong⟩ := someStrong
      let R := select D (· ≠ a)
      have inR {b : V} (hb : b ∈ R) : b ∈ D ∧ b ≠ a := mem_select.mp hb
      have ndR : R.Nodup := nd.sublist List.filter_sublist
      have edge {b c : V} (hb : b ∈ R) (hc : c ∈ R) (bc : b ≠ c) : E b c := by
        apply Classical.byContradiction; intro no
        exact forbid ha (inR hb).1 (inR hc).1 (inR hb).2.symm (inR hc).2.symm bc
          (.inl strong) (.inl strong) (.inr (.inr no))
      have rsize := at_most_two ndR (fun b hb c hc d hd bc bd cd =>
        tri (inR hb).1 (inR hc).1 (inR hd).1 (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
      have rl := select_omit_length nd ha
      change R.length + 1 = D.length at rl
      have weak {b : V} (hb : b ∈ R) : ¬ Strong E (nbrs E S b) b s := by
        intro strongB
        have len := select_omit_length ndR hb
        obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (l := select R (· ≠ b)) (by
          intro empty; rw [empty] at len; simp only [List.length_nil] at len; omega)
        obtain ⟨cR,cb⟩ := mem_select.mp hc
        exact forbid ha (inR hb).1 (inR cR).1 (inR hb).2.symm (inR cR).2.symm cb.symm
          (.inl strong) (.inl strong) (.inl strongB)
      have estimate (b : V) (hb : b ∈ D) : f b ≤ 1 + 3 * flag (b = a) := by
        by_cases eq : b = a
        · simpa [flag,eq] using cap4 a
        · simpa [flag,eq] using points_bounds.2.2 (weak (mem_select.mpr ⟨hb,eq⟩))
      have sum := total_le (xs := D) estimate
      rw [total_add,total_const,total_scale,total_flag] at sum
      have single := one_card nd a
      omega
    · have size := ramsey_six (E := E) nd (fun _ ha _ hb _ hc => tri ha hb hc)
        (fun _ ha _ hb _ hc ab ac bc nab nac nbc =>
          forbid ha hb hc ab ac bc (.inr (.inr nab)) (.inr (.inr nac)) (.inr (.inr nbc)))
      have sum := total_le (xs := D) (f := f) (g := fun _ => 1)
        (fun a ha => points_bounds.2.2 (fun h => someStrong ⟨a,ha,h⟩))
      rw [total_const] at sum
      omega
  exact ⟨by omega,fun _ => bound⟩



private def compatible (E : V → V → Prop) (S X : List V) := select X (Eligible E S)

private theorem compatible_adjacent (G : Neighborhood E S X 15) (twelve : S.length = 14)
    {x y : V} (hx : x ∈ compatible E S X) (hy : y ∈ compatible E S X) (ne : x ≠ y) : E x y := by
  apply Classical.byContradiction; intro no
  obtain ⟨xX,okX⟩ := mem_select.mp hx
  obtain ⟨yX,okY⟩ := mem_select.mp hy
  have safeY := freeCons (E := E) G.symm G.irr G.safe okY
  have ok := eligibleCons (E := E) G.symm G.irr okX (fun e => False.elim (no e))
    (fun _ _ e => False.elim (no e))
  have nd : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
  have cap := G.cap _ nd (freeCons (E := E) G.symm G.irr safeY ok)
  simp [twelve] at cap

private theorem compatible_at_most_three (G : Neighborhood E S X 15) (twelve : S.length = 14) :
    (compatible E S X).length ≤ 3 := by
  let W := compatible E S X
  have nd : W.Nodup := G.distinctOutside.sublist List.filter_sublist
  change W.length ≤ 3
  cases eq : W with
  | nil => simp
  | cons a tail =>
    have d : (a :: tail).Nodup := eq ▸ nd
    have ha : a ∈ W := by simp [eq]
    have mem {b : V} (h : b ∈ tail) : b ∈ W := by simp [eq,h]
    have edge {b : V} (h : b ∈ tail) : E a b :=
      compatible_adjacent G twelve ha (mem h) (fun same => (List.nodup_cons.mp d).1 (same ▸ h))
    have lim := at_most_two (List.nodup_cons.mp d).2 (fun b hb c hc e he bc be ce =>
      G.four (edge hb) (edge hc) (edge he)
        (compatible_adjacent G twelve (mem hb) (mem hc) bc)
        (compatible_adjacent G twelve (mem hb) (mem he) be)
        (compatible_adjacent G twelve (mem hc) (mem he) ce))
    simp only [List.length_cons]; omega

end
end Erdos151FourteenPivots
end

section
/- Certificate-free exclusion of the unique order-75 exceptional center
(core degree 9, ambient degree 13, 4 extras, 61 outsiders, link >= 14).
The combined degree-gap, nonbare-degree, excess, nonexact-core, and
inactive-extra budget is at most 3, forcing all 4 extras to be pure and
eliminating both the low-cost (<= 5) and heavy (>= 6) branches directly. -/
namespace Erdos151Order105
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X : List V}

private structure Center105 (E : V → V → Prop) (v : V) (A P X : List V) : Prop where
  graph : Neighborhood E (A ++ P) X
  world : (v :: ((A ++ P) ++ X)).Nodup
  nine : A.length = 9
  sixP : P.length = 6
  outside : X.length = 89
  spokes : ∀ a ∈ A ++ P, E a v
  degree : ∀ a ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) a).length ≤ 15
  coreNonbare : ∀ a ∈ A, 8 ≤ nonbareDegree E (v :: ((A ++ P) ++ X)) a
  link : 28 ≤ total (A ++ P) (fun a => (nbrs E (A ++ P) a).length)
  coreSpoke : ∀ a ∈ A, ¬ Bare E a v
  kinds : ∀ p ∈ P, Pure E p ∨ 5 ≤ nonbareDegree E (v :: ((A ++ P) ++ X)) p

private theorem budget_105 (C : Center105 E v A P X) :
    let S := A ++ P
    let world := v :: (S ++ X)
    2 * total P (degreeGap15 E world) + total P (fun p => nonbareDegree E world p - 1) +
      excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 3 := by
  have upper := total_cost_with_nonbare_degrees_105 C.graph C.nine C.sixP C.spokes C.degree
    C.coreNonbare C.link
  have lower := loss_from_total_cost_105 C.graph C.nine C.sixP C.outside
  dsimp only at lower upper ⊢
  omega

private theorem all_pure_105 (C : Center105 E v A P X) {p : V} (hp : p ∈ P) : Pure E p := by
  rcases C.kinds p hp with pure | five
  · exact pure
  · exfalso
    have b := budget_105 C
    dsimp only at b
    have one := total_mem hp (fun q => nonbareDegree E (v :: ((A ++ P) ++ X)) q - 1)
    omega

private theorem pure_isolated_105 (C : Center105 E v A P X) {p : V} (hp : p ∈ P)
    {b : V} (hb : b ∈ A ++ P) : ¬ E p b := by
  have edge := C.spokes p (List.mem_append_right _ hp)
  exact fun e => (all_pure_105 C hp v (C.graph.symm edge)).2 ⟨b,C.graph.symm (C.spokes b hb),e⟩

private def shared (E : V → V → Prop) (X : List V) (p q : V) : Prop :=
  ∃ w ∈ X, Bare E w p ∧ Bare E w q

private theorem shared_pair_15 (C : Center105 E v A P X) {p q r : V}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (qr : q ≠ r)
    (deg : (nbrs E (v :: ((A ++ P) ++ X)) p).length = 15) :
    shared E X p q ∨ shared E X p r := by
  classical
  let S := A ++ P
  let N := nbrs E (v :: (S ++ X)) p
  let R := select N (· ≠ v)
  have distinct : N.Nodup := C.world.sublist List.filter_sublist
  have vmem : v ∈ N := mem_select.mpr ⟨List.mem_cons_self ..,C.spokes p (List.mem_append_right _ hp)⟩
  have len := select_omit_length distinct vmem
  change R.length + 1 = N.length at len
  have nlen : N.length = 15 := deg
  have slen : S.length = 15 := by simp [S,C.nine,C.sixP]
  apply Classical.byContradiction; intro none
  have info {x : V} (hx : x ∈ R) : x ∈ X ∧ Bare E x p := by
    obtain ⟨mn,nv⟩ := mem_select.mp hx
    obtain ⟨univ,px⟩ := mem_select.mp (show x ∈ N from mn)
    have out : x ∈ X := by
      rcases List.mem_cons.mp univ with eq | h
      · exact False.elim (nv eq)
      rcases List.mem_append.mp h with hs | hxo
      · exact False.elim (pure_isolated_105 C hp hs px)
      · exact hxo
    exact ⟨out,all_pure_105 C hp x (C.graph.symm px)⟩
  have keptPure {s : V} (hs : s ∈ P) : s ∉ R := fun h =>
    C.graph.exterior s (info h).1 (List.mem_append_right _ hs)
  have rND : R.Nodup := distinct.sublist List.filter_sublist
  have nd : (q :: r :: R).Nodup := by simp [qr,keptPure hq,keptPure hr,rND]
  have ind : ∀ a ∈ R, ∀ b ∈ R, ¬ E a b := fun a ha b hb ab =>
    (info ha).2.2 ⟨b,ab,C.graph.symm (info hb).2.1⟩
  have vq := all_pure_105 C hq v (C.graph.symm (C.spokes q (List.mem_append_right _ hq)))
  apply uniqueBareCollision (E := E) C.graph.symm C.graph.irr R v q r nd ind
    (fun x vx qx => vq.2 ⟨x,vx,qx⟩) (C.graph.symm (C.spokes r (List.mem_append_right _ hr)))
  · intro a ha qa
    exact False.elim (none (.inl ⟨a,(info ha).1,(info ha).2,all_pure_105 C hq a (C.graph.symm qa)⟩))
  · intro a ha ra
    exact False.elim (none (.inr ⟨a,(info ha).1,(info ha).2,all_pure_105 C hr a (C.graph.symm ra)⟩))
  · intro l ndl free
    have cap := C.graph.cap l ndl free
    change l.length ≤ S.length at cap; omega

private theorem other_mem {D : List V} (nd : D.Nodup) (large : 2 ≤ D.length) (p : V) :
    ∃ a ∈ D, a ≠ p := by
  classical
  apply Classical.byContradiction; intro none
  have sub : D ⊆ [p] := fun a ha => by
    have : a = p := Classical.byContradiction (fun ne => none ⟨a,ha,ne⟩)
    simp [this]
  have h := nd.length_le_of_subset sub; simp at h; omega

private theorem pure_pair_gain (C : Center105 E v A P X) {w p q : V}
    (hw : w ∈ X) (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    (ap : Active E (A ++ P) X p) (aq : Active E (A ++ P) X q)
    (wp : Bare E w p) (wq : Bare E w q) (cheap : cost E (A ++ P) w ≤ 5)
    (indep : ¬ E (rep E (A ++ P) X p) (rep E (A ++ P) X q)) : False := by
  classical
  let S := A ++ P
  let B := [p,q]
  let R := select S (fun s => s ∉ B)
  let z := rep E S X
  let W := [w, z p, z q]
  have ndB : B.Nodup := by simp [B,ne]
  have subS : ∀ s ∈ B, s ∈ S := by
    intro s hs; simp only [B,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact List.mem_append_right _ hp
    · exact List.mem_append_right _ hq
  have bareB : ∀ s ∈ B, Bare E w s := by simp [B,wp,wq]
  obtain ⟨len,wOK⟩ := regular_after_drops C.graph.irr C.graph.distinct ndB subS bareB (by simp [B]; omega)
  change R.length + 2 = S.length at len
  change Eligible E R w at wOK
  have info {x : V} (hx : x ∈ P) (ax : Active E S X x) :
      z x ∈ X ∧ Bare E (z x) x ∧ Clear E (nbrs E S (z x)) (z x) x := by
    obtain ⟨out,pos⟩ := active_rep (List.mem_append_right _ hx) ax
    obtain ⟨edge,cl⟩ := (positive_iff (E := E) _ _ _).mp pos
    exact ⟨out,all_pure_105 C hx _ (mem_select.mp edge).2,cl⟩
  obtain ⟨zpX,bzp,czp⟩ := info hp ap
  obtain ⟨zqX,bzq,czq⟩ := info hq aq
  have zpzq : z p ≠ z q := by
    intro eq
    have b : Bare E (z p) q := eq ▸ bzq
    exact czp.1 q (mem_select.mpr ⟨List.mem_append_right _ hq,b.1⟩) ne.symm b
  have wzp : w ≠ z p := by
    intro eq
    have b : Bare E (z p) q := eq ▸ wq
    exact czp.1 q (mem_select.mpr ⟨List.mem_append_right _ hq,b.1⟩) ne.symm b
  have wzq : w ≠ z q := by
    intro eq
    have b : Bare E (z q) p := eq ▸ wp
    exact czq.1 p (mem_select.mpr ⟨List.mem_append_right _ hp,b.1⟩) ne b
  have keep {s : V} (h : s ∈ R) : s ∈ S ∧ s ∉ B := mem_select.mp h
  have fresh {x : V} (hx : x ∈ X) : x ∉ R := fun h => C.graph.exterior x hx (keep h).1
  have rND : R.Nodup := C.graph.distinct.sublist List.filter_sublist
  have ndWR : (W ++ R).Nodup := List.nodup_append.mpr
    ⟨by simp [W,wzp,wzq,zpzq],rND,fun x hx y hy eq => by
      simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fresh hw (eq ▸ hy)
      · exact fresh zpX (eq ▸ hy)
      · exact fresh zqX (eq ▸ hy)⟩
  have freeR : Free E R := free_subset C.graph.safe (fun _ h => (keep h).1)
  have okW : ∀ x ∈ W, Eligible E R x := by
    intro x hx
    simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact wOK
    · exact eligible_subset (eligible_of_clear czp) (fun s hs =>
        mem_select.mpr ⟨(keep hs).1,fun eq => (keep hs).2 (by simp [B,eq])⟩)
    · exact eligible_subset (eligible_of_clear czq) (fun s hs =>
        mem_select.mpr ⟨(keep hs).1,fun eq => (keep hs).2 (by simp [B,eq])⟩)
  have noWzp : ¬ E w (z p) := fun e => wp.2 ⟨z p,e,C.graph.symm bzp.1⟩
  have noWzq : ¬ E w (z q) := fun e => wq.2 ⟨z q,e,C.graph.symm bzq.1⟩
  have indW : ∀ x ∈ W, ∀ y ∈ W, ¬ E x y := by
    intro x hx y hy
    simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact C.graph.irr _
    · exact noWzp
    · exact noWzq
    · exact fun e => noWzp (C.graph.symm e)
    · exact C.graph.irr _
    · exact indep
    · exact fun e => noWzq (C.graph.symm e)
    · exact fun e => indep (C.graph.symm e)
    · exact C.graph.irr _
  have joined := appendIndependent (E := E) C.graph.symm C.graph.irr R W freeR okW indW
  have lim := C.graph.cap _ ndWR joined
  change (W ++ R).length ≤ S.length at lim
  simp only [W,List.length_append,List.length_cons,List.length_nil] at lim
  omega

private theorem no_low_cost_105 (C : Center105 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) : False := by
  classical
  let S := A ++ P
  let world := v :: (S ++ X)
  have bud := budget_105 C
  change 2 * total P (degreeGap15 E world) + total P (fun p => nonbareDegree E world p - 1) +
    excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 3 at bud
  have slen : S.length = 15 := by simp [S,C.nine,C.sixP]
  let Good := fun p => (nbrs E world p).length = 15 ∧ Active E S X p
  have badCharge (p : V) (hp : p ∈ P) :
      flag (¬ Good p) ≤ degreeGap15 E world p + flag (¬ Active E S X p) := by
    have deg := C.degree p (List.mem_append_right _ hp)
    change (nbrs E world p).length ≤ 15 at deg
    by_cases g : Good p
    · simp [flag,g]
    · by_cases a : Active E S X p
      · have ne15 : (nbrs E world p).length ≠ 15 := fun h => g ⟨h,a⟩
        simp only [flag,if_pos g,degreeGap15]
        change 1 ≤ (15 - (nbrs E world p).length) + _
        omega
      · simp [flag,g,a]
  have badSum := total_le (xs := P) badCharge
  rw [total_flag,total_add,total_flag] at badSum
  have splitG := length_split P Good
  change (select P Good).length + (select P (fun p => ¬ Good p)).length = P.length at splitG
  rw [C.sixP] at splitG
  have threeGood : 3 ≤ (select P Good).length := by
    change (select P (fun p => ¬ Good p)).length ≤ total P (degreeGap15 E world) + inactive E S X P at badSum
    omega
  have splitA := length_split A (Full E S X)
  change (select A (Full E S X)).length + nonexact E S X A = A.length at splitA
  rw [C.nine] at splitA
  obtain ⟨a,haSel⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (select A (Full E S X)).length by omega)
  obtain ⟨ha,fullA⟩ := mem_select.mp haSel
  have reaches {p : V} (hp : p ∈ P) (gp : Good p) : Reaches E S X (rep E S X p) a := by
    apply Classical.byContradiction; intro miss
    obtain ⟨w,hw,wp,wa⟩ := pure_core_helper C.graph C.world (List.mem_append_right _ hp)
      (List.mem_append_left _ ha) C.spokes (all_pure_105 C hp) (C.coreSpoke a ha) (gp.1.trans slen.symm)
    have ne := ((List.nodup_append.mp C.graph.distinct).2.2 a ha p hp).symm
    have hi := miss_requires_heavy C.graph (List.mem_append_right _ hp) (List.mem_append_left _ ha)
      ne (all_pure_105 C hp) gp.2 fullA hw wp wa miss
    have lo := low w hw
    omega
  have indepRep {p q : V} (hp : p ∈ P) (hq : q ∈ P) (gp : Good p) (gq : Good q) :
      ¬ E (rep E S X p) (rep E S X q) := fun e =>
    (reaches hp gp).2.2 ⟨_,e,C.graph.symm (reaches hq gq).2.1⟩
  have ndG : (select P Good).Nodup := (List.nodup_append.mp C.graph.distinct).2.1.sublist List.filter_sublist
  match eqG : select P Good with
  | p :: q :: r :: rest =>
    have dist : (p :: q :: r :: rest).Nodup := eqG ▸ ndG
    have pq : p ≠ q := fun e => (List.nodup_cons.mp dist).1 (by simp [e])
    have pr : p ≠ r := fun e => (List.nodup_cons.mp dist).1 (by simp [e])
    have qr : q ≠ r := fun e => (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1 (by simp [e])
    obtain ⟨hp,gp⟩ := mem_select.mp (show p ∈ select P Good by simp [eqG])
    obtain ⟨hq,gq⟩ := mem_select.mp (show q ∈ select P Good by simp [eqG])
    obtain ⟨hr,gr⟩ := mem_select.mp (show r ∈ select P Good by simp [eqG])
    rcases shared_pair_15 C hp hq hr qr gp.1 with ⟨w,hw,wp,wq⟩ | ⟨w,hw,wp,wr⟩
    · exact pure_pair_gain C hw hp hq pq gp.2 gq.2 wp wq (low w hw) (indepRep hp hq gp gq)
    · exact pure_pair_gain C hw hp hr pr gp.2 gr.2 wp wr (low w hw) (indepRep hp hr gp gr)
  | [] | [_] | [_,_] => simp [eqG] at threeGood

private theorem no_heavy_105 (C : Center105 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) : False := by
  classical
  let S := A ++ P
  let world := v :: (S ++ X)
  have bud := budget_105 C
  change 2 * total P (degreeGap15 E world) + total P (fun p => nonbareDegree E world p - 1) +
    excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 3 at bud
  have slen : S.length = 15 := by simp [S,C.nine,C.sixP]
  obtain ⟨w,hw,wHeavy⟩ := heavy
  change 6 ≤ cost E S w at wHeavy
  have wExcess := total_mem hw (fun x => cost E S x - 4)
  change cost E S w - 4 ≤ excess E S X at wExcess
  have wLe7 : cost E S w ≤ 7 := by omega
  have gapZero : total P (degreeGap15 E world) = 0 := by omega
  have inactZero : inactive E S X P = 0 := by omega
  have nonexLe1 : nonexact E S X A ≤ 1 := by omega
  have allDeg13 {p : V} (hp : p ∈ P) : (nbrs E world p).length = 15 := by
    have d := C.degree p (List.mem_append_right _ hp)
    change (nbrs E world p).length ≤ 15 at d
    have g := total_mem hp (degreeGap15 E world)
    change 15 - (nbrs E world p).length ≤ total P (degreeGap15 E world) at g
    omega
  have allActive {p : V} (hp : p ∈ P) : Active E S X p := by
    apply Classical.byContradiction; intro off
    have pos := List.length_pos_of_mem (mem_select.mpr ⟨hp,off⟩ : p ∈ select P (fun q => ¬ Active E S X q))
    change 0 < inactive E S X P at pos; omega
  let H := select X (fun x => 6 ≤ cost E S x)
  have hCount := total_le (xs := X) (f := fun x => 2 * flag (6 ≤ cost E S x))
    (g := fun x => cost E S x - 4) (fun x _ => by
      by_cases h : 6 ≤ cost E S x <;> simp [flag,h]; omega)
  rw [total_scale,total_flag] at hCount
  change 2 * H.length ≤ excess E S X at hCount
  have hOne : H.length ≤ 1 := by omega
  have wH : w ∈ H := mem_select.mpr ⟨hw,wHeavy⟩
  have uniqueHeavy {y : V} (hy : y ∈ X) (h6 : 6 ≤ cost E S y) : y = w :=
    of_short hOne (mem_select.mpr ⟨hy,h6⟩) wH
  -- Pick a full core a ∈ A with ¬ Bare E w a
  have wh := weighted_hits (E := E) (A := A) (P := P) w
  change 2 * (hits E w A + hits E w P) ≤ cost E S w at wh
  have wCoreHits : (select A (Bare E w)).length ≤ 3 := by
    have eqA : hits E w A = (select A (Bare E w)).length := total_flag A (Bare E w)
    omega
  have goodCoreCount := total_le (xs := A)
    (f := fun a => 1)
    (g := fun a => flag (¬ Full E S X a) + flag (Bare E w a) + flag (Full E S X a ∧ ¬ Bare E w a))
    (fun a _ => by
      by_cases f : Full E S X a <;> by_cases b : Bare E w a <;> simp [flag,f,b])
  rw [total_const,C.nine,total_add,total_add,total_flag,total_flag,total_flag] at goodCoreCount
  change 9 * 1 ≤ nonexact E S X A + (select A (Bare E w)).length +
    (select A (fun a => Full E S X a ∧ ¬ Bare E w a)).length at goodCoreCount
  obtain ⟨a,haSel⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (select A (fun a => Full E S X a ∧ ¬ Bare E w a)).length by omega)
  obtain ⟨ha,fullA,notBareWA⟩ := mem_select.mp haSel
  have reachesA {p : V} (hp : p ∈ P) : Reaches E S X (rep E S X p) a := by
    apply Classical.byContradiction; intro miss
    obtain ⟨y,hy,yp,ya⟩ := pure_core_helper C.graph C.world (List.mem_append_right _ hp)
      (List.mem_append_left _ ha) C.spokes (all_pure_105 C hp) (C.coreSpoke a ha)
      ((allDeg13 hp).trans slen.symm)
    have ne := ((List.nodup_append.mp C.graph.distinct).2.2 a ha p hp).symm
    have hi := miss_requires_heavy C.graph (List.mem_append_right _ hp) (List.mem_append_left _ ha)
      ne (all_pure_105 C hp) (allActive hp) fullA hy yp ya miss
    exact notBareWA (uniqueHeavy hy hi ▸ ya)
  have indepRep {p q : V} (hp : p ∈ P) (hq : q ∈ P) : ¬ E (rep E S X p) (rep E S X q) := fun e =>
    (reachesA hp).2.2 ⟨_,e,C.graph.symm (reachesA hq).2.1⟩
  have ndP : P.Nodup := (List.nodup_append.mp C.graph.distinct).2.1
  have witnessEq {p q y : V} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
      (hy : y ∈ X) (yp : Bare E y p) (yq : Bare E y q) : y = w := by
    apply uniqueHeavy hy
    apply Nat.le_of_not_gt; intro lt6
    have cheap : cost E (A ++ P) y ≤ 5 := by change cost E S y ≤ 5; omega
    exact pure_pair_gain C hy hp hq ne (allActive hp) (allActive hq) yp yq cheap (indepRep hp hq)
  have allBareWP (p : V) (hp : p ∈ P) : Bare E w p := by
    let rest := select P (· ≠ p)
    have rl := select_omit_length ndP hp
    change rest.length + 1 = P.length at rl
    rw [C.sixP] at rl
    have ndR : rest.Nodup := ndP.sublist List.filter_sublist
    match eqR : rest with
    | q :: r :: tail =>
      have dist : (q :: r :: tail).Nodup := eqR ▸ ndR
      have qr : q ≠ r := fun e => (List.nodup_cons.mp dist).1 (by simp [e])
      obtain ⟨hq,qp⟩ := mem_select.mp (show q ∈ rest by simp [eqR])
      obtain ⟨hr,rp⟩ := mem_select.mp (show r ∈ rest by simp [eqR])
      rcases shared_pair_15 C hp hq hr qr (allDeg13 hp) with ⟨y,hy,yp,yq⟩ | ⟨y,hy,yp,yr⟩
      · exact (witnessEq hp hq qp.symm hy yp yq) ▸ yp
      · exact (witnessEq hp hr rp.symm hy yp yr) ▸ yp
    | [] | [_] => simp at rl
  have sixHits : hits E w P = 6 := by
    have eq6 := total_eq (xs := P) (f := fun p => flag (Bare E w p)) (g := fun _ => 1)
      (fun p hp => by simp [flag,allBareWP p hp])
    rw [total_const,C.sixP] at eq6
    simpa [hits] using eq6
  omega

private theorem no_center105 (C : Center105 E v A P X) : False := by
  classical
  by_cases heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w
  · exact no_heavy_105 C heavy
  · exact no_low_cost_105 C (fun w hw => Nat.le_of_not_gt (fun h => heavy ⟨w,hw,h⟩))

private theorem free_sixteen_of_exceptional_center105 {n : Nat}
    (adj : Fin n → Fin n → Prop) (symm : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a)
    (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (center : Fin n) (core extras exterior : List (Fin n))
    (world : (center :: ((core ++ extras) ++ exterior)).Nodup)
    (order : (center :: ((core ++ extras) ++ exterior)).length = n)
    (linkEdges : Nat) (exceptional : Exceptional105 n ⟨core.length,(core ++ extras).length,linkEdges⟩)
    (linkIncidences : 2 * linkEdges ≤ total (core ++ extras) (fun s => (nbrs adj (core ++ extras) s).length))
    (spokes : ∀ s ∈ core ++ extras, adj s center)
    (coreNonbare : ∀ s ∈ core, 8 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) s)
    (coreSpoke : ∀ s ∈ core, ¬ Bare adj s center)
    (kinds : ∀ p ∈ extras, Pure adj p ∨ 5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) p) :
    ∃ L : List (Fin n), L.Nodup ∧ L.length = 16 ∧ Free adj L := by
  classical
  apply Classical.byContradiction; intro no
  obtain ⟨rfl,nine,fifteen,fourteen⟩ :
      n = 105 ∧ core.length = 9 ∧ (core ++ extras).length = 15 ∧ 14 ≤ linkEdges := by
    simpa [Exceptional105] using exceptional
  simp only [List.length_cons,List.length_append] at order fifteen
  have sixP : extras.length = 6 := by omega
  have outside : exterior.length = 89 := by omega
  have G := neighborhood_of_no_sixteen (E := adj) symm irr four world (by simp [nine,sixP]) spokes no
  have deg : ∀ s ∈ core ++ extras, (nbrs adj (center :: ((core ++ extras) ++ exterior)) s).length ≤ 15 :=
    fun s _ => by simpa [nine,sixP] using G.degree_le_cap world s
  exact no_center105 (E := adj) (v := center) (A := core) (P := extras) (X := exterior)
    ⟨G,world,nine,sixP,outside,spokes,deg,coreNonbare,by omega,coreSpoke,kinds⟩

end
end Erdos151Order105
end

section
/- The red-plus-bare construction and edge-minimal Ramsey core in the
global reduction of Exten298's Threshold13.md (PR 20460, comment 7248593190). -/
namespace Erdos151Global
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section

private structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  irr : ∀ a, ¬ adj a a

namespace Graph
variable {V : Type}

private def Sub (F G : Graph V) := ∀ ⦃a b⦄, F.adj a b → G.adj a b
private def Triangle (G : Graph V) (a b c : V) := G.adj a b ∧ G.adj a c ∧ G.adj b c
private def TriangleFree (G : Graph V) := ∀ ⦃a b c⦄, ¬ G.Triangle a b c
private def FourFree (G : Graph V) :=
  ∀ ⦃s x y b⦄, G.adj s x → G.adj s y → G.adj s b → G.adj x y → G.adj x b → ¬ G.adj y b
private def HasSafe (G : Graph V) (k : Nat) := ∃ l : List V, l.Nodup ∧ l.length = k ∧ Free G.adj l
private def Independent (G : Graph V) (l : List V) := ∀ a ∈ l, ∀ b ∈ l, ¬ G.adj a b

/-- The independent-set consequence of H(n) ≥ k used by the core construction. -/
private def RamseyThreshold (n k : Nat) := ∀ F : Graph (Fin n), F.TriangleFree →
  ∃ l : List (Fin n), l.Nodup ∧ l.length = k ∧ F.Independent l

private def SameEdge (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem SameEdge.flip {a b x y : V} (h : SameEdge a b x y) : SameEdge a b y x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [SameEdge]

private def add (G : Graph V) (a b : V) (ne : a ≠ b) : Graph V where
  adj x y := G.adj x y ∨ SameEdge a b x y
  symm := fun h => h.elim (fun e => .inl (G.symm e)) (fun e => .inr e.flip)
  irr x h := by
    rcases h with old | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact G.irr x old
    · exact ne h
    · exact ne h.symm

private def erase (G : Graph V) (a b : V) : Graph V where
  adj x y := G.adj x y ∧ ¬ SameEdge a b x y
  symm := fun h => ⟨G.symm h.1,fun eq => h.2 eq.flip⟩
  irr x h := G.irr x h.1

private theorem triangle_of_add {G : Graph V} {a b : V} (ne : a ≠ b)
    (apart : ¬ ∃ z, G.adj a z ∧ G.adj b z) {x y z : V}
    (tri : (G.add a b ne).Triangle x y z) : G.Triangle x y z := by
  let F := G.add a b ne
  have old {s t w : V} (st : F.adj s t) (sw : F.adj s w) (tw : F.adj t w) : G.adj s t := by
    have disjoint (w : V) (aw : F.adj a w) (bw : F.adj b w) : False := by
      have wa : w ≠ a := fun eq => F.irr a (eq ▸ aw)
      have wb : w ≠ b := fun eq => F.irr b (eq ▸ bw)
      have recover {x : V} (xw : F.adj x w) : G.adj x w :=
        xw.resolve_right (fun h => h.elim (fun e => wb e.2) (fun e => wa e.2))
      exact apart ⟨w,recover aw,recover bw⟩
    rcases st with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact False.elim (disjoint w sw tw)
    · exact False.elim (disjoint w tw sw)
  exact ⟨old tri.1 tri.2.1 tri.2.2,old tri.2.1 tri.1 (F.symm tri.2.2),
    old tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩

private structure Coloring (G : Graph V) where
  red : Graph V
  blue : Graph V
  edge : ∀ {x y}, G.adj x y ↔ red.adj x y ∨ blue.adj x y
  disjoint : ∀ {x y}, red.adj x y → ¬ blue.adj x y
  redFree : red.TriangleFree
  blueFree : blue.TriangleFree

private def Coloring.swap {G : Graph V} (C : G.Coloring) : G.Coloring where
  red := C.blue
  blue := C.red
  edge := C.edge.trans Or.comm
  disjoint := fun hb hr => C.disjoint hr hb
  redFree := C.blueFree
  blueFree := C.redFree

private def IsRamsey (G : Graph V) := ¬ Nonempty G.Coloring

/-- Including every bare edge in the red subgraph turns any independent
set returned by the triangle-free threshold into an ambient safe set. -/
private theorem ramsey_of_counterexample {n k : Nat} (G : Graph (Fin n))
    (threshold : RamseyThreshold n k) (bad : ¬ G.HasSafe k) : G.IsRamsey := by
  rintro ⟨C⟩
  let F : Graph (Fin n) := {
    adj := fun x y => C.red.adj x y ∨ Bare G.adj x y
    symm := fun h => h.elim (fun r => .inl (C.red.symm r)) (fun b => .inr (bare_symm G.symm b))
    irr := fun x h => h.elim (C.red.irr x) (fun b => G.irr x b.1) }
  have sub : F.Sub G := fun ⦃_ _⦄ h => h.elim (fun r => C.edge.mpr (.inl r)) (fun b => b.1)
  have tf : F.TriangleFree := by
    intro x y z tri
    have red {a b w : Fin n} (ab : F.adj a b) (aw : F.adj a w) (bw : F.adj b w) : C.red.adj a b :=
      ab.resolve_right (fun bare => bare.2 ⟨w,sub aw,sub bw⟩)
    exact C.redFree ⟨red tri.1 tri.2.1 tri.2.2,red tri.2.1 tri.1 (F.symm tri.2.2),
      red tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩
  obtain ⟨l,nd,len,ind⟩ := threshold F tf
  apply bad
  refine ⟨l,nd,len,?_,?_⟩
  · intro a ha b hb ab
    apply Classical.byContradiction
    exact fun none => ind a ha b hb (.inr ⟨ab,none⟩)
  · have blue {a b : Fin n} (ha : a ∈ l) (hb : b ∈ l) (ab : G.adj a b) : C.blue.adj a b :=
      (C.edge.mp ab).resolve_left (fun red => ind a ha b hb (.inl red))
    intro a ha b hb c hc ab ac bc
    exact C.blueFree ⟨blue ha hb ab,blue ha hc ac,blue hb hc bc⟩

private def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

private theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private def edgeCount {n : Nat} (G : Graph (Fin n)) : Nat :=
  (select (pairs (List.finRange n) (List.finRange n)) (fun e => G.adj e.1 e.2)).length

private theorem strict_count {α : Type} {xs : List α} {P Q : α → Prop}
    (incl : ∀ x, P x → Q x) {w : α} (hw : w ∈ xs) (qw : Q w) (pw : ¬ P w) :
    (select xs P).length < (select xs Q).length := by
  have compare (x : α) : flag (P x) + flag (x = w) ≤ flag (Q x) := by
    by_cases eq : x = w
    · subst x; simp [flag,pw,qw]
    · by_cases p : P x
      · simp [flag,eq,p,incl x p]
      · simp [flag,eq,p]
  have allRows := total_le (xs := xs) (fun x _ => compare x)
  rw [total_add,total_flag,total_flag,total_flag] at allRows
  have pos := List.length_pos_of_mem (mem_select.mpr ⟨hw,rfl⟩ : w ∈ select xs (fun x => x = w))
  omega

private theorem edgeCount_lt {n : Nat} {F G : Graph (Fin n)} (sub : F.Sub G)
    {a b : Fin n} (old : G.adj a b) (lost : ¬ F.adj a b) : F.edgeCount < G.edgeCount :=
  strict_count (fun _ h => sub h) (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) old lost

private theorem minimize {α : Type} (P : α → Prop) (weight : α → Nat) {seed : α} (start : P seed) :
    ∃ a, P a ∧ ∀ b, P b → weight a ≤ weight b := by
  suffices find : ∀ (k : Nat) (a : α), P a → weight a = k →
      ∃ b, P b ∧ ∀ c, P c → weight b ≤ weight c by exact find _ seed start rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha hk
    by_cases next : ∃ b, P b ∧ weight b < k
    · obtain ⟨b,hb,lt⟩ := next
      exact ih _ lt b hb rfl
    · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun lt => next ⟨b,hb,hk ▸ lt⟩)⟩

private def EdgeMinimal (C : Graph V) := C.IsRamsey ∧
  ∀ F : Graph V, F.Sub C → (∃ a b, C.adj a b ∧ ¬ F.adj a b) → Nonempty F.Coloring

private theorem exists_minimal_core {n : Nat} (G : Graph (Fin n)) (ramsey : G.IsRamsey) :
    ∃ C : Graph (Fin n), C.Sub G ∧ C.EdgeMinimal := by
  let P := fun F : Graph (Fin n) => F.Sub G ∧ F.IsRamsey
  obtain ⟨C,hC,least⟩ := minimize P edgeCount (seed := G) ⟨fun ⦃_ _⦄ h => h,ramsey⟩
  refine ⟨C,hC.1,hC.2,?_⟩
  intro F sub missing
  obtain ⟨a,b,old,lost⟩ := missing
  apply Classical.byContradiction
  intro h
  exact (Nat.not_le_of_lt (edgeCount_lt sub old lost)) (least F ⟨fun ⦃_ _⦄ e => hC.1 (sub e),h⟩)

private def Coloring.extendRed {G : Graph V} {a b : V} (ab : G.adj a b)
    (C : (G.erase a b).Coloring) (apart : ¬ ∃ z, C.red.adj a z ∧ C.red.adj b z) : G.Coloring := by
  have ne : a ≠ b := fun eq => G.irr b (eq ▸ ab)
  have existing {x y : V} (e : SameEdge a b x y) : G.adj x y := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ab
    · exact G.symm ab
  refine ⟨C.red.add a b ne,C.blue,?_,?_,?_,C.blueFree⟩
  · intro x y
    constructor
    · intro xy
      by_cases eq : SameEdge a b x y
      · exact .inl (.inr eq)
      · exact (C.edge.mp ⟨xy,eq⟩).elim (fun r => .inl (.inl r)) Or.inr
    · rintro ((red | eq) | blue)
      · exact (C.edge.mpr (.inl red)).1
      · exact existing eq
      · exact (C.edge.mpr (.inr blue)).1
  · intro x y red blue
    exact red.elim (fun old => C.disjoint old blue) (C.edge.mpr (.inr blue)).2
  · exact fun ⦃_ _ _⦄ tri => C.redFree (triangle_of_add ne apart tri)

/-- A coloring after an edge deletion has both a red two-edge path and
a blue two-edge path connecting its endpoints. Their middle vertices differ. -/
private theorem EdgeMinimal.two_triangles {C : Graph V} (minimal : C.EdgeMinimal) {a b : V} (ab : C.adj a b) :
    ∃ r s, r ≠ s ∧ (C.adj a r ∧ C.adj b r) ∧ (C.adj a s ∧ C.adj b s) := by
  have lost : ¬ (C.erase a b).adj a b := fun e => e.2 (.inl ⟨rfl,rfl⟩)
  obtain ⟨col⟩ := minimal.2 (C.erase a b) (fun ⦃_ _⦄ e => e.1) ⟨a,b,ab,lost⟩
  have path (colors : (C.erase a b).Coloring) : ∃ z, colors.red.adj a z ∧ colors.red.adj b z := by
    apply Classical.byContradiction
    exact fun none => minimal.1 ⟨colors.extendRed ab none⟩
  obtain ⟨r,ar,br⟩ := path col
  obtain ⟨s,as,bs⟩ := path col.swap
  exact ⟨r,s,fun eq => col.disjoint ar (eq ▸ as),
    ⟨(col.edge.mpr (.inl ar)).1,(col.edge.mpr (.inl br)).1⟩,
    ⟨(col.edge.mpr (.inr as)).1,(col.edge.mpr (.inr bs)).1⟩⟩

end Graph
end
end Erdos151Global
end

section
/- Choosing a counterexample with the two host properties used in the
order-61 exchange. This is the triangle-minimality argument in
Threshold13.md and Jump62-11-12.md, specialized to the local safe-set predicate. -/
namespace Erdos151Global.Graph
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {n : Nat}

private def DiameterTwo (G : Graph V) :=
  ∀ a b, a ≠ b → ¬ G.adj a b → ∃ w, G.adj a w ∧ G.adj b w

private def TriangleNeighbors (G : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => G.adj v x ∧ ¬ Bare G.adj v x)

private def HostKinds (G : Graph (Fin n)) :=
  ∀ v, Pure G.adj v ∨ 5 ≤ (G.TriangleNeighbors v).length

private def tripleList (n : Nat) :=
  pairs (List.finRange n) (pairs (List.finRange n) (List.finRange n))

private def triangleCount (G : Graph (Fin n)) :=
  (select (tripleList n) (fun t => G.Triangle t.1 t.2.1 t.2.2)).length

private theorem four_of_triangles {F G : Graph V} (four : G.FourFree)
    (back : ∀ {a b c}, F.Triangle a b c → G.Triangle a b c) : F.FourFree := by
  intro a b c d ab ac ad bc bd cd
  have abc := back ⟨ab,ac,bc⟩
  have abd := back ⟨ab,ad,bd⟩
  have acd := back ⟨ac,ad,cd⟩
  exact four abc.1 abc.2.1 abd.2.1 abc.2.2 abd.2.2 acd.2.2

private theorem free_before_add {G : Graph V} {a b : V} (ne : a ≠ b)
    (apart : ¬ ∃ z, G.adj a z ∧ G.adj b z) {l : List V}
    (free : Free (G.add a b ne).adj l) : Free G.adj l := by
  constructor
  · intro x hx y hy xy
    obtain ⟨z,xz,yz⟩ := free.1 x hx y hy (.inl xy)
    exact ⟨z,(triangle_of_add ne apart ⟨.inl xy,xz,yz⟩).2⟩
  · intro x hx y hy z hz xy xz yz
    exact free.2 x hx y hy z hz (.inl xy) (.inl xz) (.inl yz)

private def prune (G : Graph V) (v : V) (D : V → Prop) : Graph V where
  adj x y := G.adj x y ∧ ¬ (x = v ∧ D y) ∧ ¬ (y = v ∧ D x)
  symm := fun h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  irr x h := G.irr x h.1

/-- Deleting the spokes to D leaves each affected triangle with a
surviving bare spoke. The last condition says that every link neighbor
of the other endpoint is on the deleted side. -/
private structure SpokeCut (G : Graph V) (v : V) (D : V → Prop) : Prop where
  nonbare : ∀ x, D x → G.adj v x ∧ ¬ Bare G.adj v x
  independent : ∀ {x y}, D x → D y → ¬ G.adj x y
  neighbors : ∀ {x y z}, D x → G.adj x y → G.adj v y → G.adj v z → G.adj y z → D z

private theorem free_before_prune {G : Graph V} {v : V} {D : V → Prop}
    (cut : SpokeCut G v D) {l : List V} (free : Free (G.prune v D).adj l) : Free G.adj l := by
  let F := G.prune v D
  have noBare {x y : V} (hx : x ∈ l) (hy : y ∈ l) (bare : Bare F.adj x y) : False :=
    bare.2 (free.1 x hx y hy bare.1)
  have blocked {x y : V} (dx : D x) (vy : G.adj v y) (xy : G.adj x y) : Bare F.adj v y := by
    have kept : ¬ D y := fun dy => cut.independent dx dy xy
    refine ⟨⟨vy,fun h => kept h.2,fun h => G.irr v (h.1 ▸ vy)⟩,?_⟩
    rintro ⟨z,vz,yz⟩
    exact vz.2.1 ⟨rfl,cut.neighbors dx xy vy vz.1 yz.1⟩
  have through {x y : V} (hv : v ∈ l) (hx : x ∈ l) (hy : y ∈ l)
      (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : False := by
    by_cases dx : D x
    · exact noBare hv hy (blocked dx vy xy)
    by_cases dy : D y
    · exact noBare hv hx (blocked dy vx (G.symm xy))
    have xv : x ≠ v := fun e => G.irr v (e ▸ vx)
    have yv : y ≠ v := fun e => G.irr v (e ▸ vy)
    exact free.2 v hv x hx y hy ⟨vx,fun h => dx h.2,fun h => xv h.1⟩
      ⟨vy,fun h => dy h.2,fun h => yv h.1⟩ ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
  constructor
  · intro a ha b hb ab
    apply Classical.byContradiction
    intro none
    have bare : Bare G.adj a b := ⟨ab,none⟩
    have kept : F.adj a b := by
      refine ⟨ab,?_,?_⟩
      · rintro ⟨rfl,db⟩
        exact (cut.nonbare _ db).2 bare
      · rintro ⟨rfl,da⟩
        exact (cut.nonbare _ da).2 (bare_symm G.symm bare)
    obtain ⟨z,az,bz⟩ := free.1 a ha b hb kept
    exact none ⟨z,az.1,bz.1⟩
  · intro a ha b hb c hc ab ac bc
    by_cases av : a = v
    · subst a; exact through ha hb hc ab ac bc
    by_cases bv : b = v
    · subst b; exact through hb ha hc (G.symm ab) bc ac
    by_cases cv : c = v
    · subst c; exact through hc ha hb (G.symm ac) (G.symm bc) ab
    have keep {x y : V} (xy : G.adj x y) (xv : x ≠ v) (yv : y ≠ v) : F.adj x y :=
      ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact free.2 a ha b hb c hc (keep ab av bv) (keep ac av cv) (keep bc bv cv)

private theorem triangle_neighbor {G : Graph (Fin n)} {v x y : Fin n}
    (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : x ∈ G.TriangleNeighbors v :=
  mem_select.mpr ⟨List.mem_finRange x,vx,fun b => b.2 ⟨y,vy,xy⟩⟩

/-- A triangle-free link on at most four nonisolated vertices admits a
nonempty spoke cut. If it has a two-edge path, the neighbors of its middle
vertex form one side. Otherwise a single endpoint of any edge suffices. -/
private theorem small_spoke_cut {G : Graph (Fin n)} (four : G.FourFree) {v : Fin n}
    (impure : ¬ Pure G.adj v) (small : (G.TriangleNeighbors v).length ≤ 4) :
    ∃ (D : Fin n → Prop) (x y : Fin n), SpokeCut G v D ∧ D x ∧ G.Triangle v x y := by
  let T := G.TriangleNeighbors v
  have spoke {x : Fin n} (hx : x ∈ T) : G.adj v x ∧ ¬ Bare G.adj v x := (mem_select.mp hx).2
  have anyTri : ∃ x y, G.Triangle v x y := by
    apply Classical.byContradiction
    intro none
    apply impure
    intro x xv
    exact ⟨xv,fun ⟨y,xy,vy⟩ => none ⟨x,y,G.symm xv,vy,xy⟩⟩
  by_cases fork : ∃ t ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.adj t a ∧ G.adj t b
  · obtain ⟨t,ht,a,ha,b,hb,ab,ta,tb⟩ := fork
    let D := fun x => x ∈ T ∧ G.adj t x
    have independent {x y : Fin n} (dx : D x) (dy : D y) : ¬ G.adj x y :=
      four (spoke ht).1 (spoke dx.1).1 (spoke dy.1).1 dx.2 dy.2
    have rest {y z : Fin n} (hy : y ∈ T) (hz : z ∈ T)
        (ty : ¬ G.adj t y) (tz : ¬ G.adj t z) (yz : G.adj y z) : False := by
      have five : [t,a,b,y,z].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
        have irr := G.irr
        have zy := G.symm yz
        grind only [irr]
      have sub : [t,a,b,y,z] ⊆ T := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | no <;> first | assumption | contradiction
      have many := five.length_le_of_subset sub
      change 5 ≤ (G.TriangleNeighbors v).length at many
      omega
    refine ⟨D,a,t,⟨fun _ dx => spoke dx.1,fun dx dy => independent dx dy,?_⟩,
      ⟨ha,ta⟩,(spoke ha).1,(spoke ht).1,G.symm ta⟩
    intro x y z dx xy vy vz yz
    have hy : y ∈ T := triangle_neighbor vy vz yz
    have hz : z ∈ T := triangle_neighbor vz vy (G.symm yz)
    refine ⟨hz,Classical.byContradiction (fun tz => ?_)⟩
    exact rest hy hz (fun ty => independent dx ⟨hy,ty⟩ xy) tz yz
  · obtain ⟨x,y,vx,vy,xy⟩ := anyTri
    have hx := triangle_neighbor vx vy xy
    refine ⟨(· = x),x,y,⟨fun a eq => eq ▸ spoke hx,?_,?_⟩,rfl,vx,vy,xy⟩
    · rintro _ _ rfl rfl
      exact G.irr _
    · intro a b c eq ab vb vc bc
      subst a
      apply Classical.byContradiction
      intro ne
      exact fork ⟨b,triangle_neighbor vb vc bc,c,triangle_neighbor vc vb (G.symm bc),
        x,hx,ne,bc,G.symm ab⟩

private theorem kinds_of_minimal_triangles {k : Nat} {G : Graph (Fin n)} (four : G.FourFree)
    (bad : ¬ G.HasSafe k) (least : ∀ F : Graph (Fin n), F.FourFree → ¬ F.HasSafe k →
      G.triangleCount ≤ F.triangleCount) : G.HostKinds := by
  intro v
  by_cases pure : Pure G.adj v
  · exact .inl pure
  refine .inr (Nat.le_of_not_gt (fun lt => ?_))
  obtain ⟨D,x,y,cut,dx,tri⟩ := small_spoke_cut four pure (by omega)
  let F := G.prune v D
  have back {a b c : Fin n} (t : F.Triangle a b c) : G.Triangle a b c := ⟨t.1.1,t.2.1.1,t.2.2.1⟩
  have loss : ¬ F.Triangle v x y := fun t => t.1.2.1 ⟨rfl,dx⟩
  have fewer : F.triangleCount < G.triangleCount := strict_count (fun _ t => back t)
    (mem_pairs (List.mem_finRange v) (mem_pairs (List.mem_finRange x) (List.mem_finRange y))) tri loss
  exact (Nat.not_le_of_lt fewer) (least F (four_of_triangles four back)
    (fun ⟨l,nd,length,safe⟩ => bad ⟨l,nd,length,free_before_prune cut safe⟩))

/-- Any fixed-order counterexample supplies a host at the same order that
simultaneously has diameter at most two and zero or at least five nonbare
neighbors at every vertex. -/
private theorem exists_selected_host {k : Nat} (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe k) :
    ∃ F : Graph (Fin n), F.FourFree ∧ ¬ F.HasSafe k ∧ F.DiameterTwo ∧ F.HostKinds := by
  let Bad := fun F : Graph (Fin n) => F.FourFree ∧ ¬ F.HasSafe k
  obtain ⟨M,hM,least⟩ := minimize Bad triangleCount (seed := G) ⟨four,bad⟩
  let optimal := fun F : Graph (Fin n) => Bad F ∧ F.triangleCount = M.triangleCount
  let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize optimal (fun H => cap - H.edgeCount) (seed := M) ⟨hM,rfl⟩
  have minF (H : Graph (Fin n)) (h4 : H.FourFree) (hb : ¬ H.HasSafe k) :
      F.triangleCount ≤ H.triangleCount := hF.2 ▸ least H ⟨h4,hb⟩
  refine ⟨F,hF.1.1,hF.1.2,?_,kinds_of_minimal_triangles hF.1.1 hF.1.2 minF⟩
  intro a b ne nonedge
  apply Classical.byContradiction
  intro apart
  let J := F.add a b ne
  have back {x y z : Fin n} (t : J.Triangle x y z) : F.Triangle x y z := triangle_of_add ne apart t
  have fwd {x y z : Fin n} (t : F.Triangle x y z) : J.Triangle x y z :=
    ⟨.inl t.1,.inl t.2.1,.inl t.2.2⟩
  have same : J.triangleCount = F.triangleCount :=
    Nat.le_antisymm (select_mono (fun _ t => back t)) (select_mono (fun _ t => fwd t))
  have hJ : optimal J := ⟨⟨four_of_triangles hF.1.1 back,
    fun ⟨l,nd,len,safe⟩ => hF.1.2 ⟨l,nd,len,free_before_add ne apart safe⟩⟩,same.trans hF.2⟩
  have compare := best J hJ
  have grew : F.edgeCount < J.edgeCount :=
    edgeCount_lt (fun ⦃_ _⦄ h => .inl h) (.inr (.inl ⟨rfl,rfl⟩) : J.adj a b) nonedge
  have limit : J.edgeCount ≤ cap := List.length_filter_le ..
  omega

end
end Erdos151Global.Graph
end

section
/- A triangle-free graph on seven vertices can be made bipartite by
deleting at most one edge. This supplies the local coloring extension
for the minimum-degree bound on a K4-free minimal Ramsey core. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}

private def AlmostCut (G : Graph V) (L : List V) :=
  ∃ (side : V → Prop) (a b : V), ∀ x ∈ L, ∀ y ∈ L, G.adj x y →
    (side x ↔ side y) → SameEdge a b x y

private theorem exhaust {xs ys : List V} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (cap : ys.length ≤ xs.length) : ys ⊆ xs := by
  intro x hx
  apply Classical.byContradiction
  intro missing
  have longer := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
    (show x :: xs ⊆ ys by intro y hy; rcases List.mem_cons.mp hy with rfl | h; exact hx; exact sub h)
  simp only [List.length_cons] at longer
  omega

private def Fork (G : Graph V) (R : List V) :=
  ∃ m ∈ R, ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ G.adj m p ∧ G.adj m q

private theorem only_edge {G : Graph V} {R : List V} (cap : R.length ≤ 3)
    (noFork : ¬ Fork G R) (fallback : V) :
    ∃ a b, ∀ x ∈ R, ∀ y ∈ R, G.adj x y → SameEdge a b x y := by
  by_cases edge : ∃ a ∈ R, ∃ b ∈ R, G.adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := edge
    have unique {w x y : V} (hw : w ∈ R) (hx : x ∈ R) (hy : y ∈ R)
        (wx : G.adj w x) (wy : G.adj w y) : x = y :=
      Classical.byContradiction (fun ne => noFork ⟨w,hw,x,hx,y,hy,ne,wx,wy⟩)
    refine ⟨a,b,?_⟩
    intro x hx y hy xy
    by_cases xa : x = a
    · subst x; exact .inl ⟨rfl,unique ha hy hb xy ab⟩
    by_cases xb : x = b
    · subst x; exact .inr ⟨rfl,unique hb hy ha xy (G.symm ab)⟩
    have ne : a ≠ b := fun e => G.irr b (e ▸ ab)
    have nd : [x,a,b].Nodup := by simp [xa,xb,ne]
    have sub : [x,a,b] ⊆ R := by simp [List.cons_subset,hx,ha,hb]
    have member := exhaust nd sub (by simpa using cap) hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact False.elim (G.irr _ xy)
    · exact False.elim (xb (unique ha hx hb (G.symm xy) ab))
    · exact False.elim (xa (unique hb hx ha (G.symm xy) (G.symm ab)))
  · exact ⟨fallback,fallback,fun x hx y hy xy => False.elim (edge ⟨x,hx,y,hy,xy⟩)⟩

private theorem enough_degree {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length = 7)
    (diam : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.adj a b → ∃ w ∈ L, G.adj a w ∧ G.adj b w) :
    ∃ t ∈ L, 3 ≤ (nbrs G.adj L t).length := by
  apply Classical.byContradiction
  intro no
  have bound (t : V) (ht : t ∈ L) : (nbrs G.adj L t).length ≤ 2 :=
    Nat.le_of_not_gt (fun h => no ⟨t,ht,h⟩)
  obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
  let A := nbrs G.adj L t
  let rest := fun a => select (nbrs G.adj L a) (· ≠ t)
  have one (a : V) (ha : a ∈ A) : (rest a).length ≤ 1 := by
    obtain ⟨inside,ta⟩ := mem_select.mp ha
    have keep : t ∈ nbrs G.adj L a := mem_select.mpr ⟨ht,G.symm ta⟩
    have count := select_omit_length (nd.sublist List.filter_sublist) keep
    have two := bound a inside
    change (rest a).length + 1 = (nbrs G.adj L a).length at count
    omega
  have cover : L ⊆ t :: (A ++ A.flatMap rest) := by
    intro x hx
    by_cases eq : x = t
    · exact List.mem_cons.mpr (.inl eq)
    by_cases near : G.adj t x
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_select.mpr ⟨hx,near⟩))
    obtain ⟨w,hw,tw,xw⟩ := diam t ht x hx (Ne.symm eq) near
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨w,mem_select.mpr ⟨hw,tw⟩,mem_select.mpr ⟨mem_select.mpr ⟨hx,G.symm xw⟩,eq⟩⟩))
  have paths := total_le (xs := A) one
  rw [total_const] at paths
  have count := nd.length_le_of_subset cover
  simp only [List.length_cons,List.length_append,List.length_flatMap] at count
  change L.length ≤ A.length + total A (fun a => (rest a).length) + 1 at count
  have two : A.length ≤ 2 := bound t ht
  omega

/-- Vertices of L outside the closed neighborhood of t. -/
private def linkRemainder (G : Graph V) (L : List V) (t : V) :=
  select (select L (fun x => ¬ G.adj t x)) (· ≠ t)

@[simp] private theorem mem_linkRemainder {G : Graph V} {L : List V} {t x : V} :
    x ∈ G.linkRemainder L t ↔ x ∈ L ∧ ¬ G.adj t x ∧ x ≠ t := by
  simp [linkRemainder,and_assoc]

private theorem neighbors_remainder_partition {G : Graph V} {L : List V} (nd : L.Nodup) {t : V} (ht : t ∈ L) :
    L.Perm (nbrs G.adj L t ++ (t :: G.linkRemainder L t)) := by
  have ndA : (nbrs G.adj L t).Nodup := nd.sublist List.filter_sublist
  have ndR : (G.linkRemainder L t).Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have ndT := List.nodup_cons.mpr ⟨fun h => (mem_linkRemainder.mp h).2.2 rfl,ndR⟩
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_append.mpr ⟨ndA,ndT,?_⟩)).mpr
  · intro x
    simp only [List.mem_append,List.mem_cons,mem_linkRemainder,nbrs,mem_select]
    by_cases eq : x = t
    · subst x; simp [ht]
    · by_cases near : G.adj t x <;> simp [eq,near]
  · rintro x hx _ hy rfl
    rcases List.mem_cons.mp hy with rfl | h
    · exact G.irr _ (mem_select.mp hx).2
    · exact (mem_linkRemainder.mp h).2.1 (mem_select.mp hx).2

/-- If the cut through the neighbors of t and the cut obtained by moving
the middle vertex of the path both fail, the middle vertex must have at
least two neighbors on the other side. -/
private theorem path_of_no_almost_cut {G : Graph V} {L : List V} {t : V} (nd : L.Nodup)
    (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) (cap : (G.linkRemainder L t).length ≤ 3) :
    ∃ m p q, (G.linkRemainder L t).Perm [m,p,q] ∧ p ≠ q ∧ G.adj m p ∧ G.adj m q ∧
      2 ≤ (nbrs G.adj (nbrs G.adj L t) m).length := by
  let R := G.linkRemainder L t
  have memR {x} : x ∈ R ↔ x ∈ L ∧ ¬ G.adj t x ∧ x ≠ t := mem_linkRemainder
  have independent {x y : V} (tx : G.adj t x) (ty : G.adj t y) (xy : G.adj x y) : False :=
    tf ⟨tx,ty,xy⟩
  have fork : Fork G R := by
    apply Classical.byContradiction
    intro none
    obtain ⟨a,b,only⟩ := only_edge cap none t
    apply blocked
    refine ⟨G.adj t,a,b,?_⟩
    intro x hx y hy xy same
    by_cases tx : G.adj t x
    · exact False.elim (independent tx (same.mp tx) xy)
    have ty : ¬ G.adj t y := fun h => tx (same.mpr h)
    exact only x (memR.mpr ⟨hx,tx,fun e => ty (e ▸ xy)⟩)
      y (memR.mpr ⟨hy,ty,fun e => tx (e ▸ G.symm xy)⟩) xy
  obtain ⟨m,hm,p,hp,q,hq,pq,mp,mq⟩ := fork
  have ne₁ : m ≠ p := fun eq => G.irr p (eq ▸ mp)
  have ne₂ : m ≠ q := fun eq => G.irr q (eq ▸ mq)
  have triple : [m,p,q] ⊆ R := by simp [List.cons_subset,hm,hp,hq]
  have nd3 : [m,p,q].Nodup := by simp [ne₁,ne₂,pq]
  have cover := exhaust nd3 triple (by simpa using cap)
  have ndR : R.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨m,p,q,(List.perm_ext_iff_of_nodup ndR nd3).mpr (fun _ => ⟨fun h => cover h,fun h => triple h⟩),
    pq,mp,mq,?_⟩
  apply Nat.le_of_not_gt
  intro few
  let hits := nbrs G.adj (nbrs G.adj L t) m
  change hits.length < 2 at few
  have one : ∃ s, ∀ x ∈ L, G.adj t x → G.adj m x → x = s := by
    by_cases has : ∃ s, s ∈ hits
    · obtain ⟨s,hs⟩ := has
      exact ⟨s,fun _ hx tx mx => of_short (xs := hits) (by omega)
        (mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩) hs⟩
    · exact ⟨t,fun x hx tx mx => False.elim (has ⟨x,mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩⟩)⟩
  have left {x y : V} (hx : x ∈ L) (hy : y ∈ L) (xy : G.adj x y)
      (tx : ¬ G.adj t x) (ty : ¬ G.adj t y) (xm : x ≠ m) (ym : y ≠ m) : False := by
    have ix := cover (memR.mpr ⟨hx,tx,fun e => ty (e ▸ xy)⟩)
    have iy := cover (memR.mpr ⟨hy,ty,fun e => tx (e ▸ G.symm xy)⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ix iy
    rcases ix.resolve_left xm with rfl | rfl <;> rcases iy.resolve_left ym with rfl | rfl
    · exact G.irr _ xy
    · exact tf ⟨mp,mq,xy⟩
    · exact tf ⟨mq,mp,xy⟩
    · exact G.irr _ xy
  obtain ⟨s,only⟩ := one
  let side := fun x => G.adj t x ∨ x = m
  apply blocked
  refine ⟨side,m,s,?_⟩
  intro x hx y hy xy same
  by_cases sx : side x
  · have sy := same.mp sx
    rcases sx with tx | rfl <;> rcases sy with ty | rfl
    · exact False.elim (independent tx ty xy)
    · exact .inr ⟨only x hx tx (G.symm xy),rfl⟩
    · exact .inl ⟨rfl,only y hy ty xy⟩
    · exact False.elim (G.irr _ xy)
  · have sy : ¬ side y := fun h => sx (same.mpr h)
    exact False.elim (left hx hy xy (fun h => sx (.inl h)) (fun h => sy (.inl h))
      (fun h => sx (.inr h)) (fun h => sy (.inr h)))

private theorem almost_of_saturated {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length = 7)
    (tf : G.TriangleFree)
    (diam : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.adj a b → ∃ w ∈ L, G.adj a w ∧ G.adj b w) :
    G.AlmostCut L := by
  apply Classical.byContradiction
  intro blocked
  have pick : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length ∨
      (3 ≤ (nbrs G.adj L t).length ∧ ∀ z ∈ L, (nbrs G.adj L z).length ≤ 3) := by
    by_cases high : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length
    · obtain ⟨t,ht,deg⟩ := high
      exact ⟨t,ht,.inl deg⟩
    · obtain ⟨t,ht,deg⟩ := enough_degree nd size diam
      exact ⟨t,ht,.inr ⟨deg,fun z hz => Nat.le_of_not_gt (fun lt => high ⟨z,hz,lt⟩)⟩⟩
  obtain ⟨t,ht,deg⟩ := pick
  have partition := (neighbors_remainder_partition (G := G) nd ht).length_eq
  simp only [List.length_append,List.length_cons] at partition
  have small : (G.linkRemainder L t).length ≤ 3 := by rcases deg with h | ⟨h,_⟩ <;> omega
  obtain ⟨m,p,q,perm,pq,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked small
  have three : (G.linkRemainder L t).length = 3 := perm.length_eq
  rcases deg with high | ⟨_,low⟩
  · omega
  have members : [m,p,q] ⊆ G.linkRemainder L t := perm.symm.subset
  have hm := mem_linkRemainder.mp (members (by simp : m ∈ [m,p,q]))
  have hp := mem_linkRemainder.mp (members (by simp : p ∈ [m,p,q]))
  have hq := mem_linkRemainder.mp (members (by simp : q ∈ [m,p,q]))
  let H := nbrs G.adj (nbrs G.adj L t) m
  have ndH : H.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have off {x} (hx : ¬ G.adj t x) : x ∉ H := fun h => hx (mem_select.mp (mem_select.mp h).1).2
  have nd4 : (p :: q :: H).Nodup := by simp [pq,off hp.2.1,off hq.2.1,ndH]
  have sub : p :: q :: H ⊆ nbrs G.adj L m := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hp.1,mp⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hq.1,mq⟩
    exact mem_select.mpr ⟨(mem_select.mp (mem_select.mp hx).1).1,(mem_select.mp hx).2⟩
  have much := nd4.length_le_of_subset sub
  simp only [List.length_cons] at much
  have bound := low m hm.1
  change 2 ≤ H.length at hits
  omega

/-- Saturate the induced graph within these seven vertices. A saturated
triangle-free graph has a common neighbor for each missing edge. -/
private theorem almost_cut_seven (G : Graph (Fin n)) {L : List (Fin n)} (nd : L.Nodup) (size : L.length = 7)
    (tf : G.TriangleFree) (inside : ∀ {x y}, G.adj x y → x ∈ L ∧ y ∈ L) : G.AlmostCut L := by
  let ok := fun F : Graph (Fin n) => G.Sub F ∧ F.TriangleFree ∧
    ∀ ⦃x y⦄, F.adj x y → x ∈ L ∧ y ∈ L
  let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize ok (fun F => cap - F.edgeCount) (seed := G)
    ⟨fun ⦃_ _⦄ e => e,tf,fun ⦃_ _⦄ e => inside e⟩
  have diam (a : Fin n) (ha : a ∈ L) (b : Fin n) (hb : b ∈ L) (ne : a ≠ b) (miss : ¬ F.adj a b) :
      ∃ w ∈ L, F.adj a w ∧ F.adj b w := by
    apply Classical.byContradiction
    intro none
    have apart : ¬ ∃ w, F.adj a w ∧ F.adj b w :=
      fun ⟨w,aw,bw⟩ => none ⟨w,(hF.2.2 aw).2,aw,bw⟩
    let J := F.add a b ne
    have keep : ok J := by
      refine ⟨fun ⦃_ _⦄ h => .inl (hF.1 h),fun ⦃_ _ _⦄ tri => hF.2.1 (triangle_of_add ne apart tri),?_⟩
      intro x y h
      rcases h with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hF.2.2 old
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
    have more := edgeCount_lt (F := F) (G := J) (fun ⦃_ _⦄ e => .inl e) (.inr (.inl ⟨rfl,rfl⟩)) miss
    have bound : J.edgeCount ≤ cap := List.length_filter_le ..
    have opt := best J keep
    omega
  obtain ⟨side,a,b,cut⟩ := almost_of_saturated nd size hF.2.1 diam
  exact ⟨side,a,b,fun x hx y hy e same => cut x hx y hy (hF.1 e) same⟩

end
end Erdos151Global.Graph
end

section
/- The eight-vertex link bound from Exten298's EightRegularCore.md.
An eight-vertex triangle-free graph with no bipartition having at most
one internal edge has degree sum at most 24. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type}

/-- Count ordered adjacent pairs with their endpoints in A and B respectively. -/
private def incidences (G : Graph V) (A B : List V) :=
  total A (fun a => total B (fun b => flag (G.adj a b)))

private theorem incidences_comm (G : Graph V) (A B : List V) :
    incidences G A B = incidences G B A := by
  unfold incidences
  rw [total_swap]
  apply total_eq
  intro b _
  apply total_eq
  intro a _
  rw [show (G.adj a b) = (G.adj b a) from propext ⟨G.symm,G.symm⟩]

/-- Each edge across the partition contributes twice to the degree sum. -/
private theorem degree_sum_partition (G : Graph V) {L A B : List V} (part : L.Perm (A ++ B)) :
    total L (fun x => (nbrs G.adj L x).length) =
      incidences G A A + 2 * incidences G A B + incidences G B B := by
  have split (X Y Z : List V) : incidences G X (Y ++ Z) = incidences G X Y + incidences G X Z := by
    rw [incidences_comm G X (Y ++ Z),incidences_comm G X Y,incidences_comm G X Z]
    exact total_append ..
  have permute (X : List V) : incidences G L X = incidences G (A ++ B) X :=
    (part.map (fun a => total X (fun b => flag (G.adj a b)))).sum_nat
  calc
    _ = incidences G L L := total_eq (fun x _ => (total_flag L (G.adj x)).symm)
    _ = incidences G (A ++ B) L := permute L
    _ = incidences G L (A ++ B) := incidences_comm G _ _
    _ = incidences G (A ++ B) (A ++ B) := permute _
    _ = incidences G A (A ++ B) + incidences G B (A ++ B) := total_append ..
    _ = _ := by rw [split,split,incidences_comm G B A]; omega

private theorem no_internal_incidences {G : Graph V} {A : List V}
    (indep : G.Independent A) : incidences G A A = 0 := by
  have row (a : V) (ha : a ∈ A) : total A (fun b => flag (G.adj a b)) = 0 := by
    have zero := total_eq (xs := A) (f := fun b => flag (G.adj a b)) (g := fun _ => 0)
      (fun b hb => by simp [flag,indep a ha b hb])
    simpa only [total_const,Nat.mul_zero] using zero
  exact (total_eq row).trans (by simp [total_const])

/-- A member of A joined to the middle of the path misses both ends.
Each remaining member can meet at most the two ends. -/
private theorem path_cross_count {G : Graph V} {A : List V} {t m p q : V}
    (tf : G.TriangleFree) (neighbors : ∀ a ∈ A, G.adj t a) (mp : G.adj m p) (mq : G.adj m q) :
    incidences G A [t,m,p,q] + (nbrs G.adj A m).length ≤ A.length * 3 := by
  have row (a : V) (ha : a ∈ A) :
      total [t,m,p,q] (fun x => flag (G.adj a x)) + flag (G.adj m a) ≤ 3 := by
    have at' := G.symm (neighbors a ha)
    by_cases ma : G.adj m a
    · have ap : ¬ G.adj a p := fun e => tf ⟨ma,mp,e⟩
      have aq : ¬ G.adj a q := fun e => tf ⟨ma,mq,e⟩
      simp [flag,at',G.symm ma,ap,aq,ma]
    · have am : ¬ G.adj a m := fun e => ma (G.symm e)
      by_cases ap : G.adj a p <;> by_cases aq : G.adj a q <;> simp [flag,at',am,ap,aq,ma]
  have count := total_le (xs := A) row
  rw [total_add,total_flag,total_const] at count
  exact count

/-- The degree sum of an eight-vertex triangle-free graph whose every
bipartition leaves at least two internal edges is at most twenty-four. -/
private theorem degree_sum_le_twenty_four {G : Graph V} {L : List V} (nd : L.Nodup)
    (eight : L.length = 8) (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) :
    total L (fun x => (nbrs G.adj L x).length) ≤ 24 := by
  by_cases high : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length
  case neg =>
    have bound := total_le (xs := L) (f := fun x => (nbrs G.adj L x).length) (g := fun _ => 3)
      (fun x hx => Nat.le_of_not_gt (fun large => high ⟨x,hx,large⟩))
    simpa only [total_const,eight] using bound
  case pos =>
    obtain ⟨t,ht,high⟩ := high
    let A := nbrs G.adj L t
    have partition := neighbors_remainder_partition (G := G) nd ht
    have size := partition.length_eq
    simp only [List.length_append,List.length_cons] at size
    obtain ⟨m,p,q,path,_,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked
      (show (G.linkRemainder L t).length ≤ 3 by omega)
    have three : (G.linkRemainder L t).length = 3 := path.length_eq
    have four : A.length = 4 := by change (nbrs G.adj L t).length = 4; omega
    have part : L.Perm (A ++ [t,m,p,q]) := partition.trans (List.Perm.append_left A (path.cons t))
    have inR := path.symm.subset
    have tm := (mem_linkRemainder.mp (inR (by simp : m ∈ [m,p,q]))).2.1
    have tp := (mem_linkRemainder.mp (inR (by simp : p ∈ [m,p,q]))).2.1
    have tq := (mem_linkRemainder.mp (inR (by simp : q ∈ [m,p,q]))).2.1
    have pq : ¬ G.adj p q := fun e => tf ⟨mp,mq,e⟩
    have reverse {x y : V} (no : ¬ G.adj x y) : ¬ G.adj y x := fun e => no (G.symm e)
    have internal : incidences G [t,m,p,q] [t,m,p,q] = 4 := by
      simp [incidences,flag,G.irr,tm,tp,tq,reverse tm,reverse tp,reverse tq,
        mp,mq,G.symm mp,G.symm mq,pq,reverse pq]
    have indep : G.Independent A := fun x hx y hy xy =>
      tf ⟨(mem_select.mp hx).2,(mem_select.mp hy).2,xy⟩
    have cross := path_cross_count (A := A) tf (fun _ h => (mem_select.mp h).2) mp mq
    change 2 ≤ (nbrs G.adj A m).length at hits
    have sum := degree_sum_partition G part
    rw [no_internal_incidences indep,internal] at sum
    omega

end
end Erdos151Global.Graph
end

section
/- The minimum-degree-eight theorem for a K4-free edge-minimal triangle-Ramsey
core, in the range needed by H3. The proof extends a coloring over a
vertex using the almost-bipartite seven-vertex link. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}

private def fromCover (G R B : Graph V) (tfR : R.TriangleFree) (tfB : B.TriangleFree)
    (edge : ∀ {x y}, G.adj x y ↔ R.adj x y ∨ B.adj x y) : G.Coloring := by
  let B' : Graph V := { adj := fun x y => B.adj x y ∧ ¬ R.adj x y
                        symm := fun h => ⟨B.symm h.1,fun r => h.2 (R.symm r)⟩
                        irr := fun x h => B.irr x h.1 }
  refine ⟨R,B',?_,fun r b => b.2 r,tfR,fun ⦃_ _ _⦄ tri => tfB ⟨tri.1.1,tri.2.1.1,tri.2.2.1⟩⟩
  intro x y
  refine edge.trans ⟨?_,fun h => h.elim Or.inl (fun b => .inr b.1)⟩
  intro h
  by_cases r : R.adj x y
  · exact .inl r
  · exact .inr ⟨h.resolve_left r,r⟩

private def attach (H G : Graph V) (v : V) (red : V → Prop) : Graph V where
  adj x y := H.adj x y ∨ (x = v ∧ G.adj v y ∧ red y) ∨ (y = v ∧ G.adj v x ∧ red x)
  symm := fun h => h.elim (fun e => .inl (H.symm e)) (fun e => .inr e.symm)
  irr x h := by
    rcases h with old | ⟨rfl,vx,_⟩ | ⟨rfl,vx,_⟩
    · exact H.irr x old
    · exact G.irr _ vx
    · exact G.irr _ vx

private theorem tf_attach {G H : Graph V} {v : V} {red : V → Prop} (tf : H.TriangleFree)
    (isolated : ∀ x, ¬ H.adj v x)
    (ok : ∀ {x y}, G.adj v x → G.adj v y → red x → red y → ¬ H.adj x y) :
    (attach H G v red).TriangleFree := by
  let F := attach H G v red
  have spoke {x} (h : F.adj v x) : G.adj v x ∧ red x := by
    rcases h with old | ⟨_,ok⟩ | ⟨_,vv,_⟩
    · exact False.elim (isolated _ old)
    · exact ok
    · exact False.elim (G.irr v vv)
  have old {x y} (xy : F.adj x y) (xv : x ≠ v) (yv : y ≠ v) : H.adj x y :=
    xy.resolve_right (fun h => h.elim (fun e => xv e.1) (fun e => yv e.1))
  have atV {x y} (vx : F.adj v x) (vy : F.adj v y) (xy : F.adj x y) : False :=
    ok (spoke vx).1 (spoke vy).1 (spoke vx).2 (spoke vy).2
      (old xy (fun e => F.irr v (e ▸ vx)) (fun e => F.irr v (e ▸ vy)))
  intro a b c tri
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases av : a = v
  · subst a; exact atV ab ac bc
  by_cases bv : b = v
  · subst b; exact atV (F.symm ab) bc ac
  by_cases cv : c = v
  · subst c; exact atV (F.symm ac) (F.symm bc) ab
  exact tf ⟨old ab av bv,old ac av cv,old bc bv cv⟩

private theorem extend_over_cut {G : Graph V} {v : V}
    (col : (G.prune v (fun _ => True)).Coloring) (side : V → Prop) (a b : V)
    (cut : ∀ {x y}, G.adj v x → G.adj v y → G.adj x y →
      (side x ↔ side y) → SameEdge a b x y) : Nonempty G.Coloring := by
  classical
  let red := fun x => (side x ↔ side a) ↔ ¬ col.red.adj a b
  have parity {x y} (eq : red x ↔ red y) : side x ↔ side y := by
    change (((side x ↔ side a) ↔ ¬ col.red.adj a b) ↔ ((side y ↔ side a) ↔ ¬ col.red.adj a b)) at eq
    grind only
  have redOk {x y} (vx : G.adj v x) (vy : G.adj v y) (rx : red x) (ry : red y) (xy : col.red.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inl xy)).1 (parity ⟨fun _ => ry,fun _ => rx⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rx.mp Iff.rfl xy
    · exact ry.mp Iff.rfl (col.red.symm xy)
  have blueOk {x y} (vx : G.adj v x) (vy : G.adj v y) (bx : ¬ red x) (by' : ¬ red y) (xy : col.blue.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inr xy)).1
      (parity ⟨fun r => False.elim (bx r),fun r => False.elim (by' r)⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bx ⟨fun _ r => col.disjoint r xy,fun _ => Iff.rfl⟩
    · exact by' ⟨fun _ r => col.disjoint r (col.blue.symm xy),fun _ => Iff.rfl⟩
  have oldIso {x} (edge : (G.prune v (fun _ => True)).adj v x) : False := edge.2.1 ⟨rfl,trivial⟩
  let R := attach col.red G v red
  let B := attach col.blue G v (fun x => ¬ red x)
  refine ⟨fromCover G R B (tf_attach col.redFree (fun _ h => oldIso (col.edge.mpr (.inl h))) redOk)
    (tf_attach col.blueFree (fun _ h => oldIso (col.edge.mpr (.inr h))) blueOk) ?_⟩
  intro x y
  constructor
  · intro xy
    by_cases xv : x = v
    · subst x
      by_cases h : red y
      · exact .inl (.inr (.inl ⟨rfl,xy,h⟩))
      · exact .inr (.inr (.inl ⟨rfl,xy,h⟩))
    by_cases yv : y = v
    · subst y
      by_cases h : red x
      · exact .inl (.inr (.inr ⟨rfl,G.symm xy,h⟩))
      · exact .inr (.inr (.inr ⟨rfl,G.symm xy,h⟩))
    have kept : (G.prune v (fun _ => True)).adj x y := ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact (col.edge.mp kept).elim (fun r => .inl (.inl r)) (fun b => .inr (.inl b))
  · rintro ((old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩) | (old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩))
    · exact (col.edge.mpr (.inl old)).1
    · exact e
    · exact G.symm e
    · exact (col.edge.mpr (.inr old)).1
    · exact e
    · exact G.symm e

/-- Edges of the graph induced by the neighbors of v, on the original vertex type. -/
private def link (G : Graph V) (v : V) : Graph V where
  adj x y := G.adj v x ∧ G.adj v y ∧ G.adj x y
  symm := fun h => ⟨h.2.1,h.1,G.symm h.2.2⟩
  irr x h := G.irr x h.2.2

private theorem triangleFree_link {G : Graph V} (four : G.FourFree) (v : V) : (G.link v).TriangleFree :=
  fun ⦃_ _ _⦄ tri => four tri.1.1 tri.1.2.1 tri.2.1.2.1 tri.1.2.2 tri.2.1.2.2 tri.2.2.2.2

/-- An almost-bipartite link would extend a coloring after deleting all spokes. -/
private theorem EdgeMinimal.no_almost_cut_link {G : Graph V} (minimal : G.EdgeMinimal) {v : V}
    (active : ∃ w, G.adj v w) {L : List V} (inL : ∀ {x}, G.adj v x → x ∈ L) :
    ¬ (G.link v).AlmostCut L := by
  rintro ⟨side,a,b,cut⟩
  obtain ⟨w,vw⟩ := active
  obtain ⟨col⟩ := minimal.2 (G.prune v (fun _ => True)) (fun ⦃_ _⦄ e => e.1)
    ⟨v,w,vw,fun e => e.2.1 ⟨rfl,trivial⟩⟩
  exact minimal.1 (extend_over_cut col side a b
    (fun vx vy xy same => cut _ (inL vx) _ (inL vy) ⟨vx,vy,xy⟩ same))

private theorem EdgeMinimal.degree_at_least_eight {G : Graph (Fin n)} (minimal : G.EdgeMinimal)
    (four : G.FourFree) (order : 7 ≤ n) {v : Fin n} (active : ∃ w, G.adj v w) :
    8 ≤ (nbrs G.adj (List.finRange n) v).length := by
  apply Nat.le_of_not_gt
  intro small
  let A := nbrs G.adj (List.finRange n) v
  change A.length < 8 at small
  let rest := select (List.finRange n) (fun x => ¬ G.adj v x)
  let L := A ++ rest.take (7 - A.length)
  have sizeA : A.length ≤ 7 := by omega
  have both := length_split (List.finRange n) (G.adj v)
  change A.length + rest.length = _ at both
  rw [List.length_finRange] at both
  have size : L.length = 7 := by
    simp only [L,List.length_append,List.length_take,Nat.min_eq_left (show 7-A.length ≤ rest.length by omega)]
    omega
  have ndA : A.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ndRest : rest.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have nd : L.Nodup := List.nodup_append.mpr ⟨ndA,ndRest.sublist (List.take_sublist ..),by
    rintro x hx _ hy rfl
    exact (mem_select.mp (List.mem_of_mem_take hy)).2 (mem_select.mp hx).2⟩
  have inL {x} (vx : G.adj v x) : x ∈ L := List.mem_append_left _ (mem_select.mpr ⟨List.mem_finRange x,vx⟩)
  exact minimal.no_almost_cut_link active inL
    (almost_cut_seven (G.link v) nd size (triangleFree_link four v) (fun h => ⟨inL h.1,inL h.2.1⟩))

end
end Erdos151Global.Graph
end

section
/- The exceptional-center theorem applied to the actual center, links
and complement of an embedded Ramsey core. -/
namespace Erdos151Global.Graph
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange Erdos151Order105
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}

private def neighbors (G : Graph (Fin n)) (v : Fin n) := nbrs G.adj (List.finRange n) v
private def extras (F C : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => F.adj v x ∧ ¬ C.adj v x)
private def exterior (F : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => x ≠ v ∧ ¬ F.adj v x)
private def anchors (F C : Graph (Fin n)) (v : Fin n) := C.neighbors v ++ F.extras C v
private def world (F C : Graph (Fin n)) (v : Fin n) := v :: (F.anchors C v ++ F.exterior v)

@[simp] private theorem mem_neighbors {G : Graph (Fin n)} {v x : Fin n} :
    x ∈ G.neighbors v ↔ G.adj v x := by simp [neighbors,nbrs,List.mem_finRange]

@[simp] private theorem mem_extras {v x : Fin n} :
    x ∈ F.extras C v ↔ F.adj v x ∧ ¬ C.adj v x := by simp [extras,List.mem_finRange]

@[simp] private theorem mem_exterior {v x : Fin n} :
    x ∈ F.exterior v ↔ x ≠ v ∧ ¬ F.adj v x := by simp [exterior,List.mem_finRange]

private theorem mem_anchors (sub : C.Sub F) {v x : Fin n} : x ∈ F.anchors C v ↔ F.adj v x := by
  simp only [anchors,List.mem_append,mem_neighbors,mem_extras]
  exact ⟨fun h => h.elim (fun e => sub e) And.left,fun e => by
    by_cases c : C.adj v x
    · exact .inl c
    · exact .inr ⟨e,c⟩⟩

private theorem world_covers (sub : C.Sub F) (v x : Fin n) : x ∈ F.world C v := by
  by_cases eq : x = v
  · simp [world,eq]
  by_cases adj : F.adj v x
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((mem_anchors sub).mpr adj))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exterior.mpr ⟨eq,adj⟩))

private theorem world_nodup (sub : C.Sub F) (v : Fin n) : (F.world C v).Nodup := by
  have core : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have extra : (F.extras C v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have out : (F.exterior v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have split : (F.anchors C v).Nodup := List.nodup_append.mpr ⟨core,extra,by
    rintro x hx _ hy rfl
    exact (mem_extras.mp hy).2 (mem_neighbors.mp hx)⟩
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨split,out,?_⟩⟩
  · intro hv
    rcases List.mem_append.mp hv with h | h
    · exact F.irr v ((mem_anchors sub).mp h)
    · exact (mem_exterior.mp h).1 rfl
  · rintro x hx _ hy rfl
    exact (mem_exterior.mp hy).2 ((mem_anchors sub).mp hx)

private theorem world_order (sub : C.Sub F) (v : Fin n) : (F.world C v).length = n := by
  have upper := (world_nodup sub v).length_le_of_subset (fun x _ => List.mem_finRange x)
  have lower := (List.nodup_finRange n).length_le_of_subset (fun x _ => world_covers sub v x)
  simp only [List.length_finRange] at upper lower
  omega

/-- Each edge of the core link is counted once using the order on its endpoints. -/
private def linkEdges (C : Graph (Fin n)) (v : Fin n) :=
  total (C.neighbors v) (fun a => (select (C.neighbors v) (fun b => a < b ∧ C.adj a b)).length)

private theorem link_double_count (C : Graph (Fin n)) (v : Fin n) :
    2 * C.linkEdges v = total (C.neighbors v) (fun a => (nbrs C.adj (C.neighbors v) a).length) := by
  let ns := C.neighbors v
  let up := fun (a b : Fin n) => flag (a < b ∧ C.adj a b)
  have split (a b : Fin n) : flag (C.adj a b) = up a b + up b a := by
    by_cases e : C.adj a b
    · have ne : a ≠ b := fun eq => C.irr b (eq ▸ e)
      by_cases lt : a < b
      · simp [up,flag,e,lt,show ¬ b < a by omega]
      · simp [up,flag,e,C.symm e,lt,show b < a by omega]
    · have back : ¬ C.adj b a := fun h => e (C.symm h)
      simp [up,flag,e,back]
  have row (a : Fin n) : (nbrs C.adj ns a).length = total ns (up a) + total ns (fun b => up b a) := by
    rw [← total_add]
    exact (total_flag ns (C.adj a)).symm.trans (total_eq (fun b _ => split a b))
  have count := total_eq (xs := ns) (fun a _ => row a)
  rw [total_add,total_swap ns ns (fun a b => up b a)] at count
  have oriented : C.linkEdges v = total ns (fun a => total ns (up a)) :=
    total_eq (fun a _ => (total_flag ns (fun b => a < b ∧ C.adj a b)).symm)
  change 2 * C.linkEdges v = total ns (fun a => (nbrs C.adj ns a).length)
  rw [oriented,Nat.two_mul]
  exact count.symm

/-- At a degree-eight vertex of a K4-free edge-minimal Ramsey core, the
eight core neighbors span at most twelve unordered core edges. -/
private theorem EdgeMinimal.link_edges_le_twelve (minimal : C.EdgeMinimal) (four : C.FourFree)
    {v : Fin n} (eight : (C.neighbors v).length = 8) : C.linkEdges v ≤ 12 := by
  let L := C.neighbors v
  have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (C.neighbors v).length by omega)
  have blocked : ¬ (C.link v).AlmostCut L :=
    minimal.no_almost_cut_link ⟨w,mem_neighbors.mp hw⟩ (fun e => mem_neighbors.mpr e)
  have bound := degree_sum_le_twenty_four nd eight (triangleFree_link four v) blocked
  have same (a : Fin n) (ha : a ∈ L) : nbrs (C.link v).adj L a = nbrs C.adj L a := by
    apply List.filter_congr
    intro b hb
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun e => e.2.2,fun e => ⟨mem_neighbors.mp ha,mem_neighbors.mp hb,e⟩⟩
  have degrees := total_eq (xs := L) (fun a ha => congrArg List.length (same a ha))
  have twice := link_double_count C v
  change 2 * C.linkEdges v = total L (fun a => (nbrs C.adj L a).length) at twice
  change total L (fun a => (nbrs (C.link v).adj L a).length) ≤ 24 at bound
  omega

private def centerData (F C : Graph (Fin n)) (v : Fin n) : Center :=
  ⟨(C.neighbors v).length,(F.anchors C v).length,C.linkEdges v⟩

private theorem link_le_host (sub : C.Sub F) (v : Fin n) :
    2 * C.linkEdges v ≤ total (F.anchors C v) (fun a => (nbrs F.adj (F.anchors C v) a).length) := by
  rw [link_double_count]
  have row (a : Fin n) : (nbrs C.adj (C.neighbors v) a).length ≤ (nbrs F.adj (F.anchors C v) a).length := by
    have nd : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro b hb
    obtain ⟨inCore,ab⟩ := mem_select.mp hb
    exact mem_select.mpr ⟨List.mem_append_left _ inCore,sub ab⟩
  have rows := total_le (xs := C.neighbors v) (fun a _ => row a)
  change _ ≤ total (C.neighbors v ++ F.extras C v) _
  rw [total_append]
  omega

private theorem core_edges_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) {a b : Fin n} (ab : C.adj a b) :
    ¬ Bare F.adj a b := by
  obtain ⟨z,_,_,⟨az,bz⟩,_⟩ := minimal.two_triangles ab
  exact fun bare => bare.2 ⟨z,sub az,sub bz⟩

private def CoreMinEight (C : Graph (Fin n)) :=
  ∀ v, (∃ w, C.adj v w) → 8 ≤ (C.neighbors v).length

private theorem sub_four (sub : C.Sub F) (four : F.FourFree) : C.FourFree := by
  intro a b c d ab ac ad bc bd cd
  exact four (sub ab) (sub ac) (sub ad) (sub bc) (sub bd) (sub cd)

private theorem local_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) (v s : Fin n) :
    (C.neighbors s).length ≤ nonbareDegree F.adj (F.world C v) s := by
  have nd : (C.neighbors s).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  apply nd.length_le_of_subset
  intro x hx
  have e := mem_neighbors.mp hx
  exact mem_select.mpr ⟨world_covers sub v x,sub e,core_edges_nonbare sub minimal e⟩

private theorem local_kinds (sub : C.Sub F) (kinds : F.HostKinds) (v x : Fin n) :
    Pure F.adj x ∨ 5 ≤ nonbareDegree F.adj (F.world C v) x := by
  rcases kinds x with pure | five
  · exact .inl pure
  · apply Or.inr
    apply Nat.le_trans five
    have nd : (F.TriangleNeighbors x).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    exact nd.length_le_of_subset (fun z hz => mem_select.mpr ⟨world_covers sub v z,(mem_select.mp hz).2⟩)


private theorem safe_of_exceptional_core_center16 (four : F.FourFree) (sub : C.Sub F)
    (minimal : C.EdgeMinimal) (kinds : F.HostKinds)
    (v : Fin n) (exceptional : Exceptional105 n (F.centerData C v)) : F.HasSafe 16 := by
  have order : 7 ≤ n := by
    have := exceptional.1; omega
  apply free_sixteen_of_exceptional_center105 F.adj F.symm F.irr (fun h => four h) v
    (C.neighbors v) (F.extras C v) (F.exterior v) (world_nodup sub v) (world_order sub v)
    (C.linkEdges v) exceptional (link_le_host sub v)
    (fun _ hs => F.symm ((mem_anchors sub).mp hs))
  · intro s hs
    exact Nat.le_trans (minimal.degree_at_least_eight (sub_four sub four) order ⟨v,C.symm (mem_neighbors.mp hs)⟩)
      (local_nonbare sub minimal v s)
  · exact fun _ hs => core_edges_nonbare sub minimal (C.symm (mem_neighbors.mp hs))
  · exact fun p _ => local_kinds sub kinds v p

private structure ReducedCore16 (F C : Graph (Fin n)) : Prop where
  four : F.FourFree
  bad : ¬ F.HasSafe 16
  radius : F.DiameterTwo
  kinds : F.HostKinds
  sub : C.Sub F
  minimal : C.EdgeMinimal

private theorem exists_reduced_core16 (threshold : RamseyThreshold n 16)
    (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe 16) :
    ∃ F C : Graph (Fin n), ReducedCore16 F C := by
  obtain ⟨F,h4,hbad,radius,kinds⟩ := exists_selected_host G four bad
  obtain ⟨C,sub,minimal⟩ := exists_minimal_core F (ramsey_of_counterexample F threshold hbad)
  exact ⟨F,C,h4,hbad,radius,kinds,sub,minimal⟩

private theorem ReducedCore16.min_eight (h : ReducedCore16 F C) (order : 7 ≤ n) : C.CoreMinEight :=
  fun _ hv => h.minimal.degree_at_least_eight (sub_four h.sub h.four) order hv

private theorem ReducedCore16.eight_link (h : ReducedCore16 F C) {v : Fin n}
    (eight : (C.neighbors v).length = 8) : C.linkEdges v ≤ 12 :=
  h.minimal.link_edges_le_twelve (sub_four h.sub h.four) eight

private theorem ReducedCore16.nonexceptional (h : ReducedCore16 F C) (v : Fin n) :
    ¬ Exceptional105 n (F.centerData C v) :=
  fun e => h.bad (safe_of_exceptional_core_center16 h.four h.sub h.minimal h.kinds v e)

private theorem ReducedCore16.degree_bound (h : ReducedCore16 F C) (v : Fin n) :
    (F.anchors C v).length ≤ 15 := by
  have G := neighborhood_under_no_sixteen (E := F.adj) F.symm F.irr (fun e => h.four e)
    (world_nodup h.sub v) (fun _ hx => F.symm ((mem_anchors h.sub).mp hx)) h.bad
  exact G.cap _ G.distinct G.safe

private def activeVertices (C : Graph (Fin n)) :=
  select (List.finRange n) (fun v => ∃ w, C.adj v w)

private def centers (F C : Graph (Fin n)) := (C.activeVertices).map (F.centerData C)

private structure CoreBounds16 (F C : Graph (Fin n)) : Prop where
  rank : total C.activeVertices (fun v => 3 * (C.neighbors v).length) ≤
    total C.activeVertices (fun v => 2 * C.linkEdges v)
  notRegular : ∃ v ∈ C.activeVertices, (C.neighbors v).length ≠ 8
  pivot : ∀ v ∈ C.activeVertices, 9 ≤ (F.anchors C v).length →
    2 * C.linkEdges v + 7 * (C.neighbors v).length + 4 * (n - 1 - (F.anchors C v).length) ≤
    28 * (F.anchors C v).length + allowance16 (F.anchors C v).length

private theorem safe_sixteen_of_core_bounds (order : 105 ≤ n) (threshold : RamseyThreshold n 16)
    (counts : ∀ F C : Graph (Fin n), ReducedCore16 F C → CoreBounds16 F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 16 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,C,h⟩ := exists_reduced_core16 threshold G four bad
  have H := counts F C h
  apply centerContradiction (F.centers C)
  · simpa only [centers,List.map_map,Function.comp_def,centerData,total] using H.rank
  · obtain ⟨v,hv,other⟩ := H.notRegular
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,other⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    apply centerBound16 _ order (h.min_eight (by omega) v (mem_select.mp hv).2) _ (h.degree_bound v)
      (fun eight => h.eight_link eight) (H.pivot v hv) (h.nonexceptional v)
    simp [centerData,anchors]

end
end Erdos151Global.Graph
end

section
/- Integer elimination for the triangle-by-edge incidence equations.
A homogeneous system with fewer equations than unknowns has a nonzero
integer solution. The proof eliminates one variable without division. -/
namespace Erdos151Incidence

private def dot {V : Type} (xs : List V) (a w : V → Int) : Int :=
  (xs.map (fun x => a x * w x)).sum

private theorem dot_elim {V : Type} (xs : List V) (a b w : V → Int) (p q : Int) :
    dot xs (fun x => p * b x - q * a x) w = p * dot xs b w - q * dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change (p * b x - q * a x) * w x + dot xs (fun z => p * b z - q * a z) w =
      p * (b x * w x + dot xs b w) - q * (a x * w x + dot xs a w)
    rw [ih]
    grind only

private theorem dot_scaled {V : Type} (xs : List V) (a b w : V → Int) (p : Int)
    (h : ∀ x ∈ xs, b x = p * w x) : dot xs a b = p * dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change a x * b x + dot xs a b = p * (a x * w x + dot xs a w)
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind only

private theorem sum_perm {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b

private theorem kernel_of_fewer {V : Type} (xs : List V) (nd : xs.Nodup) (rows : List (V → Int))
    (short : rows.length < xs.length) :
    ∃ w : V → Int, (∃ x ∈ xs, w x ≠ 0) ∧ ∀ a ∈ rows, dot xs a w = 0 := by
  classical
  generalize lenEq : rows.length = k
  induction k generalizing xs rows with
  | zero =>
    have empty := List.length_eq_zero_iff.mp lenEq
    subst rows
    obtain ⟨x,mem⟩ := List.length_pos_iff_exists_mem.mp short
    exact ⟨fun _ => 1,⟨x,mem,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨a,rows,rfl⟩ := List.exists_cons_of_ne_nil (show rows ≠ [] by rintro rfl; simp at lenEq)
    have sizeRows : rows.length = k := by simpa using lenEq
    by_cases pivot : ∃ x ∈ xs, a x ≠ 0
    · obtain ⟨x,mem,nonzero⟩ := pivot
      let rest := xs.erase x
      have perm : xs.Perm (x :: rest) := List.perm_cons_erase mem
      have clean := List.nodup_cons.mp (perm.nodup_iff.mp nd)
      let eliminate := fun (b : V → Int) y => a x * b y - b x * a y
      have size := perm.length_eq
      simp only [List.length_cons] at size short
      obtain ⟨w,⟨y,hy,wy⟩,zero⟩ := ih rest clean.2 (rows.map eliminate)
        (by simp; omega) (by simpa using sizeRows)
      let w' := fun z => if z = x then -(dot rest a w) else a x * w z
      have outside : ∀ z ∈ rest, w' z = a x * w z := fun z hz => by
        have ne : z ≠ x := fun eq => clean.1 (eq ▸ hz)
        simp [w',ne]
      refine ⟨w',⟨y,perm.symm.subset (by simp [hy]),?_⟩,?_⟩
      · rw [outside y hy]
        exact Int.mul_ne_zero nonzero wy
      · intro b hb
        have order := sum_perm (perm.map (fun z => b z * w' z))
        change dot xs b w' = b x * w' x + dot rest b w' at order
        rw [order,dot_scaled rest b w' w (a x) outside,show w' x = -(dot rest a w) by simp [w']]
        rcases List.mem_cons.mp hb with rfl | tail
        · grind only
        · have h := zero (eliminate b) (List.mem_map.mpr ⟨b,tail,rfl⟩)
          change dot rest (fun z => a x * b z - b x * a z) w = 0 at h
          rw [dot_elim] at h
          grind only
    · obtain ⟨w,pos,zero⟩ := ih xs nd rows (by simp at short; omega) sizeRows
      refine ⟨w,pos,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | tail
      · have allZero : ∀ x ∈ xs, b x * w x = 0 := fun x hx => by
          rw [show b x = 0 from Classical.byContradiction (fun n => pivot ⟨x,hx,n⟩), Int.zero_mul]
        unfold dot
        rw [List.map_congr_left (g := fun _ => (0 : Int)) allZero]
        simp [List.map_const']
      · exact zero b tail

end Erdos151Incidence
end

section
/- The triangle incidence inequality for a finite edge-minimal Ramsey graph.
Edges and triangles appear once, in increasing vertex order. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange Erdos151Incidence
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}

private abbrev EdgeKey (n : Nat) := Fin n × Fin n
private abbrev TriKey (n : Nat) := Fin n × Fin n × Fin n

private def key (a b : Fin n) : EdgeKey n := if a < b then (a,b) else (b,a)
private theorem key_comm (a b : Fin n) : key a b = key b a := by
  by_cases eq : a = b
  · subst b; rfl
  · by_cases lt : a < b <;> simp [key,lt,show (b < a) = (¬ a < b) by apply propext; omega]
private theorem key_lt {a b : Fin n} (h : a < b) : key a b = (a,b) := by
  simp [key,h]

private def edgeKeys (C : Graph (Fin n)) :=
  select (pairs (List.finRange n) (List.finRange n)) (fun e => e.1 < e.2 ∧ C.adj e.1 e.2)
private def triKeys (C : Graph (Fin n)) :=
  let vs := List.finRange n
  select (pairs vs (pairs vs vs)) (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ C.Triangle t.1 t.2.1 t.2.2)

@[simp] private theorem edgeKeys_mem {a b : Fin n} : (a,b) ∈ C.edgeKeys ↔ a < b ∧ C.adj a b :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a) (List.mem_finRange b),h⟩⟩

@[simp] private theorem triKeys_mem {a b c : Fin n} : (a,b,c) ∈ C.triKeys ↔ a < b ∧ b < c ∧ C.Triangle a b c :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a)
    (mem_pairs (List.mem_finRange b) (List.mem_finRange c)),h⟩⟩

private theorem pairs_nodup {V W : Type} {xs : List V} {ys : List W} (a : xs.Nodup) (b : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have clean := List.nodup_cons.mp a
    apply List.nodup_append.mpr
    refine ⟨?_,ih clean.2,?_⟩
    · refine List.Nodup.map (f := fun y => (x, y)) ?_ b
      intro a c eq
      exact (Prod.mk.inj eq).2
    · rintro _ ha _ hb rfl
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,hz,other⟩ := List.mem_flatMap.mp hb
      obtain ⟨_,_,eq⟩ := List.mem_map.mp other
      exact clean.1 ((Prod.mk.inj eq).1 ▸ hz)

private theorem edgeKeys_nodup (C : Graph (Fin n)) : C.edgeKeys.Nodup :=
  (pairs_nodup (List.nodup_finRange n) (List.nodup_finRange n)).sublist List.filter_sublist

private theorem total_pairs {V W : Type} (xs : List V) (ys : List W) (f : V × W → Nat) :
    total (pairs xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (ys.map (fun y => (x,y)) ++ pairs xs ys) f =
      total ys (fun y => f (x,y)) + total xs (fun z => total ys (fun y => f (z,y)))
    rw [total_append,ih]
    simp [total,List.map_map,Function.comp_def]

private theorem select_weight {V : Type} (xs : List V) (P : V → Prop) (f : V → Nat) :
    total (select xs P) f = total xs (fun x => @ite Nat (P x) (Classical.propDecidable _) (f x) 0) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [select,hx] at * <;> omega

private def pairSum (f : Fin n → Fin n → Nat) := total (List.finRange n) fun a => total (List.finRange n) (f a)
private def tripleSum (f : Fin n → Fin n → Fin n → Nat) := total (List.finRange n) fun a => pairSum (f a)

private theorem pair_symm (f : Fin n → Fin n → Nat) : pairSum (fun a b => f b a) = pairSum f := total_swap ..
private theorem triple_12 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f b a c) = tripleSum f :=
  total_swap _ _ (fun a b => total (List.finRange n) (f b a))
private theorem triple_23 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f a c b) = tripleSum f :=
  total_eq (fun a _ => pair_symm (f a))
private theorem pair_add (f g : Fin n → Fin n → Nat) :
    pairSum (fun a b => f a b + g a b) = pairSum f + pairSum g := by
  unfold pairSum; simp only [total_add]
private theorem triple_add (f g : Fin n → Fin n → Fin n → Nat) :
    tripleSum (fun a b c => f a b c + g a b c) = tripleSum f + tripleSum g := by
  unfold tripleSum; simp only [pair_add,total_add]

private theorem count_degrees (C : Graph (Fin n)) :
    total C.activeVertices (fun v => (C.neighbors v).length) = 2 * C.edgeKeys.length := by
  let vs := List.finRange n
  let f := fun (a b : Fin n) => flag (a < b ∧ C.adj a b)
  have count : C.edgeKeys.length = pairSum f := (total_flag ..).symm.trans (total_pairs vs vs _)
  have h (a b : Fin n) : flag (C.adj a b) = f a b + f b a := by
    by_cases ab : C.adj a b
    · have ne : a ≠ b := fun e => C.irr b (e ▸ ab)
      by_cases lt : a < b <;> simp [f,flag,ab,C.symm ab,lt,show (b < a) = (¬ a < b) by apply propext; omega]
    · have ba : ¬ C.adj b a := fun e => ab (C.symm e)
      simp [f,flag,ab,ba]
  have active := total_select vs (fun a => ∃ w, C.adj a w) (fun a => (C.neighbors a).length)
    (fun a _ no => List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)))
  change total vs _ = total C.activeVertices _ at active
  rw [←active,count,Nat.two_mul]
  calc
    _ = pairSum (fun a b => f a b + f b a) := total_eq (fun a _ =>
      (total_flag vs (C.adj a)).symm.trans (total_eq (fun b _ => h a b)))
    _ = _ := by rw [pair_add,pair_symm]

private theorem count_links (C : Graph (Fin n)) :
    total C.activeVertices C.linkEdges = 3 * C.triKeys.length := by
  classical
  let vs := List.finRange n
  let f := fun (a b c : Fin n) => flag (a < b ∧ b < c ∧ C.Triangle a b c)
  have cnt : C.triKeys.length = tripleSum f := by
    rw [triKeys,←total_flag,total_pairs]
    exact total_eq (fun a _ => total_pairs vs vs _)
  have row (v : Fin n) : C.linkEdges v = pairSum (fun a b => flag (a < b ∧ C.Triangle v a b)) := by
    unfold linkEdges neighbors nbrs pairSum
    rw [select_weight]
    apply total_eq
    intro a _
    rw [←total_flag,select_weight]
    by_cases va : C.adj v a
    · simp only [va,ite_true]
      apply total_eq; intro b _
      by_cases vb : C.adj v b <;> simp [flag,Triangle,va,vb,and_comm]
    · simp [va,flag,Triangle,total_const]
  have split (v a b : Fin n) : flag (a < b ∧ C.Triangle v a b) = f v a b + f a v b + f a b v := by
    by_cases tri : C.Triangle v a b
    · obtain ⟨va,vb,ab⟩ := tri
      have ne₁ : v ≠ a := fun e => C.irr a (e ▸ va)
      have ne₂ : v ≠ b := fun e => C.irr b (e ▸ vb)
      simp only [f,Triangle,va,vb,ab,C.symm va,C.symm vb,and_true,flag]
      split <;> split <;> split <;> split <;> omega
    · have t₁ : ¬ C.Triangle a v b := fun t => tri ⟨C.symm t.1,t.2.2,t.2.1⟩
      have t₂ : ¬ C.Triangle a b v := fun t => tri ⟨C.symm t.2.1,C.symm t.2.2,t.1⟩
      simp [f,flag,tri,t₁,t₂]
  have active := total_select vs (fun a => ∃ w, C.adj a w) C.linkEdges (fun a _ no => by
    have empty : C.neighbors a = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)
    simp [linkEdges,empty])
  change total vs _ = total C.activeVertices _ at active
  rw [←active,cnt]
  calc
    _ = tripleSum (fun v a b => f v a b + f a v b + f a b v) :=
      total_eq (fun v _ => (row v).trans (total_eq (fun a _ => total_eq (fun b _ => split v a b))))
    _ = _ := by
      rw [triple_add,triple_add,triple_12 f,
        triple_12 (fun a b c => f a c b),triple_23 f]
      omega

/-- A symmetric Boolean color on edges gives a Ramsey coloring if every triangle is mixed. -/
private theorem coloring_of_bits {V : Type} (G : Graph V) (color : V → V → Bool)
    (flip : ∀ a b, color a b = color b a)
    (mixed : ∀ {a b c}, G.Triangle a b c → color a b = color a c → color a b ≠ color b c) :
    Nonempty G.Coloring := by
  let part (q : Bool) : Graph V := {
    adj := fun a b => G.adj a b ∧ color a b = q
    symm := fun {a b} h => ⟨G.symm h.1,(flip b a).trans h.2⟩
    irr := fun a h => G.irr a h.1 }
  have tf (q : Bool) : (part q).TriangleFree := fun ⦃_ _ _⦄ ⟨h,k,l⟩ =>
    mixed ⟨h.1,k.1,l.1⟩ (h.2.trans k.2.symm) (h.2.trans l.2.symm)
  refine ⟨part true,part false,?_,fun r b => Bool.noConfusion (r.2.symm.trans b.2),tf _,tf _⟩
  intro x y
  exact ⟨fun e => by cases h : color x y <;> simp [part,e,h],fun h => h.elim And.left And.left⟩

private theorem EdgeMinimal.zero_weights (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ {a b c}, C.Triangle a b c → w (key a b) + w (key a c) + w (key b c) = 0)
    {a b : Fin n} (ab : C.adj a b) : w (key a b) = 0 := by
  classical
  apply Classical.byContradiction
  intro nonzero
  let val := fun a b => w (key a b)
  have flip (x y : Fin n) : val x y = val y x := congrArg w (key_comm x y)
  let F : Graph (Fin n) := {
    adj := fun x y => C.adj x y ∧ val x y = 0
    symm := fun {x y} h => ⟨C.symm h.1,(flip y x).trans h.2⟩
    irr := fun x h => C.irr x h.1 }
  obtain ⟨col⟩ := minimal.2 F (fun ⦃_ _⦄ h => h.1) ⟨a,b,ab,fun h => nonzero h.2⟩
  let color := fun x y => decide (0 < val x y ∨ (val x y = 0 ∧ col.red.adj x y))
  apply minimal.1 (coloring_of_bits C color ?_ ?_)
  · intro x y
    simp only [color,flip x y,show col.red.adj x y = col.red.adj y x from propext ⟨col.red.symm,col.red.symm⟩]
  · intro x y z tri eq₁ eq₂
    have sum := zero tri
    change val x y + val x z + val y z = 0 at sum
    by_cases red : color x y = true
    · have get {i j} (h : color i j = true) : 0 < val i j ∨ (val i j = 0 ∧ col.red.adj i j) := of_decide_eq_true h
      have p := get red
      have q := get (eq₁ ▸ red)
      have r := get (eq₂ ▸ red)
      exact col.redFree ⟨(p.resolve_left (by omega)).2,(q.resolve_left (by omega)).2,(r.resolve_left (by omega)).2⟩
    · have get {i j} (h : color i j ≠ true) : val i j ≤ 0 ∧ (val i j = 0 → ¬ col.red.adj i j) := by
        have no : ¬ (0 < val i j ∨ (val i j = 0 ∧ col.red.adj i j)) := fun yes => h (decide_eq_true yes)
        exact ⟨by omega,fun eq e => no (.inr ⟨eq,e⟩)⟩
      have p := get red
      have q := get (eq₁ ▸ red)
      have r := get (eq₂ ▸ red)
      have blue {i j} (e : C.adj i j) (eq : val i j = 0) (nr : val i j = 0 → ¬ col.red.adj i j) :=
        (col.edge.mp (show F.adj i j from ⟨e,eq⟩)).resolve_left (nr eq)
      exact col.blueFree ⟨blue tri.1 (by omega) p.2,blue tri.2.1 (by omega) q.2,blue tri.2.2 (by omega) r.2⟩

private def indicator {V : Type} [DecidableEq V] (x y : V) : Int := if y = x then 1 else 0

private theorem dot_unit {V : Type} [DecidableEq V] (xs : List V) (nd : xs.Nodup) (x : V) (w : V → Int) :
    dot xs (indicator x) w = if x ∈ xs then w x else 0 := by
  induction xs with
  | nil => simp [dot]
  | cons y ys ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    change indicator x y * w y + dot ys (indicator x) w = _
    rw [ih tail]
    by_cases eq : y = x
    · subst y; simp [indicator,outside]
    · by_cases mem : x ∈ ys <;> simp [indicator,eq,Ne.symm eq,mem]

private def incidence (t : TriKey n) (e : EdgeKey n) : Int :=
  indicator (t.1,t.2.1) e + indicator (t.1,t.2.2) e + indicator (t.2.1,t.2.2) e

private theorem dot_add {V : Type} (xs : List V) (a b w : V → Int) :
    dot xs (fun x => a x + b x) w = dot xs a w + dot xs b w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (a x + b x) * w x + dot xs (fun y => a y + b y) w =
      (a x * w x + dot xs a w) + (b x * w x + dot xs b w)
    rw [ih]; grind only

private theorem triangle_row {a b c : Fin n} (h : (a,b,c) ∈ C.triKeys) (w : EdgeKey n → Int) :
    dot C.edgeKeys (incidence (a,b,c)) w = w (key a b) + w (key a c) + w (key b c) := by
  obtain ⟨lt,gt,ab,ac,bc⟩ := triKeys_mem.mp h
  have outer : a < c := by omega
  change dot C.edgeKeys (fun e => indicator (a,b) e + indicator (a,c) e + indicator (b,c) e) w = _
  rw [dot_add,dot_add]
  simp [dot_unit _ (edgeKeys_nodup C),lt,gt,outer,ab,ac,bc,key_lt]

/-- Full column rank, expressed without a choice of coefficient field. -/
private theorem EdgeMinimal.trivial_kernel (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ t ∈ C.triKeys, dot C.edgeKeys (incidence t) w = 0) :
    ∀ e ∈ C.edgeKeys, w e = 0 := by
  have inc (a b c : Fin n) (ab : a < b) (bc : b < c) (t : C.Triangle a b c) :=
    (triangle_row (triKeys_mem.mpr ⟨ab,bc,t⟩) w).symm.trans (zero _ (triKeys_mem.mpr ⟨ab,bc,t⟩))
  have full {a b c : Fin n} (t : C.Triangle a b c) : w (key a b) + w (key a c) + w (key b c) = 0 := by
    obtain ⟨ab,ac,bc⟩ := t
    have ne {i j} (h : C.adj i j) : i ≠ j := fun e => C.irr j (e ▸ h)
    have := ne ab; have := ne ac; have := ne bc
    have perm : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨ (b < c ∧ c < a)
        ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
    have kab := key_comm a b; have kac := key_comm a c; have kbc := key_comm b c
    rcases perm with h|h|h|h|h|h
    · exact inc _ _ _ h.1 h.2 ⟨ab,ac,bc⟩
    · have := inc _ _ _ h.1 h.2 ⟨ac,ab,C.symm bc⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ab,bc,ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨bc,C.symm ab,C.symm ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ac,C.symm bc,ab⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm bc,C.symm ac,C.symm ab⟩; grind only
  rintro ⟨a,b⟩ mem
  obtain ⟨lt,ab⟩ := edgeKeys_mem.mp mem
  simpa [key_lt lt] using minimal.zero_weights w full ab

private theorem EdgeMinimal.edges_le_triangles (minimal : C.EdgeMinimal) : C.edgeKeys.length ≤ C.triKeys.length := by
  apply Nat.le_of_not_gt
  intro fewer
  obtain ⟨w,⟨e,mem,ne⟩,zero⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (C.triKeys.map incidence) (by simpa using fewer)
  exact ne (minimal.trivial_kernel w (fun t ht => zero _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) e mem)

private theorem EdgeMinimal.incidence_inequality (minimal : C.EdgeMinimal) :
    total C.activeVertices (fun v => 3 * (C.neighbors v).length) ≤ total C.activeVertices (fun v => 2 * C.linkEdges v) := by
  rw [total_scale,total_scale,count_degrees,count_links]
  have := minimal.edges_le_triangles
  omega


end
end Erdos151Global.Graph
end

section
/- A finite certificate for the saturated links. Its leaves use triangle-freeness,
the edge count, the cut obstruction or a relabeling that increases the adjacency
word. Surviving graphs are identified by an explicit permutation. -/
namespace Erdos151LinkForms
open Erdos151PivotLoss Erdos151MarkerExchange
private abbrev I := Fin 8
private abbrev K := Fin 28
private abbrev Word := K → Bool
private def slots : List (I × I) := [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(4,5),(3,5),(2,5),(1,5),(0,5),(3,4),(2,4),(1,4),(0,4),(2,3),(1,3),(0,3),(1,2),(0,2),(0,1)]
private def ends (k : K) : I × I := slots[k.val]'(by exact k.isLt)
private def index (i j : I) : K :=
  ⟨27 - (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val), by omega⟩
private def read (w : Word) (i j : I) : Bool := (i != j) && w (index i j)
private def bits (n : Nat) : Word := fun k => n.testBit k.val
private def card (w : Word) := ((List.finRange 28).filter w).length
private def inside (w : Word) (s : Nat) : Word := fun k =>
  w k && (s.testBit (ends k).1.val == s.testBit (ends k).2.val)
private def score (w : Word) := total (List.finRange 28) fun k => if w k then 2^k.val else 0

private def permWord (w : Word) (p : I → I) : Word := fun k => read w (p (ends k).1) (p (ends k).2)
private def swap (a b x : I) : I := if x = a then b else if x = b then a else x

private def ladder (i j : I) : Bool := decide ((i.val + 1) % 8 = j.val ∨
  (j.val + 1) % 8 = i.val ∨ (i.val + 4) % 8 = j.val)
private def other (i j : I) : Bool :=
  [(0,1),(0,2),(0,3),(0,4),(5,6),(5,7),(5,1),(5,2),(3,6),(3,7),(4,6),(4,7)].any
    (fun (e : I × I) => (i,j) == e || (j,i) == e)

private structure Perm8 where
  f : I → I
  inv : I → I
  leftInv : ∀ i, inv (f i) = i
  rightInv : ∀ i, f (inv i) = i

private def Perm8.transpose (a b : I) : Perm8 :=
  ⟨swap a b,swap a b,by intro x; unfold swap; split <;> split <;> grind,by intro x; unfold swap; split <;> split <;> grind⟩

private structure Admissible (w : Word) : Prop where
  twelve : card w = 12
  triangle : ∀ i j k, read w i j = true → read w i k = true → read w j k ≠ true
  cut : ∀ s, 2 ≤ card (inside w s)
  lex : ∀ a b, score (permWord w (swap a b)) ≤ score w

private def Fits (w : Word) (shape : I → I → Bool) := ∃ p : Perm8, ∀ i j, read w (p.f i) (p.f j) = shape i j

private def Below (a b : Word) := ∀ i, a i = true → b i = true
private theorem card_mono {a b : Word} (h : Below a b) : card a ≤ card b :=
  ((List.nodup_finRange 28).sublist List.filter_sublist).length_le_of_subset
    (fun i hi => List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,h i (List.mem_filter.mp hi).2⟩)
private theorem read_mono {a b : Word} (h : Below a b) {i j : I} (e : read a i j = true) :
    read b i j = true := by
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp e).1,h _ (Bool.and_eq_true_iff.mp e).2⟩
private theorem score_mono {a b : Word} (h : Below a b) : score a ≤ score b :=
  total_le (fun i _ => by
    by_cases v : a i = true
    · simp [v,h i v]
    · simp [v])

private inductive Trace where
  | count
  | triangle (i j k : I)
  | cut (mask : Nat)
  | order (a b : I)
  | form (second : Bool) (perm : Nat)
  | branch (bit : K) (yes no : Trace)

private def target (b : Bool) := if b then other else ladder
private def accept (perms : Nat → Perm8) (lo hi : Nat) : Trace → Bool
  | .count => decide (12 < card (bits lo) ∨ card (bits hi) < 12)
  | .triangle i j k => read (bits lo) i j && read (bits lo) i k && read (bits lo) j k
  | .cut s => decide (card (inside (bits hi) s) < 2)
  | .order a b => decide (score (bits hi) < score (permWord (bits lo) (swap a b)))
  | .form q p => decide (∀ i j, read (bits lo) ((perms p).f i) ((perms p).f j) = target q i j ∧
      read (bits hi) ((perms p).f i) ((perms p).f j) = target q i j)
  | .branch k y n => accept perms (lo ||| 2^k.val) hi y && accept perms lo (hi &&& (2^28-1-2^k.val)) n

private theorem clear_mask : ∀ i j : K, (2^28-1-2^i.val : Nat).testBit j.val = decide (i ≠ j) := by decide
private theorem sound (perms : Nat → Perm8) (w : Word) (ok : Admissible w) (t : Trace) (lo hi : Nat)
    (low : Below (bits lo) w) (high : Below w (bits hi)) (valid : accept perms lo hi t = true) :
    Fits w ladder ∨ Fits w other := by
  induction t generalizing lo hi with
  | count =>
    have h : 12 < card (bits lo) ∨ card (bits hi) < 12 := of_decide_eq_true valid
    have := card_mono low; have := card_mono high; have := ok.twelve; omega
  | triangle i j k =>
    obtain ⟨both,c⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    exact False.elim (ok.triangle i j k (read_mono low a) (read_mono low b) (read_mono low c))
  | cut s =>
    have h : card (inside (bits hi) s) < 2 := of_decide_eq_true valid
    have le := card_mono (a := inside w s) (b := inside (bits hi) s) (fun i e =>
      Bool.and_eq_true_iff.mpr ⟨high i (Bool.and_eq_true_iff.mp e).1,(Bool.and_eq_true_iff.mp e).2⟩)
    have := ok.cut s; omega
  | order a b =>
    have h : score (bits hi) < score (permWord (bits lo) (swap a b)) := of_decide_eq_true valid
    have le := score_mono (a := permWord (bits lo) (swap a b)) (b := permWord w (swap a b)) (fun _ e => read_mono low e)
    have := score_mono high; have := ok.lex a b; omega
  | form q p =>
    have h : ∀ i j, read (bits lo) ((perms p).f i) ((perms p).f j) = target q i j ∧
        read (bits hi) ((perms p).f i) ((perms p).f j) = target q i j := of_decide_eq_true valid
    have fit : Fits w (target q) := by
      refine ⟨perms p,fun i j => ?_⟩
      have ⟨l,r⟩ := h i j
      cases c : target q i j with
      | true => exact read_mono low (l.trans c)
      | false => exact Bool.eq_false_iff.mpr (fun yes => by rw [read_mono high yes,c] at r; contradiction)
    cases q <;> simp [target] at fit <;> grind only
  | branch k y n iy iN =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp valid
    by_cases h : w k = true
    · apply iy _ _ ?_ high p
      intro i ei
      simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ei
      rcases ei with old | same
      · exact low i old
      · exact (Fin.ext same) ▸ h
    · apply iN _ _ low ?_ q
      intro i ei
      have ne : k ≠ i := fun eq => h (eq ▸ ei)
      simp only [bits,Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨high i ei,(clear_mask k i).trans (decide_eq_true ne)⟩

end Erdos151LinkForms
end

section
/- Certificate for the eight-vertex equality cases. Indices in a branch
refer to the unordered pairs in slots. Each leaf names its checked reason. -/
namespace Erdos151LinkForms

private def p0 : Perm8 := ⟨fun i => #[0,3,4,1,2,7,5,6][i.val], fun i => #[0,3,4,1,2,6,7,5][i.val], by decide, by decide⟩
private def p1 : Perm8 := ⟨fun i => #[0,1,2,3,4,5,6,7][i.val], fun i => #[0,1,2,3,4,5,6,7][i.val], by decide, by decide⟩
private def p2 : Perm8 := ⟨fun i => #[3,6,7,0,4,5,1,2][i.val], fun i => #[3,6,7,0,4,5,1,2][i.val], by decide, by decide⟩
private def p3 : Perm8 := ⟨fun i => #[1,5,6,0,4,7,2,3][i.val], fun i => #[3,0,6,7,4,1,2,5][i.val], by decide, by decide⟩
private def p4 : Perm8 := ⟨fun i => #[0,2,6,5,1,4,7,3][i.val], fun i => #[0,4,1,7,5,3,2,6][i.val], by decide, by decide⟩
private def p5 : Perm8 := ⟨fun i => #[0,1,5,6,2,4,7,3][i.val], fun i => #[0,1,4,7,5,2,3,6][i.val], by decide, by decide⟩
private def p6 : Perm8 := ⟨fun i => #[1,0,3,4,5,2,6,7][i.val], fun i => #[1,0,5,2,3,4,6,7][i.val], by decide, by decide⟩
private def witnesses (i : Nat) : Perm8 :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | _ => p0

set_option maxRecDepth 16000 in
private def node0 : Trace := (.branch 14 (.triangle 0 3 5) (.branch 13 (.triangle 0 4 5) (.branch 12 (.branch 11 (.triangle 0 1 6) (.branch 10 (.triangle 0 2 6) (.branch 9 (.triangle 0 3 6) (.branch 8 (.triangle 0 4 6) (.branch 7 (.triangle 0 5 6) (.cut 126)))))) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 6 7) (.cut 62)) (.branch 6 (.order 6 7) (.cut 62))) (.branch 7 (.order 4 5) (.branch 6 (.order 6 7) (.cut 62)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 6 7) (.cut 62))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.order 2 5) (.branch 6 (.order 6 7) (.cut 62)))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 1 5) (.cut 126)))))))))
set_option maxRecDepth 16000 in
private def node1 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.branch 3 .count (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.branch 2 .count (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97))))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 0 5) (.branch 6 (.order 5 7) (.cut 94)))))))) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) (.cut 30)))) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 6 7) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.order 2 3) .count)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.order 3 4) (.branch 1 (.triangle 1 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.order 3 4) .count))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.form true 0) .count) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 30)) (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.branch 1 (.triangle 1 5 7) .count) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count) .count) .count))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form true 1)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))))
set_option maxRecDepth 16000 in
private def node2 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 5 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 30))) (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.cut 30)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node3 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 1 4) (.branch 12 (.order 5 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.branch 6 (.order 5 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node4 : Trace := (.branch 19 (.triangle 0 2 4) (.branch 18 (.triangle 0 3 4) (.branch 17 (.branch 16 (.triangle 0 1 5) (.branch 15 (.triangle 0 2 5) node0)) (.branch 16 (.branch 15 node1 node2) (.branch 15 (.order 1 2) node3)))))
set_option maxRecDepth 16000 in
private def node5 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 .count (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 14)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 .count (.form true 2)) (.cut 78))) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))))
set_option maxRecDepth 16000 in
private def node6 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.form true 3) .count) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 14)))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))))
set_option maxRecDepth 16000 in
private def node7 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 0 4) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110))))))))))
set_option maxRecDepth 16000 in
private def node8 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 (.order 4 7) (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14)))) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 57))) (.branch 1 (.order 4 5) (.cut 78))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 49)) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.order 4 5) .count)))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113)))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count)))))))))))
set_option maxRecDepth 16000 in
private def node9 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.form false 4) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 5 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) .count) .count) .count))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form false 5)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node10 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node11 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 4 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node12 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 4 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.cut 97))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 2 3) (.cut 113))))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node13 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node14 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node5 node6) (.branch 15 (.order 1 2) node7))) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node8 node9) (.branch 15 (.order 1 2) node10)))) (.branch 18 (.order 2 3) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 (.order 4 5) node11) (.branch 15 node12 node13)))))
set_option maxRecDepth 16000 in
private def node15 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node16 : Trace := (.branch 23 (.triangle 0 1 3) (.branch 22 (.triangle 0 2 3) (.branch 21 (.branch 20 (.triangle 0 1 4) node4) (.branch 20 node14 (.branch 19 (.order 1 2) (.branch 18 (.order 1 3) (.branch 17 (.order 4 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node15)))))))))
set_option maxRecDepth 16000 in
private def node17 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 6)))) (.cut 121)) (.cut 121)))))) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 6 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node18 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 5 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.cut 121)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node19 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node20 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 4 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.branch 0 .count (.form true 6)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.order 6 7) .count) .count)) (.cut 121))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node21 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.order 6 7) .count)) (.cut 121))))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count))))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node22 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node23 : Trace := (.branch 19 (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 node17 node18) (.branch 15 (.order 1 2) node19)))) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 4 5) node20) (.branch 15 node21 node22)))))
set_option maxRecDepth 16000 in
private def node24 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.order 4 5) .count))))))))
set_option maxRecDepth 16000 in
private def node25 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 3 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 3 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.order 3 5) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.order 4 5) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node26 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.order 3 4) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count))) (.branch 2 (.order 3 4) (.cut 98))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.order 3 4) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node27 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node28 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 3 5) node25) (.branch 15 node26 node27)))))
set_option maxRecDepth 16000 in
private def node29 : Trace := (.branch 14 (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count))))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node30 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node31 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node32 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node33 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.cut 118)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 4 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node34 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node35 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node29 node30))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node31 node32)))) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node33))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node34)))))
set_option maxRecDepth 16000 in
private def node36 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 3 7) .count)) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node37 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 4 6) .count))))))
set_option maxRecDepth 16000 in
private def node38 : Trace := (.branch 19 (.order 1 2) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node36))) (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node37)))))
set_option maxRecDepth 16000 in
private def node39 : Trace := (.branch 23 (.branch 22 (.branch 21 (.order 3 4) (.branch 20 node23 (.branch 19 (.order 1 2) (.branch 18 (.order 0 3) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node24))))))) (.branch 21 (.order 3 4) (.branch 20 node28 node35))) (.branch 22 (.order 1 2) (.branch 21 (.order 3 4) (.branch 20 (.order 3 4) node38))))
set_option maxRecDepth 16000 in
private def node40 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 2 7) .count)))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 2 7) .count))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) .count))))))))
set_option maxRecDepth 16000 in
private def node41 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 2 5) (.branch 6 (.order 2 7) .count))))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)) (.branch 6 (.order 2 7) .count)) (.branch 7 (.branch 6 (.order 2 7) .count) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node42 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) .count) .count))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) .count))))))
set_option maxRecDepth 16000 in
private def node43 : Trace := (.branch 19 (.branch 18 (.triangle 2 3 4) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 node40 node41)))) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 4 5) node42)))))
set_option maxRecDepth 16000 in
private def node44 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 3 5) (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 3 6) .count))))))))))
set_option maxRecDepth 16000 in
private def node45 : Trace := (.branch 23 (.order 0 1) (.branch 22 (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node43)) (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node44))))
set_option maxRecDepth 16000 in
private def node46 : Trace := (.branch 19 (.order 0 2) (.branch 18 (.order 0 3) (.branch 17 (.order 1 5) (.branch 16 (.order 0 1) (.branch 15 (.order 0 2) (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.cut 63))))))))
set_option maxRecDepth 16000 in
private def tree : Trace := (.branch 27 (.branch 26 (.branch 25 (.triangle 0 1 2) (.branch 24 node16 node39)) (.branch 25 (.order 0 1) (.branch 24 (.order 2 3) node45))) (.branch 26 (.order 1 2) (.branch 25 (.order 0 1) (.branch 24 (.order 1 3) (.branch 23 (.order 0 1) (.branch 22 (.order 0 2) (.branch 21 (.order 1 4) (.branch 20 (.order 0 1) node46))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem checked : accept witnesses 0 (2^28-1) tree = true := by decide

private theorem classify (w : Word) (a : Admissible w) : Fits w ladder ∨ Fits w other :=
  sound witnesses w a tree _ _ (fun i h => by simp [bits] at h)
    (fun i _ => (Nat.testBit_two_pow_sub_one 28 i.val).trans (decide_eq_true i.isLt)) checked

end Erdos151LinkForms
end

section
/- Transport the finite equality classification to actual core neighborhoods. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}

private structure Frame (C : Graph (Fin n)) (v : Fin n) where
  pt : I → Fin n
  inj : ∀ {i j}, pt i = pt j → i = j
  covers : ∀ x, C.adj v x ↔ ∃ i, pt i = x

private structure LinkModel (C : Graph (Fin n)) (v : Fin n) (shape : I → I → Bool) extends Frame C v where
  adj : ∀ i j, C.adj (pt i) (pt j) ↔ shape i j = true

private theorem Frame.near (f : Frame C v) (i : I) : C.adj v (f.pt i) := (f.covers _).mpr ⟨i,rfl⟩

private theorem exists_frame (h : (C.neighbors v).length = 8) : Nonempty (Frame C v) := by
  let L := C.neighbors v
  have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  let pt := fun (i : I) => L[i.val]'(by have := i.isLt; change L.length = 8 at h; omega)
  refine ⟨pt,fun {i j} eq => Fin.ext ((List.getElem_inj nd).mp eq),?_⟩
  intro x
  rw [←mem_neighbors,List.mem_iff_getElem]
  exact ⟨fun ⟨i,lt,eq⟩ => ⟨⟨i,by omega⟩,eq⟩,fun ⟨i,eq⟩ => ⟨i.val,by have := i.isLt; omega,eq⟩⟩

private def Frame.word (f : Frame C v) : Word := fun k => @decide (C.adj (f.pt (ends k).1) (f.pt (ends k).2)) (Classical.propDecidable _)

private theorem ends_index : ∀ i j : I, i ≠ j → ends (index i j) = (i,j) ∨ ends (index i j) = (j,i) := by decide
private theorem index_ends : ∀ k : K, index (ends k).1 (ends k).2 = k := by decide
private theorem index_flip : ∀ i j : I, index i j = index j i := by decide

private theorem Frame.read_word (f : Frame C v) (i j : I) : read f.word i j = true ↔ C.adj (f.pt i) (f.pt j) := by
  by_cases eq : i = j
  · subst j; simp [Erdos151LinkForms.read,C.irr]
  · rcases ends_index i j eq with h|h
    · simp [Erdos151LinkForms.read,eq,Frame.word,h]
    · simp [Erdos151LinkForms.read,eq,Frame.word,h,show C.adj (f.pt j) (f.pt i) ↔ C.adj (f.pt i) (f.pt j) from ⟨C.symm,C.symm⟩]

private def Frame.relabel (f : Frame C v) (p : Perm8) : Frame C v where
  pt := fun i => f.pt (p.f i)
  inj := fun {i j} h => (p.leftInv i).symm.trans ((congrArg p.inv (f.inj h)).trans (p.leftInv j))
  covers x := (f.covers x).trans ⟨fun ⟨j,e⟩ => ⟨p.inv j,by simpa [p.rightInv] using e⟩,fun ⟨i,e⟩ => ⟨_,e⟩⟩

private theorem Frame.permuted (f : Frame C v) (p : Perm8) : (f.relabel p).word = permWord f.word p.f := by
  classical
  funext k
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (f.read_word _ _).symm

private theorem Frame.card_word (f : Frame C v) : card f.word = C.linkEdges v := by
  classical
  let L := C.neighbors v
  let S := select (pairs L L) (fun e => e.1 < e.2 ∧ C.adj e.1 e.2)
  let T := (List.finRange 28).filter f.word
  let edge := fun k : K => key (f.pt (ends k).1) (f.pt (ends k).2)
  have count : S.length = C.linkEdges v := by
    rw [show S.length = total (pairs L L) (fun e => flag (e.1 < e.2 ∧ C.adj e.1 e.2)) from (total_flag ..).symm,total_pairs]
    exact total_eq (fun a _ => total_flag L _)
  have matchKey {a b d e : Fin n} (h : key a b = key d e) : (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
    simp only [key] at h
    split at h <;> split at h <;> grind only [Prod.mk.inj]
  have inj {k l : K} (eq : edge k = edge l) : k = l := by
    rcases matchKey eq with h|h
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2]
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2,index_flip]
  have ndT : T.Nodup := (List.nodup_finRange 28).sublist List.filter_sublist
  have ndE : (T.map edge).Nodup := List.Nodup.map (f := edge) (fun {_ _} h => inj h) ndT
  have ndL : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ndS : S.Nodup := (pairs_nodup ndL ndL).sublist List.filter_sublist
  have eq : (T.map edge).Perm S := by
    apply (List.perm_ext_iff_of_nodup ndE ndS).mpr
    rintro ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨k,mem,eq⟩ := List.mem_map.mp h
      let x := f.pt (ends k).1
      let y := f.pt (ends k).2
      have xy : C.adj x y := of_decide_eq_true (List.mem_filter.mp mem).2
      have hx : x ∈ L := mem_neighbors.mpr (f.near _)
      have hy : y ∈ L := mem_neighbors.mpr (f.near _)
      have ne : x ≠ y := fun e => C.irr y (e ▸ xy)
      change (if x < y then (x,y) else (y,x)) = (a,b) at eq
      split at eq
      · rw [←eq]; exact mem_select.mpr ⟨mem_pairs hx hy,by assumption,xy⟩
      · have yx : y < x := by omega
        rw [←eq]; exact mem_select.mpr ⟨mem_pairs hy hx,yx,C.symm xy⟩
    · intro mem
      obtain ⟨m,lt,ab⟩ := mem_select.mp mem
      obtain ⟨x,hx,bs⟩ := List.mem_flatMap.mp m
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp bs
      cases eq
      obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx)
      obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy)
      have ne : i ≠ j := fun h => C.irr _ (h ▸ ab)
      refine List.mem_map.mpr ⟨index i j,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,?_⟩
      · exact (Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2
      · rcases ends_index i j ne with h|h
        · simp [edge,h,key_lt lt]
        · simp [edge,h,key_comm (f.pt j) (f.pt i),key_lt lt]
  simpa [card,T] using eq.length_eq.trans count

private theorem Frame.cut_bound (f : Frame C v) (minimal : C.EdgeMinimal) (s : Nat) :
    2 ≤ card (inside f.word s) := by
  classical
  apply Nat.le_of_not_gt
  intro few
  let cutEdges := (List.finRange 28).filter (inside f.word s)
  have short : cutEdges.length ≤ 1 := by change cutEdges.length < 2 at few; omega
  obtain ⟨k,hk⟩ : ∃ k : K, ∀ l ∈ cutEdges, l = k := by
    cases e : cutEdges with
    | nil => exact ⟨0,by simp⟩
    | cons k rest =>
      have : rest = [] := List.length_eq_zero_iff.mp (by rw [e] at short; simp only [List.length_cons] at short; omega)
      subst rest; exact ⟨k,by simp⟩
  let side := fun x => ∃ i : I, f.pt i = x ∧ s.testBit i.val = true
  have idxSide (i : I) : side (f.pt i) ↔ s.testBit i.val = true :=
    ⟨fun ⟨j,eq,yes⟩ => f.inj eq ▸ yes,fun yes => ⟨i,rfl,yes⟩⟩
  apply minimal.no_almost_cut_link ⟨f.pt 0,f.near 0⟩ (fun e => mem_neighbors.mpr e)
  refine ⟨side,f.pt (ends k).1,f.pt (ends k).2,?_⟩
  intro x hx y hy e same
  obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx)
  obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy)
  have ab := e.2.2
  have ne : i ≠ j := fun eq => C.irr _ (eq ▸ ab)
  have sides : s.testBit i.val = s.testBit j.val :=
    Bool.eq_iff_iff.mpr ((idxSide i).symm.trans (same.trans (idxSide j)))
  have mem : index i j ∈ cutEdges := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2,?_⟩⟩
    rcases ends_index i j ne with h|h <;> simp [h,sides]
  rw [←hk _ mem]
  rcases ends_index i j ne with h|h <;> simp [h,SameEdge]

private theorem saturated_models (minimal : C.EdgeMinimal) (four : C.FourFree)
    (eight : (C.neighbors v).length = 8) (tight : C.linkEdges v = 12) :
    Nonempty (LinkModel C v ladder) ∨ Nonempty (LinkModel C v other) := by
  obtain ⟨initial⟩ := exists_frame eight
  obtain ⟨f,_,opt⟩ := minimize (fun _ : Frame C v => True) (fun f => 268435455 - score f.word) (seed := initial) trivial
  have cap (w : Word) : score w ≤ 268435455 := by
    have h : score w ≤ score (fun _ => true) := total_le (fun i _ => by cases w i <;> simp)
    exact Nat.le_trans h (by decide)
  have ok : Admissible f.word := {
    twelve := f.card_word.trans tight
    triangle := fun i j k a b c => four (f.near i) (f.near j) (f.near k) ((f.read_word _ _).mp a) ((f.read_word _ _).mp b) ((f.read_word _ _).mp c)
    cut := f.cut_bound minimal
    lex := fun a b => by
      have h := opt (f.relabel (.transpose a b)) trivial
      rw [f.permuted] at h
      change 268435455 - score f.word ≤ 268435455 - score (permWord f.word (swap a b)) at h
      have := cap f.word; have := cap (permWord f.word (swap a b)); omega }
  have convert {g} (h : Fits f.word g) : Nonempty (LinkModel C v g) := by
    obtain ⟨p,good⟩ := h
    exact ⟨f.relabel p,fun i j => (f.read_word _ _).symm.trans (by rw [good])⟩
  exact (classify f.word ok).elim (fun h => .inl (convert h)) (fun h => .inr (convert h))

end
end Erdos151Global.Graph
end

section
/- Equality of the global incidence counts leaves no redundant triangle equation.
The eight faces of an octahedron supply such a redundancy by alternating signs. -/
namespace Erdos151Global.Graph
open Erdos151Incidence Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}

private def RegularEight (C : Graph (Fin n)) := ∀ v ∈ C.activeVertices, (C.neighbors v).length = 8

private theorem tight_rows {V : Type} {xs : List V} {f g : V → Nat}
    (le : ∀ x ∈ xs, f x ≤ g x) (ge : total xs g ≤ total xs f) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := le x (by simp)
    have tail : ∀ y ∈ xs, f y ≤ g y := fun y hy => le y (by simp [hy])
    have ht := total_le tail
    simp only [total_cons] at ge
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · exact ih tail (by omega) y mem

private theorem EdgeMinimal.saturation (minimal : C.EdgeMinimal) (four : C.FourFree) (regular : C.RegularEight) :
    (∀ v ∈ C.activeVertices, C.linkEdges v = 12) ∧ C.triKeys.length = C.edgeKeys.length := by
  have localLe (v) (hv : v ∈ C.activeVertices) : 2 * C.linkEdges v ≤ 3 * (C.neighbors v).length := by
    have h := regular v hv
    have := minimal.link_edges_le_twelve four h
    omega
  have rank := minimal.incidence_inequality
  have point := tight_rows localLe rank
  refine ⟨fun v hv => by have := point v hv; have := regular v hv; omega,?_⟩
  have back := total_le localLe
  rw [total_scale,total_scale,count_degrees,count_links] at back
  have := minimal.edges_le_triangles
  omega

private def sorted (a b c : Fin n) : TriKey n :=
  if a < b then if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)

private theorem sorted_vertices (a b c x : Fin n) :
    x ∈ [(sorted a b c).1,(sorted a b c).2.1,(sorted a b c).2.2] ↔ x ∈ [a,b,c] := by
  unfold sorted
  split <;> split <;> (try split) <;> simp [or_left_comm,or_comm]

private theorem sorted_face {a b c : Fin n} (t : C.Triangle a b c) :
    sorted a b c ∈ C.triKeys ∧ ∀ w : EdgeKey n → Int,
    dot C.edgeKeys (incidence (sorted a b c)) w = w (key a b) + w (key a c) + w (key b c) := by
  obtain ⟨ab,ac,bc⟩ := t
  have ne {i j} (h : C.adj i j) : i ≠ j := fun e => C.irr j (e ▸ h)
  have := ne ab; have := ne ac; have := ne bc
  have ba := C.symm ab; have ca := C.symm ac; have cb := C.symm bc
  have e₁ := key_comm a b; have e₂ := key_comm a c; have e₃ := key_comm b c
  unfold sorted
  split <;> split <;> (try split) <;> constructor
  all_goals first
    | exact triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩
    | intro w
      rw [triangle_row (triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩)] <;> grind only

private structure Octahedron (C : Graph (Fin n)) where
  p : Bool → Fin n
  q : Bool → Fin n
  r : Bool → Fin n
  pNe : p false ≠ p true
  qNe : q false ≠ q true
  rNe : r false ≠ r true
  pq : ∀ i j, C.adj (p i) (q j)
  pr : ∀ i k, C.adj (p i) (r k)
  qr : ∀ j k, C.adj (q j) (r k)

private theorem EdgeMinimal.no_octahedron (minimal : C.EdgeMinimal) (square : C.triKeys.length ≤ C.edgeKeys.length)
    (o : Octahedron C) : False := by
  classical
  let face := fun i j k => sorted (o.p i) (o.q j) (o.r k)
  have tri (i j k : Bool) : C.Triangle (o.p i) (o.q j) (o.r k) := ⟨o.pq i j,o.pr i k,o.qr j k⟩
  have mem (i j k : Bool) := (sorted_face (tri i j k)).1
  let t := face false false false
  let rest := C.triKeys.erase t
  have shorter : (rest.map incidence).length < C.edgeKeys.length := by
    have len := (List.perm_cons_erase (mem false false false)).length_eq
    change C.triKeys.length = (t :: rest).length at len
    simp only [List.length_cons,List.length_map] at *
    omega
  obtain ⟨w,⟨e,he,nonzero⟩,ann⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (rest.map incidence) shorter
  have off (s : TriKey n) (hs : s ∈ C.triKeys) (ne : s ≠ t) : dot C.edgeKeys (incidence s) w = 0 :=
    ann _ (List.mem_map.mpr ⟨s,(List.mem_erase_of_ne ne).mpr hs,rfl⟩)
  have distinct {x y} (edge : C.adj x y) : x ≠ y := fun h => C.irr y (h ▸ edge)
  have missing (i j k : Bool) (different : i = true ∨ j = true ∨ k = true) : face i j k ≠ t := by
    intro same
    have inside (x : Fin n) (h : x ∈ [o.p i,o.q j,o.r k]) : x ∈ [o.p false,o.q false,o.r false] := by
      have prev := (sorted_vertices _ _ _ x).mpr h
      change x ∈ [(face i j k).1,(face i j k).2.1,(face i j k).2.2] at prev
      rw [same] at prev
      exact (sorted_vertices _ _ _ x).mp prev
    rcases different with rfl|rfl|rfl
    · have h := inside (o.p true) (by simp)
      simp [Ne.symm o.pNe,distinct (o.pq true false),distinct (o.pr true false)] at h
    · have h := inside (o.q true) (by simp)
      simp [Ne.symm o.qNe,Ne.symm (distinct (o.pq false true)),distinct (o.qr true false)] at h
    · have h := inside (o.r true) (by simp)
      simp [Ne.symm o.rNe,Ne.symm (distinct (o.pr false true)),Ne.symm (distinct (o.qr false true))] at h
  have known (i j k : Bool) (d : i = true ∨ j = true ∨ k = true) :
      w (key (o.p i) (o.q j)) + w (key (o.p i) (o.r k)) + w (key (o.q j) (o.r k)) = 0 :=
    ((sorted_face (tri i j k)).2 w).symm.trans (off _ (mem i j k) (missing i j k d))
  have last : dot C.edgeKeys (incidence t) w = 0 := by
    rw [(sorted_face (tri false false false)).2 w]
    have := known false false true (by simp)
    have := known false true false (by simp)
    have := known true false false (by simp)
    have := known false true true (by simp)
    have := known true false true (by simp)
    have := known true true false (by simp)
    have := known true true true (by simp)
    omega
  exact nonzero (minimal.trivial_kernel w (fun s hs => by
    by_cases eq : s = t
    · exact eq ▸ last
    · exact off s hs eq) e he)

end
end Erdos151Global.Graph
end

section
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}

private def codegree (C : Graph (Fin n)) (u v : Fin n) :=
  (select (List.finRange n) (fun z => C.adj u z ∧ C.adj v z)).length

private theorem codegree_symm (C : Graph (Fin n)) (u v : Fin n) : C.codegree u v = C.codegree v u := by
  have eq : (fun z => C.adj u z ∧ C.adj v z) = (fun z => C.adj v z ∧ C.adj u z) :=
    funext (fun _ => propext And.comm)
  simp only [codegree,eq]

private def formDegree (g : I → I → Bool) (i : I) := ((List.finRange 8).filter (g i)).length

private theorem LinkModel.codegree {g} (m : LinkModel C v g) (i : I) :
    C.codegree v (m.pt i) = formDegree g i := by
  let ix := (List.finRange 8).filter (g i)
  let ns := select (List.finRange n) (fun z => C.adj v z ∧ C.adj (m.pt i) z)
  have clean : ix.Nodup := (List.nodup_finRange 8).sublist List.filter_sublist
  have nd : (ix.map m.pt).Nodup :=
    List.Nodup.map (f := m.pt) (fun {_ _} h => m.inj h) clean
  have nds : ns.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have perm : ns.Perm (ix.map m.pt) := by
    apply (List.perm_ext_iff_of_nodup nds nd).mpr
    intro z
    constructor
    · intro hz
      obtain ⟨vz,iz⟩ := (mem_select.mp hz).2
      obtain ⟨j,rfl⟩ := (m.covers z).mp vz
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,(m.adj _ _).mp iz⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact mem_select.mpr ⟨List.mem_finRange _,m.near _,(m.adj _ _).mpr (List.mem_filter.mp hj).2⟩
  change ns.length = ix.length
  simpa only [List.length_map] using perm.length_eq

private def DegreeRules (g : I → I → Bool) := ∀ i j, g i j = true →
  (formDegree g i = 2 → formDegree g j = 4) ∧ (formDegree g i = 4 → formDegree g j ≠ 4)
private theorem rules_ladder : DegreeRules ladder := by unfold DegreeRules; decide
private theorem rules_other : DegreeRules other := by unfold DegreeRules; decide

private theorem EdgeMinimal.ladder_links (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight)
    {v : Fin n} (active : v ∈ C.activeVertices) : Nonempty (LinkModel C v ladder) := by
  let forms := fun (z : Fin n) (hz : z ∈ C.activeVertices) =>
    saturated_models minimal four (reg z hz) ((minimal.saturation four reg).1 z hz)
  have rules {z x y : Fin n} (zx : C.adj z x) (zy : C.adj z y) (xy : C.adj x y) :
      (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) := by
    have lift {g} (m : LinkModel C z g) (r : DegreeRules g) :
        (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) := by
      obtain ⟨i,hi⟩ := (m.covers _).mp zx
      obtain ⟨j,hj⟩ := (m.covers _).mp zy
      exact (show (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) by
        rw [←hi,←hj,m.codegree,m.codegree]
        exact r i j ((m.adj _ _).mp (hi.symm ▸ hj.symm ▸ xy)))
    rcases forms z (mem_select.mpr ⟨List.mem_finRange _,x,zx⟩) with hm | hm
    · exact hm.elim (fun m => lift m rules_ladder)
    · exact hm.elim (fun m => lift m rules_other)
  rcases forms v active with good | hm
  · exact good
  · obtain ⟨m⟩ := hm
    let x := m.pt 1
    let z := m.pt 0
    have vx : C.adj v x := m.near _
    have vz : C.adj v z := m.near _
    have xz : C.adj x z := (m.adj 1 0).mpr (by decide)
    have two : C.codegree v x = 2 := (m.codegree 1).trans (by decide)
    have a := (rules vx vz xz).1 two
    have b := (rules (C.symm vx) xz vz).1 ((codegree_symm C x v).trans two)
    exact False.elim ((rules (C.symm vz) (C.symm xz) vx).2 ((codegree_symm C z v).trans a) ((codegree_symm C z x).trans b))

end
end Erdos151Global.Graph
end

section
/- Boundary colorings for a Möbius ladder with vertex zero removed.
Each entry gives a family of two spoke assignments and their seven colors.
The kernel checks both assignments against all nine surviving edges. -/
namespace Erdos151LinkForms
private abbrev Port := Fin 3
private abbrev Family := Fin 4
private def port (i : Port) : I := #[1,4,7][i.val]
private def sideEdge (i : Fin 9) : I × I := #[(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,5),(2,6),(3,7)][i.val]
private def mixed (a b c : Bool) : Bool := !((a == b) && (a == c))
private def portColor (f : Family) (t : Bool) (i : Port) : Bool :=
  let first := if f.val < 2 then f.val == 1 else t
  if i.val == 0 then first else if i.val == 1 then (if f.val < 2 then t else f.val == 3) else !first

private def table : Array Nat := #[
  46424,46424,23253,46544,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23253,23253,46408,46408,46408,46408,23133,23189,23189,23189,12106,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,7709,23189,23189,23189,3914,19274,19274,19274,
  46424,46424,23403,46544,46408,46408,46408,46408,54616,54616,23189,53648,54600,54600,54600,53576,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,38288,38152,38152,38152,38152,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,23189,38152,38152,38152,38152,
  46424,46416,23253,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,14933,45392,46408,46408,46408,45376,23125,23125,23125,23125,11082,11082,11082,11074,
  46424,46416,6741,45392,46408,46408,46408,45376,6677,6677,6677,6677,2890,2890,2890,2882,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,55632,23189,53584,19274,19274,19274,53568,
  38232,38224,23339,37200,38216,38216,38216,37184,38168,38160,23189,37136,38152,38152,38152,37120,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  38232,38224,6955,37200,38216,38216,38216,37184,38168,38160,6677,37136,38152,38152,38152,37120,
  22229,23253,21205,21205,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  13917,23253,14037,21205,46408,46408,46408,46408,22109,23189,21141,21141,22093,19274,21069,21125,
  5725,23403,5995,21355,46408,46408,46408,46408,5661,23189,5781,21141,5645,19274,5645,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,54600,54600,54600,53576,
  22315,23339,21291,21291,38216,38216,38216,38216,22165,23189,21141,21141,38152,38152,38152,38152,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  5931,23339,5931,21291,38216,38216,38216,38216,5661,23189,5781,21141,38152,38152,38152,38152,
  23253,23253,21205,21205,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  13909,14933,12885,12885,46408,46408,46408,45376,23125,23125,21077,21077,10058,11082,21061,21061,
  5717,6741,4693,4693,46408,46408,46408,45376,5653,6677,4629,4629,5645,2890,4613,4613,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,53568,
  23339,23339,21291,21283,38216,38216,38216,37184,23189,23189,21141,21141,38152,38152,38152,37120,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  5931,6955,4907,4899,38216,38216,38216,37184,5653,6677,4629,4629,38152,38152,38152,37120]
set_option maxRecDepth 16000 in
private def entry (b : Fin 512) := table[b.val]'(by exact b.isLt)
private def family (b : Fin 512) : Family := ⟨entry b % 4,Nat.mod_lt _ (by decide)⟩
private def spoke (b : Fin 512) (t : Bool) (i : I) :=
  let w := if t then entry b / 512 else entry b / 4
  w.testBit (i.val-1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem valid_spokes : ∀ (b : Fin 512) (t : Bool),
    (∀ i : Fin 9, mixed (spoke b t (sideEdge i).1) (spoke b t (sideEdge i).2) (b.val.testBit i.val) = true) ∧
    (∀ i : Port, spoke b t (port i) = portColor (family b) t i) := by decide

private def permutationAt (a b c : Port) (i : Port) : Port := #[a,b,c][i.val]

/-- If the two middle ports differ, the two families can choose compatible
assignments and a color for the edge joining the centers. -/
private theorem align_ports : ∀ (a b c : Port), a ≠ b → a ≠ c → b ≠ c → b ≠ 1 →
    ∀ f g : Family, ∃ t u z : Bool, ∀ i : Port, mixed z (portColor f t i) (portColor g u (permutationAt a b c i)) = true := by decide

private theorem edge_covered : ∀ i j : I, i ≠ 0 → j ≠ 0 → ladder i j = true →
    ∃ k : Fin 9, sideEdge k = (i,j) ∨ sideEdge k = (j,i) := by decide
private theorem at_zero : ∀ i : I, ladder 0 i = true ↔ ∃ j : Port, port j = i := by decide
private theorem port_inj : ∀ i j : Port, port i = port j → i = j := by decide

private def encodeNine (f : Fin 9 → Bool) : Fin 512 :=
  let b := BitVec.ofBoolListLE (List.ofFn f)
  ⟨b.toNat,by have h := b.isLt; simpa [b] using h⟩

private theorem encodeNine_bit (f : Fin 9 → Bool) (k : Fin 9) : (encodeNine f).val.testBit k.val = f k := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD k.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  have lt : k.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using k.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_ofFn]

end Erdos151LinkForms
end

section
/- A coloring extension over two adjacent centers. When their ladder chords
point to different common neighbors, the boundary colors always extend. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {u v : Fin n}

private theorem mix₁ : ∀ a b c : Bool, mixed a b c = mixed b a c := by decide
private theorem mix₂ : ∀ a b c : Bool, mixed a b c = mixed a c b := by decide
private theorem mix₃ : ∀ a b c : Bool, mixed a b c = mixed c b a := by decide

private def Coloring.bit {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) :=
  @decide (col.red.adj x y) (Classical.propDecidable _)
private theorem Coloring.bit_symm {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) : col.bit x y = col.bit y x := by
  classical
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((show col.red.adj x y ↔ col.red.adj y x from
    ⟨col.red.symm,col.red.symm⟩).trans decide_eq_true_iff.symm))
private theorem Coloring.bit_mixed {G : Graph (Fin n)} (col : G.Coloring) {x y z : Fin n} (h : G.Triangle x y z) :
    mixed (col.bit x y) (col.bit x z) (col.bit y z) = true := by
  classical
  have red {a b} (h : col.bit a b = true) : col.red.adj a b := of_decide_eq_true h
  have blue {a b} (edge : G.adj a b) (no : col.bit a b = false) : col.blue.adj a b :=
    (col.edge.mp edge).resolve_left (fun r => Bool.noConfusion (no.symm.trans (decide_eq_true r)))
  cases a : col.bit x y <;> cases b : col.bit x z <;> cases c : col.bit y z <;> try rfl
  · exact False.elim (col.blueFree ⟨blue h.1 a,blue h.2.1 b,blue h.2.2 c⟩)
  · exact False.elim (col.redFree ⟨red a,red b,red c⟩)

private theorem glue {u v : Fin n} (uv : C.adj u v) (col : (C.erase u v).Coloring)
    (f g : Fin n → Bool) (z : Bool)
    (left : ∀ {a b}, C.Triangle u a b → a ≠ v → b ≠ v → mixed (f a) (f b) (col.bit a b) = true)
    (right : ∀ {a b}, C.Triangle v a b → a ≠ u → b ≠ u → mixed (g a) (g b) (col.bit a b) = true)
    (both : ∀ {a}, C.adj u a → C.adj v a → mixed z (f a) (g a) = true) : Nonempty C.Coloring := by
  let color := fun x y => if x = u then (if y = v then z else f y) else
    if y = u then (if x = v then z else f x) else if x = v then g y else if y = v then g x else col.bit x y
  have ne {a b} (ab : C.adj a b) : a ≠ b := fun eq => C.irr b (eq ▸ ab)
  have un := ne uv
  have flip (a b : Fin n) : color a b = color b a := by
    by_cases au : a = u <;> by_cases bu : b = u <;> by_cases av : a = v <;> by_cases bv : b = v <;>
      simp [color,au,bu,av,bv,un,Ne.symm un,col.bit_symm a b] at *
  have atU {a b : Fin n} (tri : C.Triangle u a b) :
      mixed (color u a) (color u b) (color a b) = true := by
    obtain ⟨ua,ub,ab⟩ := tri
    have au := Ne.symm (ne ua); have bu := Ne.symm (ne ub)
    by_cases av : a = v
    · subst a
      simpa [color,un,Ne.symm un,bu,Ne.symm (ne ab)] using both ub ab
    by_cases bv : b = v
    · subst b
      simpa [color,un,Ne.symm un,au,av,mix₁ (f a) z] using both ua (C.symm ab)
    simpa [color,au,bu,av,bv] using left ⟨ua,ub,ab⟩ av bv
  have atV {a b : Fin n} (tri : C.Triangle v a b) (au : a ≠ u) (bu : b ≠ u) :
      mixed (color v a) (color v b) (color a b) = true := by
    simpa [color,Ne.symm un,au,bu,Ne.symm (ne tri.1),Ne.symm (ne tri.2.1)] using right tri au bu
  apply coloring_of_bits C color flip
  intro a b c tri e₁ e₂
  have contradiction (ok : mixed (color a b) (color a c) (color b c) = true) : False := by
    simp [mixed,←e₁,←e₂] at ok
  apply contradiction
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases au : a = u
  · subst a; exact atU ⟨ab,ac,bc⟩
  by_cases bu : b = u
  · subst b; rw [flip a u,mix₂]; exact atU ⟨C.symm ab,bc,ac⟩
  by_cases cu : c = u
  · subst c; rw [flip a u,flip b u,mix₃,mix₁]; exact atU ⟨C.symm ac,C.symm bc,ab⟩
  by_cases av : a = v
  · subst a; exact atV ⟨ab,ac,bc⟩ bu cu
  by_cases bv : b = v
  · subst b; rw [flip a v,mix₂]; exact atV ⟨C.symm ab,bc,ac⟩ au cu
  by_cases cv : c = v
  · subst c; rw [flip a v,flip b v,mix₃,mix₁]; exact atV ⟨C.symm ac,C.symm bc,ab⟩ au bu
  have kept {a b : Fin n} (e : C.adj a b) (hu : a ≠ u) (hv : a ≠ v) : (C.erase u v).adj a b :=
    ⟨e,fun h => h.elim (fun z => hu z.1) (fun z => hv z.1)⟩
  simpa [color,au,bu,cu,av,bv,cv] using col.bit_mixed ⟨kept ab au av,kept ac au av,kept bc bu bv⟩

private def boundary {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool) : Fin 512 :=
  encodeNine (fun k => base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2))

private theorem local_paint {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool)
    (sym : ∀ a b, base a b = base b a) (t : Bool) :
    ∃ f : Fin n → Bool,
      (∀ {a b}, C.Triangle x a b → a ≠ m.pt 0 → b ≠ m.pt 0 → mixed (f a) (f b) (base a b) = true) ∧
      ∀ i : Port, f (m.pt (port i)) = portColor (family (boundary m base)) t i := by
  classical
  let b := boundary m base
  let f := fun z => if h : ∃ i, m.pt i = z then spoke b t (Classical.choose h) else false
  have actual (i : I) : f (m.pt i) = spoke b t i := by
    have h : ∃ j, m.pt j = m.pt i := ⟨i,rfl⟩
    simp [f,h,m.inj (Classical.choose_spec h)]
  refine ⟨f,?_,fun i => (actual _).trans ((valid_spokes b t).2 i)⟩
  intro a c tri a0 c0
  obtain ⟨i,rfl⟩ := (m.covers _).mp tri.1
  obtain ⟨j,rfl⟩ := (m.covers _).mp tri.2.1
  have ni : i ≠ 0 := fun h => a0 (congrArg m.pt h)
  have nj : j ≠ 0 := fun h => c0 (congrArg m.pt h)
  obtain ⟨k,h⟩ := edge_covered i j ni nj ((m.adj _ _).mp tri.2.2)
  have val := (valid_spokes b t).1 k
  have encoded : b.val.testBit k.val = base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2) := encodeNine_bit _ _
  rw [encoded] at val
  rw [actual,actual]
  rcases h with h|h
  · simpa [h] using val
  · simpa [h,sym (m.pt j) (m.pt i),mix₁ (spoke b t j) (spoke b t i)] using val

private theorem port_cover (m : LinkModel C u ladder) (root : m.pt 0 = v) {a : Fin n}
    (ua : C.adj u a) (va : C.adj v a) : ∃ i : Port, m.pt (port i) = a := by
  obtain ⟨i,rfl⟩ := (m.covers _).mp ua
  obtain ⟨k,hk⟩ := (at_zero i).mp ((m.adj 0 i).mp (root.symm ▸ va))
  exact ⟨k,congrArg m.pt hk⟩

/-- The chord through the other center must select the same common neighbor
at both ends of a core edge. -/
private theorem EdgeMinimal.chords_agree (minimal : C.EdgeMinimal)
    (m : LinkModel C u ladder) (l : LinkModel C v ladder) (hm : m.pt 0 = v) (hl : l.pt 0 = u) :
    m.pt 4 = l.pt 4 := by
  classical
  apply Classical.byContradiction
  intro diff
  have uv : C.adj u v := hm ▸ m.near 0
  obtain ⟨col⟩ := minimal.2 (C.erase u v) (fun ⦃_ _⦄ h => h.1) ⟨u,v,uv,fun h => h.2 (.inl ⟨rfl,rfl⟩)⟩
  have find (i : Port) : ∃ j : Port, l.pt (port j) = m.pt (port i) := by
    apply port_cover l hl
    · rw [←hm]; exact (m.adj _ _).mpr ((at_zero _).mpr ⟨i,rfl⟩)
    · exact m.near _
  let p := fun i => Classical.choose (find i)
  have spec (i : Port) : l.pt (port (p i)) = m.pt (port i) := Classical.choose_spec (find i)
  have inj {i j : Port} (eq : p i = p j) : i = j :=
    port_inj _ _ (m.inj ((spec i).symm.trans ((congrArg (fun k => l.pt (port k)) eq).trans (spec j))))
  have different : p 1 ≠ 1 := fun eq => diff (by simpa [eq,port] using (spec 1).symm)
  obtain ⟨t,s,z,join⟩ := align_ports (p 0) (p 1) (p 2) (fun e => (by decide : (0:Port) ≠ 1) (inj e))
    (fun e => (by decide : (0:Port) ≠ 2) (inj e)) (fun e => (by decide : (1:Port) ≠ 2) (inj e)) different
    (family (boundary m col.bit)) (family (boundary l col.bit))
  obtain ⟨f,goodF,portsF⟩ := local_paint m col.bit col.bit_symm t
  obtain ⟨g,goodG,portsG⟩ := local_paint l col.bit col.bit_symm s
  apply minimal.1 (glue uv col f g z (hm ▸ goodF) (hl ▸ goodG) ?_)
  intro a ua va
  obtain ⟨i,rfl⟩ := port_cover m hm ua va
  rw [portsF,←spec i,portsG]
  have eq : permutationAt (p 0) (p 1) (p 2) i = p i := by
    have h := (by decide : ∀ k : Port, k = 0 ∨ k = 1 ∨ k = 2) i
    rcases h with rfl|rfl|rfl <;> rfl
  simpa only [eq] using join i

end
end Erdos151Global.Graph
end

section
/- An eight-regular K4-free minimal Ramsey core is impossible. Consistency
of ladder chords across adjacent centers forces an octahedron. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange Erdos151Threshold16
noncomputable section
variable {n : Nat} {C F : Graph (Fin n)} {v : Fin n}

private def rot (i j : I) : I := ⟨(i.val+j.val)%8,Nat.mod_lt _ (by decide)⟩
private def back (i j : I) : I := ⟨(j.val+8-i.val)%8,Nat.mod_lt _ (by decide)⟩
private def opp (i : I) := rot i 4
private theorem rotations : ∀ i j : I, back i (rot i j) = j ∧ rot i (back i j) = j := by decide
private theorem preserves : ∀ i j k : I, ladder (rot i j) (rot i k) = ladder j k := by decide
private theorem opp_preserves : ∀ i j : I, ladder (opp i) (opp j) = ladder i j := by decide
private theorem opp_twice : ∀ i : I, opp (opp i) = i := by decide
private theorem rot_zero : ∀ i : I, rot i 0 = i := by decide

private def LinkModel.rotate (m : LinkModel C v ladder) (i : I) : LinkModel C v ladder :=
  let p : Perm8 := ⟨rot i,back i,fun j => (rotations i j).1,fun j => (rotations i j).2⟩
  ⟨m.toFrame.relabel p,fun j k => (m.adj _ _).trans (by rw [preserves])⟩

private theorem mates (minimal : C.EdgeMinimal) {u v : Fin n} (m : LinkModel C u ladder) (l : LinkModel C v ladder)
    {i j : I} (a : m.pt i = v) (b : l.pt j = u) : m.pt (opp i) = l.pt (opp j) := by
  apply minimal.chords_agree (m.rotate i) (l.rotate j)
  · change m.pt (rot i 0) = v; rwa [rot_zero]
  · change l.pt (rot j 0) = u; rwa [rot_zero]

private theorem regular_octahedron (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight) :
    Nonempty (Octahedron C) := by
  have edge : ∃ u v, C.adj u v := by
    apply Classical.byContradiction
    intro none
    exact minimal.1 (coloring_of_bits C (fun _ _ => false) (fun _ _ => rfl)
      (fun {a b c} tri => False.elim (none ⟨a,b,tri.1⟩)))
  obtain ⟨v,w,vw⟩ := edge
  have model {x y} (e : C.adj x y) :=
    minimal.ladder_links four reg (mem_select.mpr ⟨List.mem_finRange _,y,e⟩)
  obtain ⟨h⟩ := model vw
  let a := h.pt 0
  let b := h.pt 1
  let c := h.pt 4
  let d := h.pt 5
  have va : C.adj v a := h.near _
  have vb : C.adj v b := h.near _
  have vc : C.adj v c := h.near _
  have vd : C.adj v d := h.near _
  have ab : C.adj a b := (h.adj 0 1).mpr (by decide)
  have ac : C.adj a c := (h.adj 0 4).mpr (by decide)
  have bd : C.adj b d := (h.adj 1 5).mpr (by decide)
  have cd : C.adj c d := (h.adj 4 5).mpr (by decide)
  obtain ⟨ma⟩ := model (C.symm va)
  obtain ⟨mb⟩ := model (C.symm vb)
  obtain ⟨i,hi⟩ := (ma.covers _).mp (C.symm va)
  obtain ⟨j,hj⟩ := (ma.covers _).mp ab
  obtain ⟨s,hs⟩ := (mb.covers _).mp (C.symm vb)
  obtain ⟨t,ht⟩ := (mb.covers _).mp (C.symm ab)
  have cpos : ma.pt (opp i) = c := mates minimal ma h hi (j := 0) rfl
  have dpos : mb.pt (opp s) = d := mates minimal mb h hs (j := 1) rfl
  let k := ma.pt (opp j)
  have kpos : k = mb.pt (opp t) := mates minimal ma mb hj ht
  have ak : C.adj a k := ma.near _
  have bk : C.adj b k := kpos ▸ mb.near (opp t)
  have parallel {x : Fin n} (m : LinkModel C x ladder) (i j : I) (e : C.adj (m.pt i) (m.pt j)) :
      C.adj (m.pt (opp i)) (m.pt (opp j)) := (m.adj _ _).mpr ((opp_preserves _ _).trans ((m.adj _ _).mp e))
  have ck : C.adj c k := cpos ▸ parallel ma i j (by rw [hi,hj]; exact vb)
  have dk : C.adj d k := by rw [←dpos,kpos]; exact parallel mb s t (by rw [hs,ht]; exact va)
  have vk : v ≠ k := by
    intro eq
    have ij : i = opp j := ma.inj (hi.trans eq)
    have cb : c = b := cpos.symm.trans ((congrArg (fun l => ma.pt (opp l)) ij).trans (by rw [opp_twice,hj]))
    exact (by decide : (4:I) ≠ 1) (h.inj cb)
  let p := fun z : Bool => if z then k else v
  let q := fun z : Bool => if z then d else a
  let r := fun z : Bool => if z then c else b
  refine ⟨p,q,r,vk,fun eq => (by decide : (0:I) ≠ 5) (h.inj eq),fun eq => (by decide : (1:I) ≠ 4) (h.inj eq),?_,?_,?_⟩
  all_goals intro x y; cases x <;> cases y <;> simp only [p,q,r,Bool.false_eq_true,ite_false,ite_true] <;>
    first | assumption | apply C.symm; assumption

/-- Isolated vertices may remain in the spanning representation. Regularity
here concerns exactly the vertices incident with a core edge. -/
private theorem EdgeMinimal.not_eight_regular (minimal : C.EdgeMinimal) (four : C.FourFree) : ¬ C.RegularEight := by
  intro regular
  obtain ⟨o⟩ := regular_octahedron minimal four regular
  exact minimal.no_octahedron (Nat.le_of_eq (minimal.saturation four regular).2) o

private theorem EdgeMinimal.exists_degree_ne_eight (minimal : C.EdgeMinimal) (four : C.FourFree) :
    ∃ v ∈ C.activeVertices, (C.neighbors v).length ≠ 8 := by
  apply Classical.byContradiction
  intro none
  exact minimal.not_eight_regular four (fun v hv => Classical.byContradiction (fun ne => none ⟨v,hv,ne⟩))

private theorem EdgeMinimal.exists_degree_at_least_nine (minimal : C.EdgeMinimal) (four : C.FourFree) (order : 7 ≤ n) :
    ∃ v ∈ C.activeVertices, 9 ≤ (C.neighbors v).length := by
  obtain ⟨v,hv,ne⟩ := minimal.exists_degree_ne_eight four
  have lower := minimal.degree_at_least_eight four order (mem_select.mp hv).2
  change 8 ≤ (C.neighbors v).length at lower
  exact ⟨v,hv,by omega⟩


private def PivotBounds16 (F C : Graph (Fin n)) := ∀ v ∈ C.activeVertices, 9 ≤ (F.anchors C v).length →
  2 * C.linkEdges v + 7 * (C.neighbors v).length + 4 * (n - 1 - (F.anchors C v).length) ≤
    28 * (F.anchors C v).length + allowance16 (F.anchors C v).length

private theorem ReducedCore16.bounds_of_pivots (h : ReducedCore16 F C) (pivot : PivotBounds16 F C) :
    CoreBounds16 F C :=
  ⟨h.minimal.incidence_inequality,h.minimal.exists_degree_ne_eight (fun ⦃_ _ _ _⦄ ab ac ad bc bd cd =>
    h.four (h.sub ab) (h.sub ac) (h.sub ad) (h.sub bc) (h.sub bd) (h.sub cd)),pivot⟩

private theorem safe_sixteen_of_pivot_bounds (order : 105 ≤ n) (threshold : RamseyThreshold n 16)
    (pivots : ∀ F C : Graph (Fin n), ReducedCore16 F C → PivotBounds16 F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 16 :=
  safe_sixteen_of_core_bounds order threshold (fun F C h => h.bounds_of_pivots (pivots F C h)) G four

end
end Erdos151Global.Graph
end

section
/- Small Ramsey bounds used for the outsiders at a pivot. All bounds
count vertices and refer to lists without repetitions. -/
namespace Erdos151SmallRamsey
open Erdos151PivotLoss Erdos151MarkerExchange
variable {V : Type} {E : V → V → Prop}

private def Hom (R : V → V → Prop) (L : List V) :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b

private def Cap (R : V → V → Prop) (L : List V) (k : Nat) :=
  ∀ T : List V, T ⊆ L → T.Nodup → Hom R T → T.length ≤ k

private abbrev Opp (E : V → V → Prop) := fun a b => ¬ E a b

private def Ramsey (E : V → V → Prop) (c i k : Nat) :=
  ∀ L : List V, L.Nodup → Cap E L c → Cap (fun a b => ¬ E a b) L i → L.length ≤ k

private theorem Cap.restrict {R : V → V → Prop} {K L : List V} {k : Nat}
    (cap : Cap R L k) (sub : K ⊆ L) : Cap R K k :=
  fun T h => cap T (fun _ hx => sub (h hx))

private theorem homCons {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x : V} {T : List V} (h : Hom R T) (all : ∀ a ∈ T, R x a) : Hom R (x :: T) := by
  intro a ha b hb ne
  rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
  · exact False.elim (ne rfl)
  · exact all _ hb'
  · exact sym (all _ ha')
  · exact h _ ha' _ hb' ne

private theorem capNear {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x : V} {L : List V} {k : Nat} (nd : (x :: L).Nodup) (cap : Cap R (x :: L) (k+1)) :
    Cap R (select L (R x)) k := by
  intro T sub dist h
  have inc : T ⊆ L := fun _ ht => (mem_select.mp (sub ht)).1
  have xout : x ∉ T := fun hx => (List.nodup_cons.mp nd).1 (inc hx)
  have bound := cap (x :: T) (List.cons_subset_cons _ inc) (List.nodup_cons.mpr ⟨xout,dist⟩)
    (homCons sym h (fun _ ht => (mem_select.mp (sub ht)).2))
  simpa using bound

private theorem opposite_of_one {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {L : List V} (cap : Cap R L 1) : Hom (Opp R) L := by
  intro a ha b hb ne edge
  have sub : [a,b] ⊆ L := by simp [ha,hb]
  have pair : Hom R [a,b] := homCons sym (fun x hx y hy h => by simp_all)
    (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ edge)
  have lim := cap [a,b] sub (by simp [ne]) pair
  simp at lim

private theorem clique_one (sym : ∀ {a b}, E a b → E b a) (i : Nat) : Ramsey E 1 i i :=
  fun L nd c p => p L (fun _ h => h) nd (opposite_of_one sym c)

private theorem independent_one (sym : ∀ {a b}, E a b → E b a) (c : Nat) : Ramsey E c 1 c := by
  intro L nd p i
  apply p L (fun _ h => h) nd
  have h := opposite_of_one (R := Opp E) (fun q r => q (sym r)) i
  exact fun a ha b hb ne => Classical.byContradiction (h a ha b hb ne)

private theorem degree_bounds (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    {L : List V} (nd : L.Nodup) (pc : Cap E L (c+1)) (pi' : Cap (Opp E) L (i+1))
    {x : V} (hx : x ∈ L) :
    (nbrs E L x).length ≤ A ∧ L.length ≤ (nbrs E L x).length + B + 1 := by
  classical
  let T := L.erase x
  have perm : L.Perm (x :: T) := List.perm_cons_erase hx
  have nd' : (x :: T).Nodup := perm.nodup_iff.mp nd
  have sub : (x :: T) ⊆ L := fun _ h => perm.mem_iff.mpr h
  have near := capNear (R := E) sym nd' (pc.restrict sub)
  have far := capNear (R := Opp E) (fun q r => q (sym r)) nd' (pi'.restrict sub)
  have into {P : V → Prop} : select T P ⊆ L :=
    fun _ h => sub (List.mem_cons_of_mem _ (mem_select.mp h).1)
  have b1 := adj _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) near (pi'.restrict into)
  have b2 := miss _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) (pc.restrict into) far
  have count : (nbrs E L x).length = (select T (E x)).length := by
    simpa [nbrs,select,irr x] using (perm.filter (fun y => decide (E x y))).length_eq
  have part := length_split (V := V) T (fun y => E x y)
  have size := perm.length_eq
  change (select T (fun y => ¬ E x y)).length ≤ B at b2
  simp only [List.length_cons] at size
  change (select T (E x)).length ≤ A at b1
  rw [count]
  refine ⟨b1,?_⟩
  calc
    L.length = T.length + 1 := size
    _ = ((select T (E x)).length + (select T (fun y => ¬ E x y)).length) + 1 := congrArg (· + 1) part.symm
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left b2 _) 1

private theorem recurrence (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B) :
    Ramsey E (c+1) (i+1) (A+B+1) := by
  intro L nd p q
  cases L with
  | nil => simp
  | cons x T =>
    have h := degree_bounds (E := E) sym irr adj miss nd p q (List.mem_cons_self (a := x) (l := T))
    omega

private theorem even_sum (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) (L : List V) :
    ∃ k, total L (fun y => (nbrs E L y).length) = 2*k := by
  classical
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x T ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k + (nbrs E T x).length,?_⟩
    have rows := total_eq (xs := T) (f := fun y => (nbrs E (x :: T) y).length)
      (g := fun y => (nbrs E T y).length + flag (E x y)) (by
        intro y _
        by_cases e : E x y
        · simp [nbrs,select,flag,e,sym e]
        · have back : ¬ E y x := fun yx => e (sym yx)
          simp [nbrs,select,flag,e,back])
    rw [total_cons,rows,total_add,h,total_flag]
    have self : (nbrs E (x :: T) x).length = (nbrs E T x).length := by simp [nbrs,select,irr x]
    rw [self]; change _ + (2*k + (nbrs E T x).length) = _; omega

private theorem parity_nine (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    (sum : A+B+1 = 9) (odd : A % 2 = 1) : Ramsey E (c+1) (i+1) 8 := by
  intro L nd p q
  have lim := recurrence (E := E) sym irr adj miss L nd p q
  apply Classical.byContradiction; intro large
  have nine : L.length = 9 := by omega
  have degrees := total_eq (xs := L) (f := fun y => (nbrs E L y).length) (g := fun _ => A) (by
    intro x hx
    have h := degree_bounds (E := E) sym irr adj miss nd p q hx
    omega)
  obtain ⟨k,hk⟩ := even_sum (E := E) sym irr L
  rw [total_const,nine,hk] at degrees
  omega

private theorem ramsey22 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 2 5 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 2) (independent_one (E := E) sym 2)

private theorem ramsey23 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 3 8 :=
  parity_nine (E := E) sym irr (clique_one (E := E) sym 3) (ramsey22 (E := E) sym irr) rfl rfl

private theorem ramsey32 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 2 8 :=
  parity_nine (E := E) sym irr (ramsey22 (E := E) sym irr) (independent_one (E := E) sym 3) rfl rfl

private theorem ramsey33 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 3 17 :=
  recurrence (E := E) sym irr (ramsey23 (E := E) sym irr) (ramsey32 (E := E) sym irr)

private theorem cap_of_triangle_free {L : List V}
    (tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, E a b → E a c → ¬ E b c) : Cap E L 2 := by
  intro T sub nd h
  exact Erdos151FourteenPivots.at_most_two nd (fun a ha b hb c hc ab ac bc =>
    tri a (sub ha) b (sub hb) c (sub hc) (h a ha b hb ab) (h a ha c hc ac) (h b hb c hc bc))

private theorem cap_of_four_free (four : ∀ {a b c d}, E a b → E a c → E a d → E b c → E b d → ¬ E c d)
    (L : List V) : Cap E L 3 := by
  intro T _ nd h
  cases T with
  | nil => simp
  | cons a T =>
    have inT {x : V} (hx : x ∈ T) := List.mem_cons_of_mem a hx
    have spoke {x : V} (hx : x ∈ T) := h a (by simp) x (inT hx)
      (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hx))
    have bound := Erdos151FourteenPivots.at_most_two (List.nodup_cons.mp nd).2 (fun b hb c hc d hd bc bd cd =>
      four (spoke hb) (spoke hc) (spoke hd) (h b (inT hb) c (inT hc) bc)
        (h b (inT hb) d (inT hd) bd) (h c (inT hc) d (inT hd) cd))
    simp only [List.length_cons]; omega

private theorem ramsey24 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 4 13 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 4) (ramsey23 (E := E) sym irr)

private theorem ramsey34 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 4 31 :=
  recurrence (E := E) sym irr (ramsey24 (E := E) sym irr) (ramsey33 (E := E) sym irr)

private theorem ramsey25 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 5 19 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 5) (ramsey24 (E := E) sym irr)

private theorem ramsey35 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 5 51 :=
  recurrence (E := E) sym irr (ramsey25 (E := E) sym irr) (ramsey34 (E := E) sym irr)

private theorem ramsey26 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 6 26 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 6) (ramsey25 (E := E) sym irr)

private theorem ramsey36 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 6 78 :=
  recurrence (E := E) sym irr (ramsey26 (E := E) sym irr) (ramsey35 (E := E) sym irr)

end Erdos151SmallRamsey
end


section
/- Outsider deficit bounds at threshold 14 (cap = 13).
For a host neighborhood of size d (9 <= d <= 13), deleting its pivot leaves
room for at most 14 - d participants. Combined with compatible outsiders and
the degree-12 rebate, whole-unit allowances are 121, 97, 74, 50, and 26. -/
namespace Erdos151OutsiderPivots16
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151FourteenPivots Erdos151SmallRamsey
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}

private theorem append_free {T R : List V} (sym : ∀ {x y}, E x y → E y x)
    (base : Free E R) (added : Free E T) (one : ∀ x ∈ T, Eligible E R x)
    (mix : ∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ R, E x y → E x t → ¬ E y t) : Free E (T ++ R) := by
  constructor
  · intro a ha b hb ab
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR
    · exact added.1 a aT b bT ab
    · exact (one a aT).1 b bR ab
    · obtain ⟨z,bz,az⟩ := (one b bT).1 a aR (sym ab)
      exact ⟨z,az,bz⟩
    · exact base.1 a aR b bR ab
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR <;>
      rcases List.mem_append.mp hc with cT | cR
    · exact added.2 a aT b bT c cT ab ac bc
    · exact mix a aT b bT c cR ab ac bc
    · exact mix a aT c cT b bR ac ab (sym bc)
    · exact (one a aT).2 b bR c cR ab ac bc
    · exact mix b bT c cT a aR bc (sym ab) (sym ac)
    · exact (one b bT).2 a aR c cR (sym ab) bc ac
    · exact (one c cT).2 a aR b bR (sym ac) (sym bc) ab
    · exact base.2 a aR b bR c cR ab ac bc

private theorem pivot_swap_bound (G : Neighborhood E S X 15) {s : V} (hs : s ∈ S) {K : List V}
    (sub : K ⊆ X) (nd : K.Nodup) (pos : ∀ x ∈ K, 0 < points E S x s)
    (pairs : ∀ x ∈ K, ∀ y ∈ K, E x y → Strong E (nbrs E S x) x s ∨ Strong E (nbrs E S y) y s) :
    K.length + S.length ≤ 16 := by
  let R := select S (· ≠ s)
  have spoke {x : V} (hx : x ∈ K) : E x s := (mem_select.mp (positive_info (pos x hx)).1).2
  have strongTri {x y t : V} (hx : x ∈ K) (hy : y ∈ K) (ht : t ∈ R)
      (strong : Strong E (nbrs E S x) x s) (xy : E x y) (xt : E x t) (yt : E y t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm (spoke hy)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke hx)) (G.symm (spoke hy)) (joined t (mem_select.mpr ⟨ts,xt⟩) ne) xy xt yt
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,
    fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safe := append_free (E := E) G.symm safeR (free_of_common_center (E := E) G.symm G.four (fun _ h => spoke h))
    (fun x hx => eligible_of_clear (positive_info (pos x hx)).2) (by
      intro x hx y hy t ht xy xt yt
      rcases pairs x hx y hy xy with st | st
      · exact strongTri hx hy ht st xy xt yt
      · exact strongTri hy hx ht st (G.symm xy) yt xt)
  have dist : (K ++ R).Nodup := List.nodup_append.mpr ⟨nd,G.distinct.sublist List.filter_sublist,
    fun _ hx _ ht eq => G.exterior _ (sub hx) (eq ▸ (mem_select.mp ht).1)⟩
  have bound := G.cap (K ++ R) dist safe
  have size := select_omit_length G.distinct hs
  change R.length + 1 = S.length at size
  rw [List.length_append] at bound
  omega

private theorem pivot_load (G : Neighborhood E S X 15) {s : V} (hs : s ∈ S) :
    total X (fun x => points E S x s) ≤ 4 * (16 - S.length) := by
  classical
  let f := fun x => points E S x s
  let D := select X (fun x => 0 < f x)
  let strong := fun x => Strong E (nbrs E S x) x s
  let A := select D strong
  let W := select D (fun x => ¬ strong x)
  have inD {x : V} (mem : x ∈ D) : x ∈ X ∧ 0 < f x := mem_select.mp mem
  have aD {x : V} (mem : x ∈ A) : x ∈ D := (mem_select.mp mem).1
  have wD {x : V} (mem : x ∈ W) : x ∈ D := (mem_select.mp mem).1
  have dw : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have wa : A.Nodup := dw.sublist List.filter_sublist
  have ww : W.Nodup := dw.sublist List.filter_sublist
  have spoke {x : V} (mem : x ∈ W) : E x s := (mem_select.mp (positive_info (inD (wD mem)).2).1).2
  have safeW := free_of_common_center (E := E) G.symm G.four (fun x (h : x ∈ W) => spoke h)
  have weakCap := G.cap W ww safeW
  have tri := cap_of_triangle_free safeW.2
  have exchange (J : List V) (sub : J ⊆ W) (nd : J.Nodup) (h : Hom (fun a b => ¬ E a b) J) :
      A.length + J.length + S.length ≤ 16 := by
    have inside {x : V} (hx : x ∈ A ++ J) : x ∈ D := (List.mem_append.mp hx).elim aD (fun j => wD (sub j))
    have dist : (A ++ J).Nodup := List.nodup_append.mpr ⟨wa,nd,fun x hx y hy eq =>
      (mem_select.mp (sub hy)).2 (eq ▸ (mem_select.mp hx).2)⟩
    have cap := pivot_swap_bound G hs (fun _ hx => (inD (inside hx)).1) dist (fun _ hx => (inD (inside hx)).2) (by
      intro x hx y hy xy
      rcases List.mem_append.mp hx with ax | jx
      · exact .inl (mem_select.mp ax).2
      rcases List.mem_append.mp hy with ay | jy
      · exact .inr (mem_select.mp ay).2
      exact False.elim (h x jx y jy (fun eq => G.irr y (eq ▸ xy)) xy))
    simpa only [List.length_append] using cap
  let r := 16 - S.length - A.length
  have base := exchange [] (by simp) (by simp) (by simp [Hom])
  simp only [List.length_nil,Nat.add_zero] at base
  have cap : Cap (fun a b => ¬ E a b) W r := by
    intro T sub nd h
    have lim := exchange T sub nd h
    dsimp [r]; omega
  have weak : W.length ≤ 4*r := by
    by_cases zero : r = 0
    · cases val : W with
      | nil => simp
      | cons x T =>
        have work := cap [x] (by simp [val]) (by simp) (by simp [Hom])
        simp [zero] at work
    by_cases one : r = 1
    · have lim := independent_one (E := E) G.symm 2 W ww tri (one ▸ cap)
      omega
    by_cases two : r = 2
    · have lim := ramsey22 (E := E) G.symm G.irr W ww tri (two ▸ cap)
      omega
    by_cases three : r = 3
    · have lim := ramsey23 (E := E) G.symm G.irr W ww tri (three ▸ cap)
      omega
    omega
  have aLoad := total_le (xs := A) (f := f) (g := fun _ => 4)
    (fun _ _ => (points_bounds (E := E) (S := S)).1)
  have wLoad := total_le (xs := W) (f := f) (g := fun _ => 1)
    (fun _ h => (points_bounds (E := E) (S := S)).2.2 (mem_select.mp h).2)
  rw [total_const] at aLoad wLoad
  have split := total_split D strong f
  have onlyPos := total_select X (fun x => 0 < f x) f (fun x _ hx => by omega)
  change total A f + total W f = total D f at split
  change total X f = total D f at onlyPos
  change total X f ≤ _
  dsimp [r] at weak
  omega

private theorem compatible_cap (G : Neighborhood E S X 15) :
    Cap (fun a b => ¬ E a b) (compatible E S X) (15 - S.length) := by
  intro T sub nd h
  have into {x : V} (hx : x ∈ T) : x ∈ X ∧ Eligible E S x := mem_select.mp (sub hx)
  have safe := appendIndependent (E := E) G.symm G.irr S T G.safe (fun _ hx => (into hx).2) (by
    intro x hx y hy xy
    exact h x hx y hy (fun eq => G.irr y (eq ▸ xy)) xy)
  have dist : (T ++ S).Nodup := List.nodup_append.mpr ⟨nd,G.distinct,
    fun _ hx _ hy eq => G.exterior _ (into hx).1 (eq ▸ hy)⟩
  have lim := G.cap _ dist safe
  rw [List.length_append] at lim; omega

private theorem compatible_sizes (G : Neighborhood E S X 15) :
    (S.length = 9 → (compatible E S X).length ≤ 78) ∧
    (S.length = 10 → (compatible E S X).length ≤ 51) ∧
    (S.length = 11 → (compatible E S X).length ≤ 31) ∧
    (S.length = 12 → (compatible E S X).length ≤ 17) ∧
    (S.length = 13 → (compatible E S X).length ≤ 8) ∧
    (S.length = 15 → (compatible E S X).length = 0) := by
  let Y := compatible E S X
  have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have c := cap_of_four_free (E := E) G.four Y
  have i : Cap (fun a b => ¬ E a b) Y (15 - S.length) := compatible_cap G
  refine ⟨fun d => ramsey36 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey35 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey34 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey33 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey32 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),?_⟩
  intro d
  change Y.length = 0
  cases val : Y with
  | nil => rfl
  | cons x T =>
    have lim := i [x] (by simp [val]) (by simp) (by simp [Hom])
    simp [d] at lim

private theorem point_of_eligible {x s : V} (h : Eligible E S x) (mem : s ∈ S) (xs : E x s) :
    0 < points E S x s := by
  classical
  by_cases single : Single E S x s
  · simp [points,single]
  · have clear : Clear E (nbrs E S x) x s :=
      ⟨fun a ha _ b => b.2 (h.1 a (mem_select.mp ha).1 b.1),
       fun a ha _ b hb _ => h.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1
         (mem_select.mp ha).2 (mem_select.mp hb).2⟩
    simpa only [points,if_neg single,charge] using
      (positive_iff (E := E) (nbrs E S x) x s).mpr ⟨mem_select.mpr ⟨mem,xs⟩,clear⟩

private theorem no_double_at_nonsingle (G : Neighborhood E S X 15) (d : S.length = 14)
    {x s : V} (hx : x ∈ X) (hs : s ∈ S) (p : 0 < points E S x s) (ns : ¬ Single E S x s) :
    ¬ Double E S X s := by
  classical
  rintro ⟨a,ha,b,hb,ab,sa,sb⟩
  have xa : x ≠ a := fun eq => ns (eq ▸ sa)
  have xb : x ≠ b := fun eq => ns (eq ▸ sb)
  have lim := pivot_swap_bound G hs (K := [x,a,b]) (by simp [hx,ha,hb]) (by simp [xa,xb,ab]) (by
    intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact p
    · simp [points,sa]
    · simp [points,sb]) (by
    intro u hu w hw edge
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu hw
    rcases hu with rfl | rfl | rfl
    · rcases hw with rfl | rfl | rfl
      · exact False.elim (G.irr _ edge)
      · exact .inr sa.strong
      · exact .inr sb.strong
    · exact .inl sa.strong
    · exact .inl sb.strong)
  simp [d] at lim

private theorem rebate_at_fourteen (G : Neighborhood E S X 15) (d : S.length = 14)
    (large : 3 ≤ (compatible E S X).length) : ∃ s ∈ S, ¬ Double E S X s := by
  classical
  let Y := compatible E S X
  have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have common {x y z : V} (hx : x ∈ Y) (hy : y ∈ Y) (xz : E x z) (yz : E y z) (ne : x ≠ y) :
      ∃ t ∈ S, E x t ∧ E y t := by
    apply Classical.byContradiction; intro miss
    obtain ⟨xX,xOK⟩ := mem_select.mp hx
    obtain ⟨yX,yOK⟩ := mem_select.mp hy
    have joint := eligibleCons (E := E) G.symm G.irr xOK (fun _ => ⟨z,xz,yz⟩)
      (fun t ht _ xt yt => miss ⟨t,ht,xt,yt⟩)
    have dist : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
    have lim := G.cap _ dist (freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr G.safe yOK) joint)
    simp [d] at lim
  change 3 ≤ Y.length at large
  match ey : Y with
  | x :: y :: z :: T =>
    have dist : (x :: y :: z :: T).Nodup := ey ▸ nd
    have hx : x ∈ Y := by simp [ey]
    have hy : y ∈ Y := by simp [ey]
    have hz : z ∈ Y := by simp [ey]
    have xy : x ≠ y := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have xz : x ≠ z := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have yz : y ≠ z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1 (by simp [eq])
    have e1 := compatible_adjacent G d hx hy xy
    have e2 := compatible_adjacent G d hx hz xz
    have e3 := compatible_adjacent G d hy hz yz
    obtain ⟨s,hs,xs,ys⟩ := common (x := x) (y := y) (by simp) (by simp) e2 e3 xy
    obtain ⟨t,ht,xt,zt⟩ := common (x := x) (y := z) (by simp) (by simp) e1 (G.symm e3) xz
    have diff : t ≠ s := fun eq => G.four e1 e2 xs e3 ys (eq ▸ zt)
    obtain ⟨xX,xOK⟩ := mem_select.mp hx
    exact ⟨s,hs,no_double_at_nonsingle G d xX hs (point_of_eligible xOK hs xs)
      (fun one => diff (one.2 t (mem_select.mpr ⟨ht,xt⟩)))⟩
  | [] | [_] | [_,_] => simp at large

private theorem fourteen_total (G : Neighborhood E S X 15) (d : S.length = 14) :
    total S (fun s => total X (fun x => points E S x s)) + 2*(compatible E S X).length ≤ 116 := by
  classical
  let load := fun s => total X (fun x => points E S x s)
  have size := compatible_at_most_three G d
  by_cases small : (compatible E S X).length ≤ 2
  · have lim := total_le (xs := S) (f := load) (g := fun _ => 8) (fun s hs => (pivot_capacity G d hs).1)
    rw [total_const,d] at lim
    change total S load + _ ≤ _
    omega
  · obtain ⟨s,hs,save⟩ := rebate_at_fourteen G d (by omega)
    have lim := total_le (xs := S) (f := fun t => load t + 2 * flag (t = s)) (g := fun _ => 8) (by
      intro t ht
      by_cases eq : t = s
      · subst t
        have saved : load s ≤ 6 := (pivot_capacity G d hs).2 save
        simp [flag]; omega
      · simpa [flag,eq] using (pivot_capacity G d ht).1)
    rw [total_add,total_scale,total_flag,total_const,d] at lim
    have one := List.length_pos_of_mem (mem_select.mpr ⟨hs,rfl⟩ : s ∈ select S (fun t => t = s))
    change total S load + _ ≤ _
    omega

private theorem outsider_deficit16 (G : Neighborhood E S X 15) (lo : 9 ≤ S.length) (hi : S.length ≤ 15)
    (hit : ∀ x ∈ X, ∃ s ∈ S, E x s) :
    total X (fun x => 4 - cost E S x) ≤ allowance16 S.length := by
  have rows := total_le (xs := X) (fun x hx => charged_row G (hit x hx))
  rw [total_scale,total_add,total_scale,total_flag,total_swap X S] at rows
  change 2 * total X (fun x => 4 - cost E S x) ≤
    total S (fun s => total X (fun x => points E S x s)) + 2 * (compatible E S X).length at rows
  have pivots := total_le (xs := S) (fun s hs => pivot_load G (s := s) hs)
  rw [total_const] at pivots
  have sz := compatible_sizes G
  rcases (show S.length = 9 ∨ S.length = 10 ∨ S.length = 11 ∨ S.length = 12 ∨ S.length = 13 ∨ S.length = 14 ∨ S.length = 15 by omega)
    with d | d | d | d | d | d | d
  · have good := sz.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 204; omega
  · have good := sz.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 171; omega
  · have good := sz.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 141; omega
  · have good := sz.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 113; omega
  · have good := sz.2.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 86; omega
  · have joint := fourteen_total G d
    rw [d]; change _ ≤ 58; omega
  · have good := sz.2.2.2.2.2 d
    simp only [d] at pivots ⊢
    change _ ≤ 30; omega

end
end Erdos151OutsiderPivots16
end

section
namespace Erdos151Global.Graph
open Erdos151Threshold16 Erdos151PivotLoss Erdos151MarkerExchange Erdos151OutsiderPivots16
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}

private theorem incidence_cost16 (h : ReducedCore16 F C) (v : Fin n) (order : 7 ≤ n)
    (G : Neighborhood F.adj (F.anchors C v) (F.exterior v) 15) :
    total (F.exterior v) (cost F.adj (F.anchors C v)) + 2*C.linkEdges v + 7*(C.neighbors v).length ≤
      28*(F.anchors C v).length := by
  let A := C.neighbors v
  let P := F.extras C v
  let S := F.anchors C v
  let X := F.exterior v
  have spoke {s : Fin n} (hs : s ∈ S) := F.symm ((mem_anchors h.sub).mp hs)
  have deg (s : Fin n) := G.degree_le_cap (world_nodup h.sub v) s
  have ordinary := total_le (xs := S) (fun s hs => exterior_degree15 S X (spoke hs) (deg s))
  rw [total_add,total_const] at ordinary
  have core := total_le (xs := A) (fun a ha => core_bare15 S X (deg a)
    (Nat.le_trans (h.min_eight order a ⟨v,C.symm (mem_neighbors.mp ha)⟩) (local_nonbare h.sub h.minimal v a)))
  rw [total_const] at core
  have extra := total_le (xs := P) (f := fun p => (select X (Bare F.adj p)).length) (g := fun _ => 14) (by
    intro p hp
    have bd := exterior_degree15 S X (spoke (List.mem_append_right A hp)) (deg p)
    have sub := select_mono (xs := X) (p := Bare F.adj p) (q := F.adj p) (fun _ b => b.1)
    change (select X (Bare F.adj p)).length ≤ (nbrs F.adj X p).length at sub
    omega)
  rw [total_const] at extra
  have count := total_cost_by_anchor (E := F.adj) F.symm S X
  change _ = _ + total (A ++ P) (fun s => (select X (Bare F.adj s)).length) at count
  rw [total_append] at count
  have internal : 2*C.linkEdges v ≤ total S (fun a => (nbrs F.adj S a).length) := link_le_host h.sub v
  have size : S.length = A.length + P.length := List.length_append
  change total X (cost F.adj S) + 2*C.linkEdges v + 7*A.length ≤ 28*S.length
  omega

private theorem ReducedCore16.pivot_bounds16 (h : ReducedCore16 F C) : PivotBounds16 F C := by
  intro v _ lo
  let S := F.anchors C v
  let X := F.exterior v
  have order := world_order h.sub v
  change (v :: (S ++ X)).length = n at order
  simp only [List.length_cons,List.length_append] at order
  have d : 9 ≤ S.length := lo
  have G : Neighborhood F.adj S X 15 := neighborhood_under_no_sixteen (E := F.adj) F.symm F.irr
    (fun e => h.four e) (world_nodup h.sub v) (fun _ hs => F.symm ((mem_anchors h.sub).mp hs)) h.bad
  have deficit := outsider_deficit16 G d (h.degree_bound v) (by
    intro x hx
    have outside := mem_exterior.mp hx
    obtain ⟨s,vs,xs⟩ := h.radius v x (Ne.symm outside.1) outside.2
    exact ⟨s,(mem_anchors h.sub).mpr vs,xs⟩)
  have costBound := incidence_cost16 h v (by omega) G
  change total X (cost F.adj S) + 2*C.linkEdges v + 7*(C.neighbors v).length ≤ 28*S.length at costBound
  have pay := total_le (xs := X) (f := fun _ => 4)
    (g := fun x => cost F.adj S x + (4 - cost F.adj S x)) (fun _ _ => by omega)
  rw [total_add,total_const] at pay
  change 2*C.linkEdges v + 7*(C.neighbors v).length + 4*(n-1-S.length) ≤ 28*S.length + allowance16 S.length
  omega

private theorem safe_sixteen_of_threshold_ge105 (order : 105 ≤ n) (threshold : RamseyThreshold n 16)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 16 :=
  safe_sixteen_of_pivot_bounds order threshold (fun _ _ h => h.pivot_bounds16) G four

end
end Erdos151Global.Graph
end

section
open Finset SimpleGraph
open Erdos151Global.Graph

private def fromSimple {n : Nat} (G : SimpleGraph (Fin n)) : Erdos151Global.Graph (Fin n) where
  adj := G.Adj
  symm := fun h => h.symm
  irr := fun _ h => G.irrefl h

private def toSimple {n : Nat} (F : Erdos151Global.Graph (Fin n)) : SimpleGraph (Fin n) where
  Adj := F.adj
  symm := ⟨fun _ _ h => F.symm h⟩
  loopless := ⟨F.irr⟩

private theorem threshold16 {n : Nat} (h : Erdos151.H n = 16) : RamseyThreshold n 16 := by
  classical
  intro F tf
  have three : (toSimple F).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact tf (a := a) (b := b) (c := c) ⟨ab,ac,bc⟩
  have hmem : Erdos151.H n ∈
      {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
      ⟨Fintype.card (Fin n), fun _ hk => let ⟨s, hs⟩ := hk (toSimple F) three; hs.2 ▸ s.card_le_univ⟩
  obtain ⟨I, hI⟩ := hmem (toSimple F) three
  refine ⟨I.toList, I.nodup_toList, by rw [Finset.length_toList, hI.2, h], ?_⟩
  intro a ha b hb ab
  have ne : a ≠ b := by rintro rfl; exact F.irr a ab
  exact hI.1 (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) ne ab

private theorem transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  classical
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  rw [Finset.card_compl, Fintype.card_fin]

private theorem bound_ge105 {n : ℕ} (order : 105 ≤ n) (h : Erdos151.H n = 16)
    (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) :
    cliqueTransversalNumber G ≤ n - 16 := by
  classical
  have f4 : (fromSimple G).FourFree := by
    intro s a b c sa sb sc ab ac bc
    have hcl : G.IsNClique 4 ({s, a, b, c} : Finset (Fin n)) := by
      have hsa : s ≠ a := sa.ne
      have hsb : s ≠ b := sb.ne
      have hsc : s ≠ c := sc.ne
      have hab : a ≠ b := ab.ne
      have hac : a ≠ c := ac.ne
      have hbc : b ≠ c := bc.ne
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact sa
        · exact sb
        · exact sc
        · exact sa.symm
        · exact absurd rfl hxy
        · exact ab
        · exact ac
        · exact sb.symm
        · exact ab.symm
        · exact absurd rfl hxy
        · exact bc
        · exact sc.symm
        · exact ac.symm
        · exact bc.symm
        · exact absurd rfl hxy
      · rw [card_insert_of_notMem (by simp [hsa, hsb, hsc]),
            card_insert_of_notMem (by simp [hab, hac]),
            card_pair hbc]
    exact four ({s, a, b, c} : Finset (Fin n)) hcl
  obtain ⟨L, nd, size, safe⟩ := safe_sixteen_of_threshold_ge105 order (threshold16 h) (fromSimple G) f4
  have htr := transversal_of_free (G := G) L.toFinset
    (fun a ha b hb c hc ⟨ab, ac, bc⟩ =>
      safe.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) ab ac bc)
    (fun a ha b hb ab => by
      obtain ⟨z, az, bz⟩ := safe.1 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) ab
      exact ⟨z, (show G.Adj a z from az).symm, (show G.Adj b z from bz).symm⟩)
  rwa [List.toFinset_card_of_nodup nd, size] at htr

end


namespace R316Witness

open Finset SimpleGraph
open scoped Classical

/-- Connection set mask in `ℤ/27ℤ × ℤ/3ℤ` encoded via `v = 3 * x + y`. -/
private def S_mask : ℕ := 0x9801023000a80202240

/-- Neighbor bitmasks of the 81-vertex Cayley graph on `ℤ/27ℤ × ℤ/3ℤ`. -/
private def rows : Array ℕ := #[
  0x9801023000a80202240, 0x1220200e000700404480, 0x24404015000c40801900,
  0x4c008118005401011200, 0x91010070003802022400, 0x1220200a800620400c800,
  0x600408c002a008089001, 0x8808038001c010112002, 0x110100540031020064004,
  0x100204600150040448009, 0x40401c000e0080890012, 0x80802a00188100320024,
  0x1023000a8020224004c, 0x200e000700404480091, 0x4015000c40801900122,
  0x8118005401011200260, 0x10070003802022400488, 0x200a800620400c800910,
  0x408c002a008089001300, 0x8038001c010112002440, 0x100540031020064004880,
  0x4600150040448009801, 0x1c000e0080890012202, 0x2a00188100320024404,
  0x23000a8020224004c008, 0xe000700404480091010, 0x15000c40801900122020,
  0x118005401011200260040, 0x70003802022400488080, 0xa800620400c800910100,
  0xc002a008089001300204, 0x18001c010112002440401, 0x140031020064004880802,
  0x150040448009801023, 0xe008089001220200e, 0x188100320024404015,
  0xa8020224004c008118, 0x700404480091010070, 0xc408019001220200a8,
  0x54010112002600408c0, 0x3802022400488080380, 0x620400c800910100540,
  0x2a008089001300204600, 0x1c010112002440401c00, 0x31020064004880802a00,
  0x150040448009801023000, 0xe008089001220200e000, 0x188100320024404015000,
  0x8020224004c008118005, 0x100404480091010070003, 0x408019001220200a8006,
  0x10112002600408c002a, 0x202240048808038001c, 0x400c800910100540031,
  0x8089001300204600150, 0x10112002440401c000e0, 0x20064004880802a00188,
  0x40448009801023000a80, 0x8089001220200e000700, 0x100320024404015000c40,
  0x224004c008118005401, 0x4480091010070003802, 0x19001220200a8006204,
  0x112002600408c002a008, 0x2240048808038001c010, 0xc800910100540031020,
  0x89001300204600150040, 0x112002440401c000e0080, 0x64004880802a00188100,
  0x48009801023000a80202, 0x9001220200e000700404, 0x120024404015000c40801,
  0x4004c008118005401011, 0x80091010070003802022, 0x1001220200a800620400c,
  0x2600408c002a008089, 0x48808038001c010112, 0x910100540031020064,
  0x1300204600150040448, 0x2440401c000e0080890, 0x4880802a00188100320
]

private def R (v : ℕ) : ℕ := rows[v]?.getD 0

private def t (i j : Fin 81) : Bool := (R i.val).testBit j.val

private def sub81 (a b : ℕ) : ℕ :=
  3 * ((a / 3 + 27 - b / 3) % 27) + (a % 3 + 3 - b % 3) % 3

private def add81 (a b : ℕ) : ℕ :=
  3 * ((a / 3 + b / 3) % 27) + (a % 3 + b % 3) % 3

private lemma sub81_lt (a b : ℕ) : sub81 a b < 81 := by
  unfold sub81; omega

private lemma add81_lt (a b : ℕ) : add81 a b < 81 := by
  unfold add81; omega

private lemma add81_sub81 (a d : ℕ) (ha : a < 81) (hd : d < 81) :
    add81 (sub81 a d) d = a := by
  unfold add81 sub81
  have h1 : (a / 3 + 27 - d / 3) % 27 < 27 := Nat.mod_lt _ (by omega)
  have h2 : (a % 3 + 3 - d % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hdiv : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) / 3 =
      (a / 3 + 27 - d / 3) % 27 := by omega
  have hmod : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) % 3 =
      (a % 3 + 3 - d % 3) % 3 := by omega
  rw [hdiv, hmod]
  have hx : ((a / 3 + 27 - d / 3) % 27 + d / 3) % 27 = a / 3 := by omega
  have hy : ((a % 3 + 3 - d % 3) % 3 + d % 3) % 3 = a % 3 := by omega
  rw [hx, hy]; omega

private lemma sub_mod_sub_mod (x y d m : ℕ) (hx : x < m) (hy : y < m) (hd : d < m) :
    ((x + m - d) % m + m - (y + m - d) % m) % m = (x + m - y) % m := by
  by_cases hxd : d ≤ x <;> by_cases hyd : d ≤ y
  · have h1 : (x + m - d) % m = x - d := by rw [show x + m - d = (x - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (y + m - d) % m = y - d := by rw [show y + m - d = (y - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; congr 1; omega
  · have h1 : (x + m - d) % m = x - d := by rw [show x + m - d = (x - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    rw [show x - d + m - (y + m - d) = x - y by omega]
    rw [show x + m - y = (x - y) + m by omega, Nat.add_mod_right]
  · have h1 : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
    have h2 : (y + m - d) % m = y - d := by rw [show y + m - d = (y - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    rw [show x + m - d + m - (y - d) = (x + m - y) + m by omega, Nat.add_mod_right]
  · have h1 : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
    have h2 : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; congr 1; omega

private lemma sub81_sub81 (a b d : ℕ) (ha : a < 81) (hb : b < 81) (hd : d < 81) :
    sub81 (sub81 a d) (sub81 b d) = sub81 a b := by
  unfold sub81
  have ha1 : (a / 3 + 27 - d / 3) % 27 < 27 := Nat.mod_lt _ (by omega)
  have ha2 : (a % 3 + 3 - d % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb1 : (b / 3 + 27 - d / 3) % 27 < 27 := Nat.mod_lt _ (by omega)
  have hb2 : (b % 3 + 3 - d % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hda : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) / 3 =
      (a / 3 + 27 - d / 3) % 27 := by omega
  have hma : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) % 3 =
      (a % 3 + 3 - d % 3) % 3 := by omega
  have hdb : (3 * ((b / 3 + 27 - d / 3) % 27) + (b % 3 + 3 - d % 3) % 3) / 3 =
      (b / 3 + 27 - d / 3) % 27 := by omega
  have hmb : (3 * ((b / 3 + 27 - d / 3) % 27) + (b % 3 + 3 - d % 3) % 3) % 3 =
      (b % 3 + 3 - d % 3) % 3 := by omega
  rw [hda, hma, hdb, hmb,
      sub_mod_sub_mod (a / 3) (b / 3) (d / 3) 27 (by omega) (by omega) (by omega),
      sub_mod_sub_mod (a % 3) (b % 3) (d % 3) 3 (by omega) (by omega) (by omega)]

private lemma sub81_self (a : ℕ) (_ha : a < 81) : sub81 a a = 0 := by
  unfold sub81; omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t_eq_cayley : ∀ a b : Fin 81, t a b = S_mask.testBit (sub81 a.val b.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t_symm : ∀ a b : Fin 81, t a b = t b a := by decide +kernel

private lemma t_irrefl : ∀ a : Fin 81, t a a = false := by decide +kernel

private def G : SimpleGraph (Fin 81) where
  Adj i j := t i j = true
  symm := ⟨fun i j h => by simpa [t_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t_irrefl i] at h⟩

private lemma R_adj (a b : Fin 81) : (R a.val).testBit b.val = t a b := rfl

private def shift (d : Fin 81) (x : Fin 81) : Fin 81 := ⟨sub81 x.val d.val, sub81_lt _ _⟩

private lemma shift_inj (d : Fin 81) : Function.Injective (shift d) := by
  intro x y h
  have hv : sub81 x.val d.val = sub81 y.val d.val := congrArg Fin.val h
  have := congrArg (fun z => add81 z d.val) hv
  rw [add81_sub81 x.val d.val x.isLt d.isLt, add81_sub81 y.val d.val y.isLt d.isLt] at this
  exact Fin.ext this

private lemma shift_adj (d a b : Fin 81) : t (shift d a) (shift d b) = t a b := by
  rw [t_eq_cayley, t_eq_cayley]
  simp only [shift, sub81_sub81 a.val b.val d.val a.isLt b.isLt d.isLt]

private lemma edge_zero_disjoint : ∀ b : Fin 81, t 0 b = true → (R 0 &&& R b.val) = 0 := by
  decide +kernel

private lemma triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let b' := shift a b
  let c' := shift a c
  have h0b : t 0 b' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub81_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hab
  have h0c : t 0 c' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub81_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hac
  have hbc' : t b' c' = true := by rw [shift_adj]; exact hbc
  have hz := congrArg (fun m : ℕ => m.testBit c'.val) (edge_zero_disjoint b' h0b)
  change (R 0).testBit c'.val = true at h0c
  change (R b'.val).testBit c'.val = true at hbc'
  simp [Nat.testBit_and, h0c, hbc'] at hz

/-- Order-6 stabilizer `H ≤ Aut(ℤ/27ℤ × ℤ/3ℤ)` preserving `S_mask`. -/
private def stabVal (k : Fin 6) (x : ℕ) : ℕ :=
  let a := x / 3
  let b := x % 3
  match k.val with
  | 0 => 3 * (a % 27) + b % 3
  | 1 => 3 * ((8 * a + 18 * b) % 27) + (2 * b) % 3
  | 2 => 3 * ((10 * a + 18 * b) % 27) + b % 3
  | 3 => 3 * ((17 * a + 9 * b) % 27) + (2 * b) % 3
  | 4 => 3 * ((19 * a + 9 * b) % 27) + b % 3
  | _ => 3 * ((26 * a) % 27) + (2 * b) % 3

private lemma stabVal_lt (k : Fin 6) (x : ℕ) : stabVal k x < 81 := by
  fin_cases k <;> simp only [stabVal] <;> omega

private def stab (k : Fin 6) (x : Fin 81) : Fin 81 := ⟨stabVal k x.val, stabVal_lt k x.val⟩

private def stabInvIdx (k : Fin 6) : Fin 6 :=
  match k.val with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | _ => 5

private lemma stab_left_inv : ∀ k : Fin 6, ∀ x : Fin 81, stab (stabInvIdx k) (stab k x) = x := by
  decide +kernel

private lemma stab_inj (k : Fin 6) : Function.Injective (stab k) := by
  intro x y h
  have := congrArg (stab (stabInvIdx k)) h
  simpa [stab_left_inv] using this

private lemma stab_S_inv : ∀ k : Fin 6, ∀ x : Fin 81,
    S_mask.testBit (stab k x).val = S_mask.testBit x.val := by
  decide +kernel

private lemma linear_sub_mod27 (u c a1 b1 a2 b2 : ℕ) (ha1 : a1 < 27) (hb1 : b1 < 27)
    (ha2 : a2 < 3) (hb2 : b2 < 3) :
    ((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27) % 27 =
      (u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3)) % 27 := by
  have hB : (u * b1 + 9 * c * b2) % 27 < 27 := Nat.mod_lt _ (by omega)
  have h1 : (((u * a1 + 9 * c * a2 : ℕ) % 27 : ℕ) : ℤ) ≡ (u : ℤ) * a1 + 9 * c * a2 [ZMOD 27] := by
    rw [Int.natCast_emod]; push_cast; exact Int.mod_modEq _ _
  have h2 : (((u * b1 + 9 * c * b2 : ℕ) % 27 : ℕ) : ℤ) ≡ (u : ℤ) * b1 + 9 * c * b2 [ZMOD 27] := by
    rw [Int.natCast_emod]; push_cast; exact Int.mod_modEq _ _
  have h3 : (27 : ℤ) ≡ 0 [ZMOD 27] := by decide
  have hlhs : ((((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ)) ≡
      (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) [ZMOD 27] := by
    have hcast : (((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ) =
        (((u * a1 + 9 * c * a2) % 27 : ℕ) : ℤ) + 27 - (((u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hsub := (h1.add h3).sub h2
    have hring : ((u : ℤ) * a1 + 9 * c * a2 + 0 - ((u : ℤ) * b1 + 9 * c * b2)) =
        (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) := by ring
    rwa [hring] at hsub
  have hr1 : ((((a1 + 27 - b1 : ℕ) % 27 : ℕ) : ℤ)) ≡ (a1 : ℤ) - b1 [ZMOD 27] := by
    rw [Int.natCast_emod]
    have hcast : ((a1 + 27 - b1 : ℕ) : ℤ) = (a1 : ℤ) - b1 + 27 := by omega
    rw [hcast]
    exact (Int.mod_modEq _ _).trans (by simp [Int.ModEq])
  have hr2 : (9 : ℤ) * ((((a2 + 3 - b2 : ℕ) % 3 : ℕ) : ℤ)) ≡ 9 * ((a2 : ℤ) - b2) [ZMOD 27] := by
    have hmod : ((((a2 + 3 - b2 : ℕ) % 3 : ℕ) : ℤ)) ≡ (a2 : ℤ) - b2 [ZMOD 3] := by
      rw [Int.natCast_emod]
      have hcast : ((a2 + 3 - b2 : ℕ) : ℤ) = (a2 : ℤ) - b2 + 3 := by omega
      rw [hcast]
      have h3' : (3 : ℤ) ≡ 0 [ZMOD 3] := by decide
      exact (Int.mod_modEq _ _).trans (by simp [Int.ModEq])
    rw [Int.modEq_iff_dvd] at hmod ⊢
    obtain ⟨q, hq⟩ := hmod
    exact ⟨q, by linarith⟩
  have hrhs : (((u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3) : ℕ) : ℤ)) ≡
      (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) [ZMOD 27] := by
    have hm1 := (Int.ModEq.refl (u : ℤ)).mul hr1
    have hm2 := (Int.ModEq.refl (c : ℤ)).mul hr2
    have hadd := hm1.add hm2
    have hcast1 : (((u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3) : ℕ) : ℤ)) =
        (u : ℤ) * (((a1 + 27 - b1) % 27 : ℕ) : ℤ) + (c : ℤ) * (9 * (((a2 + 3 - b2) % 3 : ℕ) : ℤ)) := by
      push_cast; ring
    have hcast2 : (u : ℤ) * ((a1 : ℤ) - b1) + (c : ℤ) * (9 * ((a2 : ℤ) - b2)) =
        (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) := by ring
    rwa [← hcast1, hcast2] at hadd
  have heq : ((((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ)) % 27 =
      (((u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3) : ℕ) : ℤ)) % 27 :=
    hlhs.trans hrhs.symm
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using heq)

private lemma linear_sub_mod3 (a2 b2 : ℕ) (ha2 : a2 < 3) (hb2 : b2 < 3) :
    ((2 * a2) % 3 + 3 - (2 * b2) % 3) % 3 = (2 * ((a2 + 3 - b2) % 3)) % 3 := by
  omega

private lemma stab_sub81 (k : Fin 6) (a b : Fin 81) :
    sub81 (stab k a).val (stab k b).val = (stab k ⟨sub81 a.val b.val, sub81_lt _ _⟩).val := by
  have ha := a.isLt
  have hb := b.isLt
  have hdiv3 : ∀ x y : ℕ, y < 3 → (3 * x + y) / 3 = x := fun x y hy => by omega
  have hmod3 : ∀ x y : ℕ, y < 3 → (3 * x + y) % 3 = y := fun x y hy => by omega
  fin_cases k <;>
    simp only [stab, stabVal, sub81, hdiv3 _ _ (Nat.mod_lt _ (by omega)),
      hmod3 _ _ (Nat.mod_lt _ (by omega))]
  · rw [show a.val / 3 % 27 = a.val / 3 by omega, show b.val / 3 % 27 = b.val / 3 by omega,
        show a.val % 3 % 3 = a.val % 3 by omega, show b.val % 3 % 3 = b.val % 3 by omega,
        Nat.mod_mod, Nat.mod_mod]
  · rw [show 18 * (a.val % 3) = 9 * 2 * (a.val % 3) by ring,
        show 18 * (b.val % 3) = 9 * 2 * (b.val % 3) by ring,
        show 18 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 2 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 8 2 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        linear_sub_mod3 _ _ (by omega) (by omega)]
  · rw [show 18 * (a.val % 3) = 9 * 2 * (a.val % 3) by ring,
        show 18 * (b.val % 3) = 9 * 2 * (b.val % 3) by ring,
        show 18 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 2 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 10 2 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        show a.val % 3 % 3 = a.val % 3 by omega, show b.val % 3 % 3 = b.val % 3 by omega, Nat.mod_mod]
  · rw [show 9 * (a.val % 3) = 9 * 1 * (a.val % 3) by ring,
        show 9 * (b.val % 3) = 9 * 1 * (b.val % 3) by ring,
        show 9 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 1 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 17 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        linear_sub_mod3 _ _ (by omega) (by omega)]
  · rw [show 9 * (a.val % 3) = 9 * 1 * (a.val % 3) by ring,
        show 9 * (b.val % 3) = 9 * 1 * (b.val % 3) by ring,
        show 9 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 1 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 19 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        show a.val % 3 % 3 = a.val % 3 by omega, show b.val % 3 % 3 = b.val % 3 by omega, Nat.mod_mod]
  · have h26 := linear_sub_mod27 26 0 (a.val / 3) (b.val / 3) (a.val % 3) (b.val % 3)
      (by omega) (by omega) (by omega) (by omega)
    simp only [mul_zero, zero_mul, add_zero] at h26
    rw [h26, linear_sub_mod3 _ _ (by omega) (by omega)]

private lemma stab_adj (k : Fin 6) (a b : Fin 81) : t (stab k a) (stab k b) = t a b := by
  rw [t_eq_cayley, t_eq_cayley, stab_sub81]
  exact stab_S_inv k ⟨sub81 a.val b.val, sub81_lt _ _⟩

/-! ### Pure-kernel certificate verifier for independent set upper bounds -/

private def P (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 81), (∀ x ∈ s, m.testBit x.val = true) →
    G.IsIndepSet (s : Set (Fin 81)) → s.card < k

private def clrBit (m v : ℕ) : ℕ := m ^^^ (m &&& 2 ^ v)

private def clrv (m v : ℕ) : ℕ :=
  let m' := clrBit m v
  m' ^^^ (m' &&& R v)

private def removePair (m a b : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b))

private def removeFive (m a b c d e : ℕ) : ℕ :=
  m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d ||| 2 ^ e))

private lemma tb_clrBit {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (clrBit m v).testBit x = true := by
  simp [clrBit, Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_of_ne hx.symm]

private lemma tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

private lemma mem_clrv {m v x : ℕ} (hm : m.testBit x = true) (hv : x ≠ v)
    (hn : (R v).testBit x = false) : (clrv m v).testBit x = true :=
  tb_clear (tb_clrBit hm hv) hn

private lemma card_le_erase_add_one {s : Finset (Fin 81)} {a : Fin 81} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma erase_val (s : Finset (Fin 81)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 81
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

private lemma not_adj_bit {s : Finset (Fin 81)} (hs : G.IsIndepSet (s : Set (Fin 81)))
    {x y : Fin 81} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    (R x.val).testBit y.val = false :=
  Bool.eq_false_iff.mpr (hs hx hy hne)

private lemma pair_erase (s : Finset (Fin 81)) (a b : ℕ) (hind : G.IsIndepSet (s : Set (Fin 81)))
    (hab : (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    have hya : y.val ≠ a := fun h => hyx (Fin.ext (h.trans hxa.symm))
    refine ⟨hya, fun hyb => ?_⟩
    have hadj : G.Adj x y := by show t x y = true; rw [← R_adj, hxa, hyb]; exact hab
    exact hind hx hys (G.ne_of_adj hadj) hadj
  · push Not at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

/-- Any independent set meets a 5-cycle `a-b-c-d-e-a` in at most 2 vertices. -/
private lemma c5_erase (s : Finset (Fin 81)) (a b c d e : ℕ)
    (hind : G.IsIndepSet (s : Set (Fin 81)))
    (hab : (R a).testBit b = true) (hbc : (R b).testBit c = true)
    (hcd : (R c).testBit d = true) (hde : (R d).testBit e = true)
    (hea : (R e).testBit a = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 2 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d ∧ x.val ≠ e := by
  by_cases ha : ∃ u ∈ s, u.val = a
  · obtain ⟨u, hu, hua⟩ := ha
    have hne_b : ∀ x ∈ s.erase u, x.val ≠ b := by
      intro x hx hxb
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hadj : G.Adj u x := by show t u x = true; rw [← R_adj, hua, hxb]; exact hab
      exact hind hu hxs (G.ne_of_adj hadj) hadj
    have hne_e : ∀ x ∈ s.erase u, x.val ≠ e := by
      intro x hx hxe
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hadj : G.Adj x u := by show t x u = true; rw [← R_adj, hxe, hua]; exact hea
      exact hind hxs hu (G.ne_of_adj hadj) hadj
    obtain ⟨s', hs'sub, hs'card, hs'av⟩ :=
      pair_erase (s.erase u) c d (hind.mono (coe_subset.mpr (erase_subset _ _))) hcd
    refine ⟨s', hs'sub.trans (erase_subset _ _), ?_, fun x hx => ?_⟩
    · have := card_le_erase_add_one (s := s) (a := u); omega
    · have hxu := hs'sub hx
      have hxa : x.val ≠ a := fun h => (mem_erase.mp hxu).1 (Fin.ext (h.trans hua.symm))
      exact ⟨hxa, hne_b x hxu, (hs'av x hx).1, (hs'av x hx).2, hne_e x hxu⟩
  · push Not at ha
    obtain ⟨s1, hs1sub, hs1card, hs1av⟩ := pair_erase s b c hind hbc
    obtain ⟨s2, hs2sub, hs2card, hs2av⟩ :=
      pair_erase s1 d e (hind.mono (coe_subset.mpr hs1sub)) hde
    refine ⟨s2, hs2sub.trans hs1sub, by omega, fun x hx => ?_⟩
    have hx1 := hs2sub hx
    exact ⟨ha x (hs1sub hx1), (hs1av x hx1).1, (hs1av x hx1).2, (hs2av x hx).1, (hs2av x hx).2⟩

private lemma P_branch (m v k : ℕ) (h1 : P (clrv m v) k) (h2 : P (clrBit m v) (k + 1)) :
    P m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun h => hxa (Fin.ext (h.trans hav.symm))
      exact mem_clrv (hs x hxs) hne (hav ▸ not_adj_bit hind ha hxs hxa.symm)
    have := h1 _ hsub (hind.mono (coe_subset.mpr (erase_subset _ _)))
    have := card_erase_add_one ha
    omega
  · push Not at hvs
    exact h2 s (fun x hx => tb_clrBit (hs x hx) (hvs x hx)) hind

private def neighborsWithinB (m v a b : ℕ) : Bool :=
  let row := m &&& R v
  row == (row &&& (2 ^ a ||| 2 ^ b))

private lemma neighbor_mem {m v a b x : ℕ} (h : neighborsWithinB m v a b = true)
    (hm : m.testBit x = true) (hx : (R v).testBit x = true) : x = a ∨ x = b := by
  simp only [neighborsWithinB, beq_iff_eq] at h
  have hb := congrArg (fun y : ℕ => y.testBit x) h
  by_contra! hn
  simp [Nat.testBit_and, Nat.testBit_or, hm, hx,
    Nat.testBit_two_pow_of_ne hn.1.symm, Nat.testBit_two_pow_of_ne hn.2.symm] at hb

private lemma P_leaf (m v a k : ℕ) (hn : neighborsWithinB m v a a = true)
    (hi : P (clrv m v) k) : P m (k + 1) := by
  intro s hs hInd
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun he => hxu (Fin.ext (he.trans huv.symm))
      exact mem_clrv (hs x hxs) hne (huv ▸ not_adj_bit hInd hu hxs hxu.symm)
    have := hi _ hmem (hInd.mono (coe_subset.mpr (erase_subset _ _)))
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      all_goals exact hav x hx h
    have := hi _ hmem (hInd.mono (coe_subset.mpr hsub)); omega

private lemma P_fold_single (m v a b k : ℕ) (hn : neighborsWithinB m v a b = true)
    (hi : P (clrv m v) (k + 1)) (s : Finset (Fin 81))
    (hs : ∀ x ∈ s, m.testBit x.val = true) (hInd : G.IsIndepSet (s : Set (Fin 81)))
    (hkeep : ∀ x ∈ s, x.val ≠ b) : s.card < k + 2 := by
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun he => hxu (Fin.ext (he.trans huv.symm))
      exact mem_clrv (hs x hxs) hne (huv ▸ not_adj_bit hInd hu hxs hxu.symm)
    have := hi _ hmem (hInd.mono (coe_subset.mpr (erase_subset _ _)))
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact hav x hx h
      · exact hkeep x (hsub hx) h
    have := hi _ hmem (hInd.mono (coe_subset.mpr hsub)); omega

private lemma P_fold (m v a b k : ℕ) (hn : neighborsWithinB m v a b = true)
    (hi : P (clrv m v) (k + 1)) (hb : P (clrv (clrv m a) b) k) : P m (k + 2) := by
  intro s hs hInd
  by_cases ha : ∃ u ∈ s, u.val = a
  · by_cases hb' : ∃ w ∈ s, w.val = b
    · obtain ⟨u, hu, hua⟩ := ha
      obtain ⟨w, hw, hwb⟩ := hb'
      let rem := (s.erase u).erase w
      have hmem : ∀ x ∈ rem, (clrv (clrv m a) b).testBit x.val = true := by
        intro x hx
        obtain ⟨hxw, hx'⟩ := mem_erase.mp hx
        obtain ⟨hxu, hxs⟩ := mem_erase.mp hx'
        have hxa : x.val ≠ a := fun he => hxu (Fin.ext (he.trans hua.symm))
        have hxb : x.val ≠ b := fun he => hxw (Fin.ext (he.trans hwb.symm))
        exact mem_clrv (mem_clrv (hs x hxs) hxa (hua ▸ not_adj_bit hInd hu hxs hxu.symm))
          hxb (hwb ▸ not_adj_bit hInd hw hxs hxw.symm)
      have hsmall := hb _ hmem (hInd.mono (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _))))
      have hcu := card_le_erase_add_one (s := s) (a := u)
      have hcw : (s.erase u).card ≤ rem.card + 1 := card_le_erase_add_one (s := s.erase u) (a := w)
      omega
    · exact P_fold_single m v a b k hn hi s hs hInd (by simpa using hb')
  · have hsym : neighborsWithinB m v b a = true := by
      simpa [neighborsWithinB, Nat.or_comm] using hn
    exact P_fold_single m v b a k hsym hi s hs hInd (by simpa using ha)

private def top (m : ℕ) : ℕ :=
  let (a, m) := if m >>> 64 = 0 then (0, m) else (64, m >>> 64)
  let (b, m) := if m >>> 32 = 0 then (a, m) else (a + 32, m >>> 32)
  let (c, m) := if m >>> 16 = 0 then (b, m) else (b + 16, m >>> 16)
  let (d, m) := if m >>> 8 = 0 then (c, m) else (c + 8, m >>> 8)
  let (e, m) := if m >>> 4 = 0 then (d, m) else (d + 4, m >>> 4)
  let (f, m) := if m >>> 2 = 0 then (e, m) else (e + 2, m >>> 2)
  if m >>> 1 = 0 then f else f + 1

private def smallMask : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => if m = 0 then true else smallMask k (clrBit m (top m))

private lemma smallMask_sound (k m : ℕ) (h : smallMask k m = true) : P m k := by
  induction k generalizing m with
  | zero => simp [smallMask] at h
  | succ k ih =>
    intro s hs hInd
    by_cases hzero : m = 0
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa [hzero] using hs x hx)
      simp [he]
    · have ht : smallMask k (clrBit m (top m)) = true := by simpa [smallMask, hzero] using h
      obtain ⟨s', hsub, hcard, hav⟩ := erase_val s (top m)
      have hm : ∀ x ∈ s', (clrBit m (top m)).testBit x.val = true := fun x hx =>
        tb_clrBit (hs x (hsub hx)) (hav x hx)
      have := ih _ ht s' hm (hInd.mono (coe_subset.mpr hsub)); omega

private def checkEdges : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], m, k => smallMask k m
  | (a, b) :: rest, m, k =>
    match k with
    | 0 => false
    | k' + 1 => (R a).testBit b && checkEdges rest (removePair m a b) k'

private lemma checkEdges_sound (es : List (ℕ × ℕ)) :
    ∀ m k, checkEdges es m k = true → P m k := by
  induction es with
  | nil => intro m k h; exact smallMask_sound k m h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro m k h
    cases k with
    | zero => simp [checkEdges] at h
    | succ k' =>
      simp only [checkEdges, Bool.and_eq_true] at h
      obtain ⟨hab, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s a b hind hab
      have hm : ∀ x ∈ s', (removePair m a b).testBit x.val = true := by
        intro x hx
        obtain ⟨ha, hb⟩ := hav x hx
        simp [removePair, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm]
      have := ih _ _ hrest s' hm (hind.mono (coe_subset.mpr hsub)); omega

private def checkCover : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], es, m, k => checkEdges es m k
  | (a, b, c, d, e) :: rest, es, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      (R a).testBit b && (R b).testBit c && (R c).testBit d &&
      (R d).testBit e && (R e).testBit a &&
      checkCover rest es (removeFive m a b c d e) k'

private lemma checkCover_sound (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkCover cs es m k = true → P m k := by
  induction cs with
  | nil => exact checkEdges_sound es
  | cons q rest ih =>
    rcases q with ⟨a, b, c, d, e⟩
    intro m k h
    match k with
    | 0 | 1 => simp [checkCover] at h
    | k' + 2 =>
      simp only [checkCover, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hea⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := c5_erase s a b c d e hind hab hbc hcd hde hea
      have hm : ∀ x ∈ s', (removeFive m a b c d e).testBit x.val = true := by
        intro x hx
        obtain ⟨ha, hb, hc, hd, he⟩ := hav x hx
        simp [removeFive, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm, hd.symm, he.symm]
      have := ih _ _ hrest s' hm (hind.mono (coe_subset.mpr hsub)); omega

private inductive Cert where
  | S
  | C (c5s : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (edges : List (ℕ × ℕ))
  | L (v a : ℕ) (next : Cert)
  | F (v a b : ℕ) (take both : Cert)
  | B (v : ℕ) (take skip : Cert)

private def checkCert : Cert → ℕ → ℕ → Bool
  | .S, m, k => smallMask k m
  | .C cs es, m, k => checkCover cs es m k
  | .L v a next, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB m v a a && checkCert next (clrv m v) k'
  | .F v a b take both, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      neighborsWithinB m v a b &&
      checkCert take (clrv m v) (k' + 1) &&
      checkCert both (clrv (clrv m a) b) k'
  | .B v take skip, m, k =>
    match k with
    | 0 => false
    | k' + 1 => checkCert take (clrv m v) k' && checkCert skip (clrBit m v) (k' + 1)

private lemma checkCert_sound (c : Cert) : ∀ m k, checkCert c m k = true → P m k := by
  induction c with
  | S => intro m k h; exact smallMask_sound k m h
  | C cs es => intro m k h; exact checkCover_sound cs es m k h
  | L v a next ih =>
    intro m k h
    cases k with
    | zero => simp [checkCert] at h
    | succ k' =>
      simp only [checkCert, Bool.and_eq_true] at h
      exact P_leaf m v a k' h.1 (ih _ _ h.2)
  | F v a b take both ih1 ih2 =>
    intro m k h
    match k with
    | 0 | 1 => simp [checkCert] at h
    | k' + 2 =>
      simp only [checkCert, Bool.and_eq_true] at h
      exact P_fold m v a b k' h.1.1 (ih1 _ _ h.1.2) (ih2 _ _ h.2)
  | B v take skip ih1 ih2 =>
    intro m k h
    cases k with
    | zero => simp [checkCert] at h
    | succ k' =>
      simp only [checkCert, Bool.and_eq_true] at h
      exact P_branch m v k' (ih1 _ _ h.1) (ih2 _ _ h.2)

/-! ### Orbit-branching reduction using the order-6 stabilizer `H` -/

private def maskStabInv (m : ℕ) : Bool :=
  (List.finRange 6).all fun k =>
    (List.finRange 81).all fun x => m.testBit (stab k x).val == m.testBit x.val

private def orbitOK (orbMask rep : ℕ) : Bool :=
  (List.finRange 81).all fun x =>
    !(orbMask.testBit x.val) || (List.finRange 6).any fun k => (stab k x).val == rep

private lemma P_orbit (m orbMask rep k : ℕ)
    (hinv : maskStabInv m = true)
    (horb : orbitOK orbMask rep = true)
    (hTake : P (clrv m rep) k)
    (hSkip : P (m ^^^ (m &&& orbMask)) (k + 1)) : P m (k + 1) := by
  intro s hs hind
  by_cases hhit : ∃ w ∈ s, orbMask.testBit w.val = true
  · obtain ⟨w, hw, hwb⟩ := hhit
    simp only [orbitOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      beq_iff_eq] at horb
    have hwx := horb w (List.mem_finRange w)
    rcases hwx with hfalse | ⟨g, _, hgw⟩
    · rw [hwb] at hfalse; contradiction
    let s' : Finset (Fin 81) := s.image (stab g)
    have hcard_eq : s'.card = s.card := Finset.card_image_of_injective s (stab_inj g)
    have hind' : G.IsIndepSet (s' : Set (Fin 81)) := by
      intro x hx y hy hxy hadj
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hne0 : x0 ≠ y0 := fun h => hxy (congrArg (stab g) h)
      have hadj0 : G.Adj x0 y0 := by
        show t x0 y0 = true; rw [← stab_adj g]; exact hadj
      exact hind hx0 hy0 hne0 hadj0
    have hs'm : ∀ x ∈ s', m.testBit x.val = true := by
      intro x hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      simp only [maskStabInv, List.all_eq_true, beq_iff_eq] at hinv
      rw [hinv g (List.mem_finRange g) x0 (List.mem_finRange x0)]
      exact hs x0 hx0
    have hgw_mem : stab g w ∈ s' := Finset.mem_image_of_mem (stab g) hw
    have hsub : ∀ x ∈ s'.erase (stab g w), (clrv m rep).testBit x.val = true := by
      intro x hx
      obtain ⟨hxw, hxs'⟩ := mem_erase.mp hx
      have hne : x.val ≠ rep := fun h => hxw (Fin.ext (h.trans hgw.symm))
      exact mem_clrv (hs'm x hxs') hne (hgw ▸ not_adj_bit hind' hgw_mem hxs' hxw.symm)
    have hlt := hTake _ hsub (hind'.mono (coe_subset.mpr (erase_subset _ _)))
    have hce := card_erase_add_one hgw_mem
    omega
  · push Not at hhit
    have hsub : ∀ x ∈ s, (m ^^^ (m &&& orbMask)).testBit x.val = true := by
      intro x hx
      have hfalse : orbMask.testBit x.val = false := Bool.eq_false_iff.mpr (hhit x hx)
      exact tb_clear (hs x hx) hfalse
    exact hSkip s hsub hind

/-! ### Checked certificate subtrees and orbit spine -/

private def c0 : Cert := (.C [(12,18,8,17,45),(15,36,4,54,63)] [(26,58),(27,40),(44,76),(67,80)])
private theorem h0 : checkCert c0 0x1102cc44035900c469110 15 = true := by decide +kernel

private def c1 : Cert := (.C [] [(4,36),(8,18),(12,61),(15,50),(17,63),(22,54),(23,69),(26,58),(27,62),(34,66),(42,77),(44,76),(45,80)])
private theorem h1 : checkCert c1 0x13024e44434140cc69110 14 = true := by decide +kernel

private theorem spine_6_inv : maskStabInv 0x1302ce44435940cc69190 = true := by decide +kernel
private theorem spine_6_orb : orbitOK 0x20002004000400800080 7 = true := by decide +kernel
private theorem spine_6 : P 0x1302ce44435940cc69190 15 :=
  P_orbit 0x1302ce44435940cc69190 0x20002004000400800080 7 14 spine_6_inv spine_6_orb
    (checkCert_sound c1 0x13024e44434140cc69110 14 h1)
    (checkCert_sound c0 0x1102cc44035900c469110 15 h0)

private def c2 : Cert := (.L 22 54 (.L 62 27 (.F 4 36 76 (.L 26 58 (.F 23 69 73 (.F 38 7 66 (.F 42 63 77 (.C [(15,46,40,19,50),(8,18,12,45,80)] [(65,34)]) (.L 50 19 (.C [(40,8,18,67,34)] [(65,12),(45,80)]))) (.C [(42,63,15,46,77)] [(8,80),(12,65),(19,50)])) (.C [(8,18,12,45,80)] [(7,38),(50,15),(46,77),(65,34)]))) (.C [(7,38,66,34,40)] [(18,12),(19,50),(23,73),(46,77)]))))
private theorem h2 : checkCert c2 0x1322ec44465540ccc9190 14 = true := by decide +kernel

private theorem spine_5_inv : maskStabInv 0x1322ee44475d40cce9990 = true := by decide +kernel
private theorem spine_5_orb : orbitOK 0x2020000404000080800 11 = true := by decide +kernel
private theorem spine_5 : P 0x1322ee44475d40cce9990 15 :=
  P_orbit 0x1322ee44475d40cce9990 0x2020000404000080800 11 14 spine_5_inv spine_5_orb
    (checkCert_sound c2 0x1322ec44465540ccc9190 14 h2)
    spine_6

private def c3 : Cert := (.B 67 (.C [(41,50,15,63,69),(11,39,45,12,43),(22,16,66,38,70)] [(27,40),(65,44),(68,77)]) (.F 73 40 41 (.F 80 27 45 (.L 58 26 (.B 17 (.C [(7,16,22,70,39),(15,36,69,19,68),(18,12,43,34,66)] [(54,44)]) (.F 77 44 68 (.F 19 50 69 (.F 15 36 63 (.F 4 54 76 (.B 12 (.C [(22,16,7,38,70)] [(11,39),(34,66)]) (.C [(18,39,7,16,66),(11,43,22,70,61)] [(34,65)])) (.C [(7,38,66,18,39)] [(11,61),(12,65)])) (.B 12 (.C [(22,16,7,38,70)] [(11,39),(34,66)]) (.C [(18,39,7,16,66),(11,43,22,70,61)] [(34,65)]))) (.F 4 54 76 (.B 12 (.C [(22,16,7,38,70)] [(11,39),(34,66)]) (.C [(18,39,7,16,66),(11,43,22,70,61)] [(34,65)])) (.C [(7,38,66,18,39)] [(11,61),(12,65)]))) (.C [(7,16,22,70,39),(18,12,43,34,66)] [(4,36),(63,69)])))) (.C [(7,16,22,70,38),(34,43,11,44,65),(50,15,63,69,19)] [(68,77)])) (.L 80 45 (.L 58 26 (.C [(36,4,17,63,15),(54,22,16,65,44),(11,39,18,12,43)] [(66,38),(68,77),(70,76)])))))
private theorem h3 : checkCert c3 0x1327ea4443bd40c4f9890 14 = true := by decide +kernel

private theorem spine_4_inv : maskStabInv 0x1327ee4447fd40ccfd990 = true := by decide +kernel
private theorem spine_4_orb : orbitOK 0x5000000a0000014000 14 = true := by decide +kernel
private theorem spine_4 : P 0x1327ee4447fd40ccfd990 15 :=
  P_orbit 0x1327ee4447fd40ccfd990 0x5000000a0000014000 14 14 spine_4_inv spine_4_orb
    (checkCert_sound c3 0x1327ea4443bd40c4f9890 14 h3)
    spine_5

private def c4 : Cert := (.L 22 54 (.B 17 (.C [(36,15,46,37,69),(7,20,14,74,39),(18,12,47,34,66)] [(44,76),(61,40),(62,68),(64,73)]) (.B 67 (.C [(27,40,8,14,62),(63,15,50,37,69),(11,20,26,74,39),(45,12,47,38,66)] [(64,77),(44,65)]) (.F 73 40 64 (.B 68 (.L 14 46 (.L 50 44 (.C [(7,38,66,18,39),(26,36,69,63,76)] [(11,61),(27,80),(34,65),(12,45)]))) (.F 62 14 27 (.F 77 44 46 (.F 37 50 69 (.F 15 36 63 (.B 12 (.C [(8,76,26,20,80)] [(11,39),(7,38),(34,66)]) (.F 61 11 74 (.L 65 34 (.B 20 (.C [(8,18,39,45,76)] [(38,47)]) (.C [(7,38,66,18,39),(8,76,26,47,80)] []))) (.C [(8,18,66,45,76)] [(7,38),(34,47)]))) (.C [(7,20,80,47,38),(11,39,18,12,61)] [(66,34),(65,74)])) (.B 12 (.C [(8,76,26,20,80)] [(11,39),(7,38),(34,66)]) (.F 61 11 74 (.L 65 34 (.B 20 (.C [(8,18,39,45,76)] [(38,47)]) (.C [(7,38,66,18,39),(8,76,26,47,80)] []))) (.C [(8,18,66,45,76)] [(7,38),(34,47)])))) (.C [(7,20,26,74,39),(34,47,12,18,66)] [(63,69),(8,36),(45,80)])) (.C [(7,38,44,11,39),(15,50,37,69,63),(34,65,12,45,66)] []))) (.C [(63,69,36,26,76),(11,20,66,18,39),(38,44,65,12,47)] [(45,80),(50,37),(62,68)])))))
private theorem h4 : checkCert c4 0x1363fe044f1f40c56d980 14 = true := by decide +kernel

private theorem spine_3_inv : maskStabInv 0x1367fe444fff40cdfdd90 = true := by decide +kernel
private theorem spine_3_orb : orbitOK 0x4010000802000100400 10 = true := by decide +kernel
private theorem spine_3 : P 0x1367fe444fff40cdfdd90 15 :=
  P_orbit 0x1367fe444fff40cdfdd90 0x4010000802000100400 10 14 spine_3_inv spine_3_orb
    (checkCert_sound c4 0x1363fe044f1f40c56d980 14 h4)
    spine_4

private def c5 : Cert := (.F 27 40 62 (.F 8 41 68 (.F 44 23 50 (.F 32 42 64 (.L 63 69 (.L 59 10 (.B 12 (.C [(4,52,20,66,79)] [(16,22),(70,39)]) (.C [(45,39,52,20,66),(4,25,16,47,79)] [(70,22),(43,74)])))) (.C [(20,52,39,45,66)] [(59,69),(74,25),(12,47)])) (.C [(20,52,4,79,66),(45,12,25,74,39)] [(42,63),(47,16),(22,43),(64,70)])) (.C [(12,25,4,52,43),(22,16,66,79,70)] [(23,44),(39,45),(42,63)])) (.F 44 23 50 (.F 32 42 64 (.L 63 69 (.L 59 10 (.B 12 (.C [(4,52,20,66,79)] [(16,22),(70,39)]) (.C [(45,39,52,20,66),(4,25,16,47,79)] [(70,22),(43,74)])))) (.C [(20,52,39,45,66)] [(59,69),(74,25),(12,47)])) (.C [(20,52,4,79,66),(45,12,25,74,39)] [(42,63),(47,16),(22,43),(64,70)])))
private theorem h5 : checkCert c5 0x8475c814bf810ad11510 13 = true := by decide +kernel

private def c6 : Cert := (.L 22 54 (.L 32 64 (.F 44 50 76 (.F 62 27 68 (.F 63 17 69 (.F 36 8 45 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])) (.C [(7,20,52,46,79)] [(47,34),(25,74)])) (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)]))) (.C [(7,39,45,66,79),(12,25,46,52,61)] [(63,69)])) (.L 36 69 (.L 62 68 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])))))))
private theorem h6 : checkCert c6 0x9435e054f1950a561180 13 = true := by decide +kernel

private def c7 : Cert := (.B 8 (.L 27 62 (.F 42 32 63 (.F 23 44 69 (.F 50 19 59 (.B 16 (.C [(4,52,20,70,79),(39,45,12,43,74)] []) (.F 22 43 70 (.L 64 4 (.B 12 (.C [(46,52,20,7,79)] [(34,66),(39,74)]) (.C [(45,39,7,20,66),(34,25,46,79,47)] [(52,61)]))) (.C [] [(4,25),(45,66)]))) (.L 4 64 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(45,39,7,16,66),(22,43,74,61,70)] [(34,47)])))) (.B 16 (.C [(4,52,20,70,79),(39,45,12,43,74)] []) (.F 22 43 70 (.L 64 4 (.B 12 (.C [(46,52,20,7,79)] [(34,66),(39,74)]) (.C [(45,39,7,20,66),(34,25,46,79,47)] [(52,61)]))) (.C [] [(4,25),(45,66)])))) (.L 44 50 (.L 59 46 (.B 12 (.C [(4,52,20,7,79)] [(34,66),(16,22),(70,39)]) (.F 45 39 66 (.C [(4,25,34,43,52),(20,7,16,22,70)] [(47,79),(61,74)]) (.C [] [(4,25),(22,43)]))))))) (.B 4 (.F 42 32 63 (.F 23 44 69 (.F 46 40 59 (.F 19 50 68 (.F 58 27 45 (.L 62 41 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))) (.C [(7,16,22,70,20),(34,43,74,41,47)] [])) (.C [(7,16,22,70,39),(27,18,12,45,58)] [(43,34)])) (.C [(16,22,43,12,47),(18,39,70,20,66)] [(45,58),(62,41)])) (.L 46 40 (.F 58 27 45 (.L 62 68 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))) (.C [(7,16,22,70,20),(34,43,74,68,47)] [])))) (.L 44 50 (.F 46 40 59 (.F 58 27 45 (.L 62 68 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))) (.C [(7,16,22,70,20),(34,43,74,68,47)] [])) (.C [(20,66,16,22,70),(18,12,43,74,39)] [(45,58)])))) (.B 19 (.L 46 59 (.F 23 17 44 (.F 42 36 63 (.F 54 22 45 (.F 58 27 64 (.L 62 41 (.B 12 (.C [(76,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(61,70,76,43,74)] [(34,47)]))) (.C [(7,20,41,74,39)] [(61,12),(47,34)])) (.C [] [(7,20),(18,27),(34,47),(61,74),(41,62)])) (.L 58 64 (.L 62 41 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))))) (.L 36 42 (.L 58 64 (.L 62 41 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))))))) (.B 45 (.L 18 27 (.F 42 32 63 (.F 23 44 69 (.F 50 41 59 (.L 62 68 (.C [(20,7,40,46,52),(61,70,22,43,74)] [(64,16),(25,34),(47,79)])) (.C [(25,16,7,40,34),(22,43,52,61,70)] [])) (.L 62 68 (.C [(20,7,40,46,52),(61,70,22,43,74)] [(64,16),(25,34),(47,79)]))) (.L 44 50 (.C [(59,46,25,74,68),(16,7,20,70,22),(40,34,43,52,61)] [(47,79)])))) (.B 16 (.F 34 40 43 (.F 12 18 61 (.F 54 44 63 (.C [(42,32,23,69,36),(17,27,62,41,50),(58,52,20,70,79)] [(39,74),(46,59)]) (.C [(59,46,52,20,68)] [(32,41),(36,27),(58,79),(70,39)])) (.C [(20,41,50,59,68),(17,23,32,42,63)] [(36,69),(44,54),(46,79)])) (.C [(36,42,32,23,69),(17,50,44,54,63)] [(18,39),(58,79),(59,68),(62,41),(20,70)])) (.B 27 (.F 42 32 63 (.C [(23,44,50,41,69),(59,46,25,74,68),(64,43,12,61,70)] [(22,54),(34,47),(39,52),(7,20),(66,79)]) (.C [(22,43,12,61,70),(7,20,68,74,39),(25,34,47,79,46)] [(44,50)])) (.F 36 42 69 (.F 62 41 68 (.F 32 23 64 (.F 17 50 63 (.L 59 46 (.F 44 54 76 (.F 22 43 70 (.B 7 (.C [(18,12,25,34,66)] [(58,52),(61,74)]) (.F 20 52 66 (.C [(18,12,25,74,39)] [(58,79),(47,34),(40,61)]) (.C [] [(47,12),(25,74)]))) (.C [] [(7,40),(18,66),(25,58)])) (.B 7 (.C [(18,12,25,34,66)] [(58,52),(61,74)]) (.F 20 52 66 (.C [(18,12,25,74,39)] [(58,79),(47,34),(40,61)]) (.C [] [(47,12),(25,74)]))))) (.C [(22,43,12,61,70),(18,39,7,20,66),(40,34,47,79,46)] [(52,58),(25,74)])) (.L 22 54 (.L 50 59 (.L 63 76 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])))))) (.F 17 23 63 (.C [(44,54,22,43,76),(64,58,52,39,70),(7,40,34,66,79)] [(18,12),(25,46)]) (.C [(22,43,12,61,70),(18,39,7,79,66)] [(64,58),(52,46),(25,34)]))) (.L 17 50 (.L 62 68 (.F 44 54 76 (.F 22 43 70 (.L 64 58 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)]))) (.C [] [(7,40),(18,66),(46,25)])) (.L 64 58 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])))))))))))))
private theorem h7 : checkCert c7 0x9475ec54ff950adf1190 14 = true := by decide +kernel

private theorem spine_2_inv : maskStabInv 0x1b67fec54fff50edfddb0 = true := by decide +kernel
private theorem spine_2_orb : orbitOK 0x80000810000102000020 5 = true := by decide +kernel
private theorem spine_2 : P 0x1b67fec54fff50edfddb0 15 :=
  P_orbit 0x1b67fec54fff50edfddb0 0x80000810000102000020 5 14 spine_2_inv spine_2_orb
    (P_branch 0x947dec54ff950adf1590 67 13 (checkCert_sound c5 0x8475c814bf810ad11510 13 h5) (P_branch 0x9475ec54ff950adf1590 10 13 (checkCert_sound c6 0x9435e054f1950a561180 13 h6) (checkCert_sound c7 0x9475ec54ff950adf1190 14 h7)))
    spine_3

private def c8 : Cert := (.L 30 65 (.F 7 40 67 (.F 22 54 70 (.F 66 18 45 (.B 14 (.L 77 68 (.L 15 50 (.L 80 27 (.F 26 58 76 (.F 37 4 69 (.C [(10,19,25,73,41)] []) .S) (.C [] [(19,69),(41,73)]))))) (.B 41 (.L 23 23 (.L 42 77 (.L 80 27 (.F 19 25 68 (.F 15 46 64 (.C [(4,37,58,26,76)] []) (.C [] [(26,76)])) (.C [] [(26,76)]))))) (.F 62 27 68 (.F 47 26 80 (.F 8 58 76 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)])))) (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)]))) (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))))) (.L 26 26 (.L 46 25 (.L 50 50 (.L 69 23 (.C [(4,10,42,73,64)] [])))))))) (.L 26 47 (.B 10 (.L 69 37 (.L 50 15 (.F 25 46 73 (.C [(14,62,68,77,64)] []) (.C [] [(62,68)])))) (.B 14 (.L 77 68 (.L 15 50 (.C [(4,25,19,69,37)] [(41,73)]))) (.F 23 69 73 (.L 42 77 (.F 41 50 62 (.F 19 25 68 (.C [(4,37,46,15,64)] []) .S) (.C [] [(46,25),(4,64)]))) (.C [] [(50,15),(46,77),(62,68)])))))) (.L 66 18 (.F 58 25 27 (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.C [(15,50,41,47,68)] [(69,23),(14,42)])))) (.L 22 70 (.L 25 4 (.L 26 47 (.L 45 66 (.B 14 (.C [] [(10,41),(69,37),(50,15),(68,77)]) (.F 23 10 69 (.C [(37,50,41,62,68)] [(15,64),(42,77)]) (.C [] [(50,15),(62,68),(64,77)])))))))))
private theorem h8 : checkCert c8 0x1327f4444e7204eccc590 13 = true := by decide +kernel

private def c9 : Cert := (.F 22 43 70 (.F 25 4 57 (.F 27 40 62 (.F 39 30 45 (.F 66 20 79 (.B 5 (.L 64 32 (.L 42 10 (.F 8 41 68 (.C [(23,44,50,59,69)] []) .S))) (.B 32 (.C [(15,50,44,77,68)] [(8,14),(10,59),(37,69)]) (.F 26 47 59 (.L 65 44 (.B 14 (.C [] [(10,41),(69,37),(50,15),(68,77)]) (.F 8 41 68 (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)])) .S))) (.C [] [(15,64),(23,44),(42,77)])))) (.L 8 8 (.B 5 (.L 64 32 (.L 42 10 (.C [(23,44,50,59,69)] []))) (.F 15 50 64 (.L 37 69 (.F 59 10 65 (.C [(23,32,42,77,44)] []) .S)) (.C [] [(42,10),(23,69)]))))) (.B 14 (.C [(10,41,32,26,59),(15,50,44,77,68)] [(37,69)]) (.F 8 41 68 (.L 47 26 (.B 23 (.C [] [(42,77),(59,50),(37,5),(15,64)]) (.F 10 42 59 (.C [(44,50,15,5,77)] [(32,64),(37,69)]) (.C [] [(37,5),(15,64)])))) (.C [] [(5,26),(23,44)])))) (.F 39 30 45 (.F 20 26 66 (.L 47 79 (.B 5 (.L 64 32 (.L 42 10 (.C [(23,44,50,59,69)] []))) (.F 15 50 64 (.L 37 69 (.F 59 10 65 (.C [(23,32,42,77,44)] []) .S)) (.C [] [(42,10),(23,69)])))) (.L 65 44 (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)])))) (.L 47 26 (.B 23 (.C [] [(42,77),(59,50),(37,5),(15,64)]) (.F 10 42 59 (.C [(44,50,15,5,77)] [(32,64),(37,69)]) (.C [] [(37,5),(15,64)])))))) (.L 45 39 (.F 27 40 62 (.F 30 20 65 (.B 5 (.C [(8,41,50,59,68)] [(42,32),(44,23)]) (.C [(15,50,41,8,68),(14,23,44,77,42)] [(32,26),(59,69)])) (.C [] [(15,50),(23,69),(42,77)])) (.F 15 5 50 (.C [(20,26,32,65,30)] [(42,77),(44,23),(59,69)]) (.C [] [(20,30),(42,32),(23,69)]))))) (.L 4 25 (.L 45 66 (.F 27 40 62 (.B 5 (.C [(8,41,50,59,68)] [(42,32),(44,23)]) (.C [(15,50,41,8,68),(47,14,23,32,26)] [(42,77),(44,65),(59,69)])) (.L 47 26 (.C [(15,5,65,44,50)] [(59,69),(23,32),(42,77)]))))))
private theorem h9 : checkCert c9 0xa0774a04bfa14ed0c530 13 = true := by decide +kernel

private def c10 : Cert := (.L 27 62 (.F 22 43 70 (.L 61 30 (.F 39 7 45 (.F 20 26 66 (.F 47 57 79 (.B 5 (.F 42 10 32 (.L 64 4 (.F 23 44 69 (.C [(19,25,46,59,50)] []) (.C [] [(25,46)]))) (.C [] [(25,46),(44,50)])) (.B 10 (.L 69 37 (.F 25 46 73 (.C [(15,50,44,77,64)] [(32,65)]) (.C [] [(32,65),(44,50)]))) (.B 32 (.C [(15,46,77,44,50)] [(59,69),(37,4),(25,73)]) (.F 42 73 77 (.F 23 44 69 (.L 65 59 (.F 19 25 50 (.C [(4,37,46,15,64)] []) .S)) (.C [(4,25,46,15,64)] [])) (.C [] [(4,37),(15,50),(19,69),(59,65)]))))) (.B 5 (.L 64 32 (.L 42 10 (.C [(23,44,50,59,69)] []))) (.F 15 50 64 (.L 37 69 (.F 59 10 65 (.C [(23,32,42,77,44)] []) .S)) (.C [] [(42,10),(23,69)])))) (.L 65 44 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)])))))) (.L 47 26 (.B 5 (.F 42 10 32 (.L 64 4 (.F 23 44 69 (.C [(19,25,46,59,50)] []) (.C [] [(25,46)]))) (.C [] [(25,46),(44,50)])) (.B 10 (.L 69 37 (.F 25 46 73 (.C [(15,50,44,77,64)] [(32,65)]) (.C [] [(32,65),(44,50)]))) (.B 32 (.C [(15,46,77,44,50)] [(59,69),(37,4),(25,73)]) (.F 42 73 77 (.F 23 44 69 (.L 65 59 (.F 19 25 50 (.C [(4,37,46,15,64)] []) .S)) (.C [(4,25,46,15,64)] [])) (.C [] [(4,37),(15,50),(19,69),(59,65)])))))))) (.L 4 25 (.L 7 7 (.L 45 66 (.L 47 26 (.B 5 (.L 42 32 (.C [(19,50,44,23,69)] [(46,59)])) (.F 15 46 50 (.C [(19,32,65,59,69),(23,44,77,42,73)] []) (.C [] [(65,32),(42,73),(23,69)])))))))))
private theorem h10 : checkCert c10 0xa2676a04fca14ed884b0 13 = true := by decide +kernel

private def c11 : Cert := (.L 7 40 (.L 43 30 (.F 18 27 66 (.B 5 (.L 42 32 (.F 46 25 59 (.L 58 45 (.F 4 17 54 (.C [(23,44,50,19,69)] [(41,47),(62,68)]) (.C [(19,68,47,41,69)] []))) (.C [(17,23,44,54,45)] [(47,41)]))) (.B 17 (.L 44 54 (.L 58 25 (.C [(15,46,14,47,68),(19,32,80,59,69)] [(42,73),(41,62)]))) (.F 4 25 54 (.F 45 58 80 (.B 32 (.C [(44,50,15,46,77)] [(69,59),(14,47),(62,68)]) (.F 26 47 59 (.L 65 44 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.C [(23,44,77,42,73)] []))) (.L 65 44 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)]))))) (.C [(15,50,41,47,68),(65,32,23,69,59)] [(62,14),(42,77)])))) (.F 4 25 54 (.B 5 (.C [(44,23,32,19,50),(41,47,68,59,69)] []) (.B 32 (.C [(14,46,15,68,47)] [(69,59),(50,44)]) (.F 26 47 59 (.L 65 44 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [] [(41,50),(19,68),(15,46),(42,77)]) (.C [] [(50,15),(46,77)])))) (.C [(23,44,77,42,73)] [])))) (.C [(15,5,65,59,50),(68,47,14,42,77)] [(23,32),(41,69)])))))
private theorem h11 : checkCert c11 0x122364c44ff014e8ec0b0 13 = true := by decide +kernel

private def c12 : Cert := (.F 42 10 32 (.F 64 4 58 (.B 19 (.L 46 59 (.F 23 17 44 (.F 47 41 57 (.C [(7,20,66,18,39)] [(45,76),(27,62)]) (.C [(18,27,76,45,39)] [])) (.C [(18,39,7,20,66)] [(57,47),(41,62)]))) (.F 25 46 57 (.B 41 (.C [(7,39,18,66,79),(23,17,27,76,44)] [(59,68)]) (.F 47 68 79 (.L 62 27 (.F 7 20 39 (.L 18 66 (.F 45 17 76 (.C [(23,44,50,59,69)] []) (.C [] [(59,69)]))) (.C [(17,23,69,59,50)] [(44,76)]))) (.C [(18,27,17,45,39)] [(50,44),(23,69)]))) (.F 18 27 39 (.F 20 41 68 (.L 62 62 (.L 69 23 (.C [(17,45,76,44,50)] []))) (.C [(17,23,44,76,45)] [])) (.C [(23,44,50,41,69)] [(20,68)])))) (.L 46 59 (.F 18 39 66 (.C [(7,20,41,47,57),(23,44,50,19,69)] [(62,68)]) (.C [(23,44,50,19,69)] [(41,47),(62,68)])))) (.L 69 69 (.F 25 46 57 (.F 44 50 76 (.F 17 27 45 (.C [(18,39,7,20,66)] [(62,68),(47,79)]) (.C [(7,20,68,47,79)] [])) (.C [(18,39,7,20,66)] [(62,68),(47,79)])) (.L 20 68 (.L 62 27 (.C [(17,45,76,44,50)] [(18,39)]))))))
private theorem h12 : checkCert c12 0x90354e04f6810a9e0490 11 = true := by decide +kernel

private def c13 : Cert := (.L 44 76 (.F 18 39 66 (.B 41 (.C [(7,57,25,19,79),(58,37,46,14,64)] [(15,68),(59,80)]) (.F 62 14 68 (.F 15 46 64 (.F 20 7 80 (.F 32 19 42 (.C [(10,58,37,69,59),(25,57,47,79,73)] []) (.C [] [(37,58),(47,57)])) (.C [(37,58,10,19,69)] [(25,73)])) (.C [(7,20,80,47,57)] [(42,10),(19,69)])) (.C [(7,57,25,58,79)] [(32,80)]))) (.B 41 (.C [(19,25,46,15,68)] [(37,58),(42,14),(59,80)]) (.F 62 14 68 (.L 47 80 (.F 15 46 64 (.C [(32,19,25,73,42),(10,58,37,69,59)] []) (.C [] [(42,10),(19,69)]))) (.C [] [(10,58),(25,73),(32,80)])))))
private theorem h13 : checkCert c13 0x192354e00d6a1021cc480 11 = true := by decide +kernel

private def c14 : Cert := (.F 69 37 59 (.F 10 4 58 (.F 50 15 44 (.F 73 25 79 (.F 46 14 77 (.F 47 57 68 (.C [(7,20,66,18,39)] [(45,76),(27,62)]) (.C [(18,27,76,45,39)] [])) (.C [(7,39,18,66,57)] [(27,76)])) (.C [(18,27,76,45,39)] [(77,68),(20,14)])) (.F 25 57 73 (.C [(45,39,7,20,66)] [(18,27),(62,14),(47,79)]) (.C [] [(20,14),(45,39),(18,27)]))) (.L 73 73 (.F 18 39 66 (.C [(7,20,14,47,57),(44,50,15,46,77)] [(62,68)]) (.C [(44,50,15,46,77)] [(14,47),(62,68)])))) (.L 15 15 (.L 77 44 (.F 25 57 73 (.F 47 14 79 (.C [(7,20,66,18,39)] [(45,76),(27,62)]) (.C [(18,27,76,45,39)] [])) (.C [(18,27,76,45,39)] [(20,14)])))))
private theorem h14 : checkCert c14 0xb2344e04f0a00a14c490 11 = true := by decide +kernel

private def c15 : Cert := (.F 65 44 59 (.B 58 (.L 4 76 (.F 18 39 66 (.F 7 20 57 (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.L 62 62 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])))) (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))))) (.B 14 (.L 26 76 (.L 77 68 (.L 15 50 (.F 27 18 80 (.F 37 4 69 (.F 10 19 41 (.F 25 57 73 (.C [(7,39,45,66,79)] []) (.C [] [(39,45)])) (.C [(7,39,45,66,57)] [])) (.C [(7,39,45,66,57)] [])) (.F 7 57 79 (.F 37 4 69 (.C [(10,19,25,73,41)] []) .S) (.C [] [(10,41),(37,69)])))))) (.B 41 (.L 23 23 (.L 26 76 (.L 42 77 (.F 27 18 80 (.F 39 7 45 (.F 57 25 66 (.F 19 68 79 (.C [(4,37,46,15,64)] []) .S) (.C [] [(37,68),(15,64)])) (.F 19 25 68 (.C [(4,37,46,15,64)] []) .S)) (.F 7 57 79 (.F 19 25 68 (.C [(4,37,46,15,64)] []) .S) (.C [] [(37,68),(15,64)])))))) (.F 62 27 68 (.F 18 39 66 (.F 45 76 80 (.F 20 7 26 (.F 47 57 79 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)])))) (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)]))) (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))))) (.F 7 57 79 (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))) (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)])))) (.L 80 47 (.L 26 76 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))))))) (.L 26 26 (.L 50 50 (.L 69 23 (.F 10 4 42 (.L 64 73 (.F 25 46 57 (.C [(7,39,45,66,79)] []) (.C [] [(39,45)]))) (.C [(7,39,45,66,57)] []))))))))) (.L 15 64 (.F 19 25 79 (.L 4 37 (.F 42 14 73 (.F 47 41 57 (.C [(7,20,66,18,39)] [(45,58),(27,62)]) (.C [(18,27,58,45,39)] [])) (.C [(7,39,18,66,57)] [(27,58)]))) (.C [] [(42,14),(20,41),(45,39),(18,27)]))))
private theorem h15 : checkCert c15 0x1b2374e04f6a00e9cc490 12 = true := by decide +kernel

private def c16 : Cert := (.L 18 66 (.F 57 25 47 (.B 5 (.F 42 10 32 (.F 58 45 64 (.C [(4,17,23,44,76),(50,41,62,68,59)] []) (.C [(23,44,50,41,69)] [(59,68)])) (.C [(17,45,76,44,50)] [(62,68)])) (.B 10 (.L 69 37 (.F 14 62 64 (.C [(15,50,17,77,68),(26,32,80,45,76)] []) (.C [(26,17,50,44,76)] [(45,80)]))) (.B 17 (.C [(15,64,14,62,68),(41,32,80,59,69)] [(37,58),(44,76)]) (.B 32 (.C [(4,37,50,44,76)] [(14,62),(15,68),(45,58),(59,69)]) (.F 42 14 77 (.F 23 44 69 (.F 41 50 62 (.C [(15,64,4,37,68),(58,26,59,80,45)] []) (.C [(4,64,58,26,76)] [(45,80)])) (.C [] [(4,64),(15,68),(26,58),(45,80)])) (.C [(4,37,58,26,76)] [(15,50),(41,69),(45,80)])))))) (.L 62 62 (.F 45 17 76 (.B 23 (.C [] [(42,77),(59,50),(37,5),(15,64)]) (.F 10 42 59 (.C [(44,50,15,5,77)] [(32,64),(37,69)]) (.C [] [(37,5),(15,64)]))) (.F 5 15 37 (.C [] [(64,32),(42,10),(59,69)]) (.C [] [(32,42),(10,59)]))))))
private theorem h16 : checkCert c16 0x130354e04b6210686c430 11 = true := by decide +kernel

private def c17 : Cert := (.L 61 40 (.F 39 7 18 (.B 14 (.F 15 50 68 (.L 77 17 (.F 27 58 80 (.C [(57,25,19,79,66),(32,41,69,59,65)] []) (.C [] [(19,69),(41,73),(57,66)]))) (.C [(57,25,58,79,66)] [(27,80),(32,65)])) (.B 41 (.L 23 17 (.L 42 77 (.F 27 58 80 (.C [(5,15,46,59,65),(25,19,79,66,57)] []) (.C [] [(19,68),(15,46),(57,66)])))) (.F 62 27 68 (.F 20 66 80 (.F 47 57 79 (.L 58 25 (.B 5 (.L 42 32 (.C [(17,23,69,19,50)] [(46,59)])) (.F 15 46 50 (.C [(19,32,65,59,69),(17,23,73,42,77)] []) (.C [] [(65,32),(42,73),(23,69)])))) (.C [(15,5,65,17,50)] [(59,69),(23,32),(42,77)])) (.L 58 25 (.L 65 17 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)]))))) (.C [(5,65,32,23,73),(25,46,79,66,57)] [])))) (.L 58 25 (.B 5 (.L 42 32 (.C [(17,23,69,19,50)] [(46,59),(41,47),(62,68)])) (.B 32 (.C [(17,50,15,46,77)] [(69,59),(14,47),(62,68)]) (.F 65 17 59 (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.C [(42,14,47,41,73)] [])))))))
private theorem h17 : checkCert c17 0x1a2366e04c7810a9ec0a0 12 = true := by decide +kernel

private theorem spine_1_inv : maskStabInv 0x1f67fee5cfff54fdfddb8 = true := by decide +kernel
private theorem spine_1_orb : orbitOK 0x40000208000041000008 3 = true := by decide +kernel
private theorem spine_1 : P 0x1f67fee5cfff54fdfddb8 15 :=
  P_orbit 0x1f67fee5cfff54fdfddb8 0x40000208000041000008 3 14 spine_1_inv spine_1_orb
    (P_branch 0x1b27f6e44ffa14edecdb0 11 13 (checkCert_sound c8 0x1327f4444e7204eccc590 13 h8) (P_branch 0x1b27f6e44ffa14edec5b0 67 13 (checkCert_sound c9 0xa0774a04bfa14ed0c530 13 h9) (P_branch 0x1b2776e44ffa14edec5b0 8 13 (checkCert_sound c10 0xa2676a04fca14ed884b0 13 h10) (P_branch 0x1b2776e44ffa14edec4b0 70 13 (checkCert_sound c11 0x122364c44ff014e8ec0b0 13 h11) (P_fold 0x1b2376e44ffa14edec4b0 22 43 54 12 (by decide +kernel) (P_fold 0x1b2376e04f7a14e9ec4b0 61 30 40 11 (by decide +kernel) (P_branch 0x1b2374e04f6a10e9ec4b0 5 11 (checkCert_sound c12 0x90354e04f6810a9e0490 11 h12) (P_branch 0x1b2374e04f6a10e9ec490 17 11 (checkCert_sound c13 0x192354e00d6a1021cc480 11 h13) (P_branch 0x1b2374e04f6a10e9cc490 32 11 (checkCert_sound c14 0xb2344e04f0a00a14c490 11 h14) (checkCert_sound c15 0x1b2374e04f6a00e9cc490 12 h15)))) (checkCert_sound c16 0x130354e04b6210686c430 11 h16)) (checkCert_sound c17 0x1a2366e04c7810a9ec0a0 12 h17))))))
    spine_2

private def c18 : Cert := (.F 42 63 77 (.F 67 19 46 (.B 3 (.F 25 4 57 (.F 45 39 66 (.F 47 26 79 (.B 5 (.C [(20,30,43,64,70)] [(28,59)]) (.F 15 28 64 (.F 37 43 70 (.C [(11,20,30,65,59)] []) (.C [] [(59,65)])) (.C [] [(11,20),(30,65)]))) (.C [(15,28,37,43,64)] [])) (.L 47 26 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)])))) (.L 43 30 (.L 20 26 (.C [(5,15,28,59,65)] [(39,45)])))) (.B 11 (.F 26 47 74 (.F 52 4 65 (.F 12 25 45 (.F 30 24 78 (.F 15 28 64 (.C [(16,37,70,38,66)] []) (.C [] [(38,66)])) (.C [(16,64,70,38,66)] [])) (.C [(15,28,37,70,64)] [])) (.C [(15,24,45,78,28)] [(66,38)])) (.L 52 4 (.L 66 45 (.F 30 24 78 (.C [(15,28,37,70,64)] []) (.C [] [(64,70)]))))) (.B 30 (.L 52 4 (.F 45 12 66 (.F 74 25 26 (.F 57 47 70 (.F 16 37 64 (.C [(5,15,28,59,38)] []) (.C [] [(38,59)])) (.C [] [(5,15),(28,59)])) (.C [(15,28,37,70,64)] [])) (.L 74 26 (.C [(5,15,64,70,37)] [(28,59)])))) (.B 37 (.L 15 64 (.F 78 45 57 (.F 39 52 74 (.F 20 26 66 (.C [(25,12,65,59,38)] [(47,79)]) (.C [] [(25,12)])) (.C [] [(12,47),(59,38),(66,79)])) (.L 38 59 (.C [(20,26,74,65,52)] [])))) (.B 25 (.F 43 52 64 (.F 39 45 70 (.C [(20,26,47,79,66),(5,15,24,59,65)] [(28,78)]) (.C [(15,5,26,59,28)] [])) (.C [(24,45,78,28,59)] [(5,26),(47,79)])) (.B 47 (.F 4 52 64 (.C [(5,15,24,59,65),(20,66,45,39,70)] [(28,78),(43,74)]) (.C [(24,45,78,28,59)] [])) (.B 65 (.L 26 20 (.L 43 64 (.L 4 79 (.F 15 24 28 (.C [(38,66,45,39,70)] [(57,78)]) (.C [] [(39,70),(38,66)]))))) (.F 12 43 45 (.F 16 64 66 (.F 4 52 79 (.F 20 26 70 (.L 39 74 (.F 5 15 38 (.C [(24,57,78,28,59)] []) (.C [] [(57,78)]))) (.C [] [(24,15),(28,78)])) (.L 74 26 (.F 5 15 38 (.C [(24,57,78,28,59)] []) (.C [] [(57,78)])))) (.C [] [(5,26),(24,59),(28,78),(52,39)])) (.L 4 79 (.L 16 16 (.L 57 70 (.L 20 26 (.C [(5,15,28,59,38)] []))))))))))))) (.L 4 64 (.B 3 (.F 43 11 30 (.L 65 5 (.F 26 20 47 (.C [(39,45,66,57,70)] []) (.C [] [(39,45)]))) (.C [] [(26,47),(45,66)])) (.B 11 (.L 70 38 (.F 24 30 45 (.C [(12,47,26,74,65)] [(16,66)]) (.C [] [(16,47),(26,74)]))) (.B 30 (.C [(12,45,66,16,47)] [(57,70),(38,5),(26,74)]) (.F 24 45 57 (.F 39 70 74 (.L 43 12 (.F 20 26 66 (.C [(5,38,47,16,65)] []) .S)) (.C [] [(12,47),(16,66)])) (.C [] [(16,65),(20,26),(5,38),(43,74)]))))))) (.L 67 19 (.L 78 45 (.B 11 (.F 26 47 74 (.C [(12,25,4,52,65),(16,37,70,38,66)] []) (.C [] [(52,4),(37,70)])) (.B 16 (.L 12 43 (.F 4 52 79 (.C [(20,26,59,38,70)] [(39,74)]) (.C [] [(38,59),(26,74)]))) (.B 38 (.C [(20,26,74,39,52)] [(65,12),(43,37),(4,79)]) (.F 59 26 65 (.F 47 12 79 (.L 66 20 (.F 25 4 74 (.C [(37,43,52,39,70)] []) .S)) (.C [] [(20,52),(39,74)])) (.C [] [(25,4),(39,70),(37,43),(66,79)]))))))))
private theorem h18 : checkCert c18 0xe44f8a10ece057199838 11 = true := by decide +kernel

private def c19 : Cert := (.L 67 19 (.F 15 28 63 (.L 59 26 (.B 3 (.F 25 4 57 (.L 47 79 (.F 37 43 70 (.C [(20,30,39,45,66)] []) (.C [] [(45,66)]))) (.C [] [(20,30),(39,45)])) (.B 25 (.L 47 79 (.F 37 43 70 (.C [(52,20,66,45,39)] [(30,78)]) (.C [] [(66,45)]))) (.F 74 39 43 (.F 12 45 47 (.F 16 37 66 (.F 4 52 79 (.C [(20,30,78,57,70)] []) (.C [] [(57,78)])) (.C [] [(30,78)])) (.C [(4,37,70,20,52)] [])) (.C [] [(4,79),(20,66),(16,47),(57,78)]))))) (.B 12 (.C [(4,52,20,66,79)] [(26,74),(39,70)]) (.C [(43,52,4,25,74),(16,47,26,20,66)] [(45,39),(70,79)]))))
private theorem h19 : checkCert c19 0xc44c8a10a8a056199018 10 = true := by decide +kernel

private def c20 : Cert := (.L 23 55 (.F 15 36 63 (.F 40 19 27 (.L 62 41 (.B 12 (.F 16 37 66 (.F 38 59 70 (.F 57 11 78 (.B 20 (.C [(4,54,67,58,79)] [(39,74)]) (.F 30 39 79 (.F 4 52 54 (.C [(26,58,67,80,74)] []) (.C [] [(74,80)])) (.C [] [(26,54),(67,80)]))) (.F 4 52 54 (.C [(26,58,67,80,74)] []) (.C [] [(74,80)]))) (.C [(4,52,58,67,54)] [(30,78)])) (.L 52 39 (.L 11 59 (.C [(26,54,67,80,74)] [(30,78)])))) (.B 20 (.F 43 37 74 (.F 39 18 45 (.F 54 4 67 (.F 58 25 79 (.F 57 47 78 (.C [(3,16,65,59,38)] []) (.C [] [(59,65)])) (.C [] [(3,78),(59,65)])) (.F 57 47 78 (.C [(3,16,65,59,38)] []) (.C [] [(59,65)]))) (.C [(3,16,65,59,38),(4,25,57,47,79)] [])) (.C [(18,67,54,45,78)] [(57,47),(38,59)])) (.B 39 (.L 43 37 (.F 65 16 59 (.F 3 38 78 (.F 66 57 79 (.F 4 25 54 (.C [(26,47,80,67,58)] []) (.C [] [(47,80)])) (.C [] [(26,54),(67,80)])) (.C [(4,54,26,58,79)] [(67,80)])) (.C [(4,54,67,58,79)] [(57,78)]))) (.B 58 (.L 4 54 (.F 18 66 78 (.F 30 43 65 (.F 11 57 59 (.C [(16,3,74,80,47)] [(38,70)]) (.C [] [(16,3)])) (.C [] [(3,38),(70,57),(47,80)])) (.C [(11,43,74,65,59)] [(47,80)]))) (.B 16 (.F 18 67 78 (.C [(30,43,52,4,79),(11,57,70,38,59),(26,54,45,80,74)] []) (.C [(4,52,43,11,79)] [(70,38),(59,26)])) (.B 38 (.F 18 67 78 (.L 57 11 (.C [(26,54,45,80,74),(37,4,79,30,43)] [(52,65)])) (.C [(11,43,37,4,79)] [(26,74),(52,65)])) (.B 57 (.C [(37,4,79,30,43),(45,54,26,59,80)] [(18,67),(3,52),(65,74)]) (.F 25 4 74 (.F 3 52 78 (.F 18 66 67 (.F 37 43 70 (.F 11 59 79 (.C [(26,47,80,45,54)] [(30,65)]) .S) (.C [(45,54,26,47,80)] [(59,65)])) (.C [(11,43,30,65,59)] [(26,47),(37,70)])) (.L 37 70 (.L 66 79 (.C [(47,26,54,67,80)] [(11,59)])))) (.C [] [(11,59),(30,78),(45,66),(18,67)])))))))))) (.F 4 37 54 (.B 20 (.C [(39,45,12,3,74),(16,47,38,59,65)] [(57,78)]) (.F 41 47 74 (.L 26 59 (.B 3 (.L 65 30 (.L 43 11 (.C [(39,45,66,57,70)] []))) (.F 16 65 66 (.L 38 70 (.F 12 43 45 (.C [(11,39,30,78,57)] []) .S)) (.C [] [(43,11),(39,70)])))) (.C [] [(11,59),(30,78),(45,66)]))) (.B 3 (.C [(39,11,59,65,30),(20,41,47,57,66)] []) (.C [(12,47,38,59,65),(41,20,11,39,74)] [(30,78),(57,66)])))) (.L 40 19 (.L 62 41 (.L 78 18 (.B 11 (.F 52 58 65 (.C [(12,25,74,80,47),(16,37,70,38,66)] []) (.C [] [(66,38),(47,80)])) (.B 16 (.L 12 43 (.F 38 59 70 (.C [(20,52,39,74,80)] [(58,79)]) (.C [] [(52,58)]))) (.B 38 (.C [(20,52,39,74,80)] [(65,12),(43,37),(58,79)]) (.F 59 65 80 (.F 47 12 79 (.L 66 20 (.F 25 58 74 (.C [(37,43,52,39,70)] []) .S)) (.C [] [(20,52),(39,74)])) (.C [] [(25,58),(39,70),(37,43),(66,79)]))))))))))
private theorem h20 : checkCert c20 0x1c44eced0abf04e9d9818 13 = true := by decide +kernel

private def c21 : Cert := (.L 23 29 (.L 30 65 (.F 66 18 45 (.F 70 37 64 (.F 4 25 54 (.F 26 47 58 (.F 41 28 62 (.F 15 46 68 (.C [(19,40,27,80,67)] []) (.C [] [(27,80)])) (.C [] [(40,46),(67,80)])) (.C [(15,28,19,40,46)] [])) (.L 40 27 (.L 80 47 (.C [(15,28,41,62,68)] [])))) (.C [(26,47,80,67,54)] [(25,19),(40,27),(41,62)])) (.L 26 47 (.F 40 19 46 (.L 25 4 (.F 41 28 62 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)]))) (.C [] [(4,64),(41,62)]))))))
private theorem h21 : checkCert c21 0x1005f4440e3207e8c8010 11 = true := by decide +kernel

private def c22 : Cert := (.L 25 57 (.L 40 27 (.F 2 23 62 (.F 18 39 67 (.F 41 20 28 (.F 43 37 64 (.F 15 5 68 (.F 44 54 65 (.C [(17,26,59,80,45)] []) .S) (.C [] [(17,45),(44,54)])) (.F 44 54 65 (.C [(17,26,59,80,45)] []) .S)) (.C [(17,45,54,44,65)] [(43,64)])) (.L 44 65 (.F 41 20 28 (.F 26 5 59 (.C [(15,64,43,37,68)] []) (.C [] [(43,64)])) (.C [] [(43,64)])))) (.F 18 39 67 (.F 20 26 80 (.L 45 54 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)]))) (.C [(15,28,37,43,64)] [])) (.L 20 26 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)])))))))
private theorem h22 : checkCert c22 0x1001b4a403ba01e968024 11 = true := by decide +kernel

private def c23 : Cert := (.B 20 (.L 47 57 (.F 2 23 62 (.F 39 18 45 (.F 43 37 64 (.F 5 15 65 (.L 44 54 (.F 4 17 25 (.F 27 40 58 (.C [(19,28,59,46,67)] []) (.C [] [(28,59)])) (.C [] [(28,59)]))) (.C [(4,25,19,67,54)] [(40,27)])) (.C [(27,17,67,19,40)] [(54,44),(59,65)])) (.L 44 65 (.F 5 15 37 (.L 43 64 (.L 4 25 (.C [(19,28,59,46,40)] []))) (.C [] [(25,19)])))) (.F 18 39 67 (.F 40 19 46 (.F 25 4 58 (.L 45 54 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)]))) (.C [(5,15,28,59,65)] [])) (.C [(4,54,45,58,64)] [(5,65)])) (.L 25 4 (.L 40 40 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)]))))))) (.B 37 (.L 15 64 (.F 25 19 57 (.L 40 27 (.F 41 47 62 (.F 2 23 30 (.L 29 39 (.F 18 66 67 (.F 44 54 65 (.C [(17,26,59,80,45)] []) .S) (.C [] [(26,59),(44,65)]))) (.C [(18,66,45,54,67)] [(26,59)])) (.L 59 65 (.L 30 39 (.F 18 66 67 (.C [(17,23,44,54,45)] []) (.C [] [(23,44)])))))) (.C [(18,27,17,45,39),(23,2,30,65,44)] [(41,62),(54,26),(59,80)]))) (.F 43 30 64 (.B 17 (.L 44 54 (.L 58 25 (.F 2 62 70 (.F 5 15 80 (.F 18 39 66 (.L 29 57 (.F 40 19 46 (.C [(28,41,47,68,59)] []) (.C [] [(41,47)]))) (.F 40 19 46 (.C [(28,41,47,68,59)] []) (.C [] [(41,47)]))) (.C [(18,39,29,57,66)] [(19,40)])) (.L 18 66 (.L 47 80 (.L 5 15 (.C [(19,28,59,46,40)] []))))))) (.F 4 25 54 (.F 44 23 65 (.F 2 62 70 (.F 29 39 57 (.F 41 28 47 (.F 66 18 45 (.B 46 (.C [(5,26,58,27,80)] [(19,68)]) (.F 15 5 68 (.F 19 40 67 (.C [(26,58,27,80,59)] []) (.C [] [(26,59)])) (.C [] [(40,27),(58,67)]))) (.F 5 15 26 (.C [(19,40,46,59,68)] []) (.C [] [(19,40)]))) (.L 5 5 (.F 40 27 46 (.C [(18,66,45,58,67)] []) (.C [] [(45,66)])))) (.L 41 28 (.B 46 (.C [(5,26,58,27,80)] [(19,68)]) (.F 15 5 68 (.F 19 40 67 (.C [(26,58,27,80,59)] []) (.C [] [(26,59)])) (.C [] [(40,27),(58,67)]))))) (.F 18 66 67 (.F 19 28 40 (.C [(15,5,26,59,46)] [(47,80),(45,58)]) (.C [(5,26,58,45,80)] [])) (.C [(5,15,28,59,26)] []))) (.F 26 47 58 (.F 41 28 62 (.F 15 46 68 (.F 19 40 67 (.F 27 18 80 (.C [(39,45,66,57,70)] []) (.C [] [(57,70)])) (.C [(39,45,66,57,70)] [])) (.F 27 18 80 (.C [(39,45,66,57,70)] []) (.C [] [(57,70)]))) (.L 40 46 (.F 57 66 70 (.C [(18,39,45,80,67)] []) (.C [] [(67,80)])))) (.C [(15,28,19,40,46)] [(66,18),(39,70)]))) (.L 40 27 (.L 66 18 (.F 23 2 29 (.L 39 70 (.F 62 41 68 (.C [(15,5,65,59,28)] [(47,80)]) (.C [] [(65,5)]))) (.C [(41,28,15,68,47)] [(5,65),(59,80)])))))) (.F 5 26 80 (.F 44 23 54 (.F 29 57 62 (.F 25 19 46 (.L 40 27 (.C [(17,45,66,18,67),(28,41,47,68,59)] [])) (.C [(17,27,18,66,45)] [(41,47)])) (.C [(28,19,40,46,59)] [(18,67),(17,45)])) (.F 18 27 66 (.C [(40,19,28,59,46)] [(25,57),(41,47),(62,68)]) (.C [(25,19,28,59,46)] [(41,47)]))) (.C [(28,19,68,62,41)] [(18,66),(40,46),(25,57),(29,23)])))))
private theorem h23 : checkCert c23 0x1005f4e40fba07e9e8034 12 = true := by decide +kernel

private def c24 : Cert := (.L 40 27 (.L 52 65 (.F 23 29 55 (.F 42 36 63 (.F 26 47 54 (.F 30 24 78 (.F 18 66 67 (.L 45 80 (.F 41 28 62 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)]))) (.F 41 28 62 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)]))) (.C [] [(41,62),(64,70),(67,80)])) (.L 62 62 (.L 66 18 (.F 30 24 78 (.C [(15,28,37,70,64)] []) (.C [] [(64,70)]))))) (.L 64 70 (.L 66 18 (.L 24 37 (.L 80 47 (.C [(28,41,62,68,78)] [])))))) (.L 70 37 (.F 41 28 47 (.C [(15,36,26,54,63),(66,18,67,80,45)] [(30,78)]) (.C [(18,66,45,36,67)] [(30,63)]))))))
private theorem h24 : checkCert c24 0x1405fc0d0a7307d848000 12 = true := by decide +kernel

private def c25 : Cert := (.B 36 (.L 54 63 (.F 40 19 46 (.F 52 58 65 (.F 12 18 47 (.L 80 74 (.F 24 37 55 (.F 23 29 56 (.C [(16,64,70,38,66),(28,41,62,68,78)] []) (.C [] [(41,28),(64,70),(68,78)])) (.C [(29,38,66,56,62)] []))) (.C [] [(28,37),(62,29),(23,55),(64,70)])) (.L 70 38 (.L 66 18 (.L 24 55 (.L 23 29 (.L 80 47 (.C [(28,41,62,68,78)] []))))))) (.L 24 18 (.L 58 64 (.L 70 38 (.F 12 47 65 (.C [(16,29,23,56,66)] [(62,41),(74,80)]) (.C [] [(23,29)]))))))) (.F 42 55 63 (.F 23 29 56 (.B 37 (.L 15 64 (.F 30 65 78 (.L 52 19 (.L 40 27 (.L 62 41 (.F 38 47 66 (.F 12 18 45 (.C [(26,54,67,80,74)] []) (.C [] [(26,74)])) (.C [] [(54,67)]))))) (.C [(19,40,27,80,67)] [(54,26),(62,41),(47,38)]))) (.F 70 38 64 (.F 4 52 54 (.B 18 (.L 30 65 (.L 16 47 (.F 26 58 74 (.L 45 80 (.F 40 19 46 (.C [(15,28,41,62,68)] []) (.C [] [(41,62)]))) (.C [(15,28,19,40,46)] [])))) (.F 66 16 45 (.F 12 47 65 (.F 24 15 30 (.F 26 58 74 (.F 41 28 62 (.F 27 40 80 (.C [(19,67,46,78,68)] []) (.C [] [(68,78)])) (.C [] [(40,46),(67,80)])) (.C [(19,28,78,46,40)] [])) (.F 19 40 67 (.C [(26,58,27,80,74)] [(41,62)]) (.C [] [(26,74),(41,62)]))) (.L 24 15 (.C [(28,19,40,46,78)] [(62,27),(58,67)]))) (.L 26 74 (.L 30 30 (.F 27 40 62 (.L 41 28 (.C [(15,46,67,19,68)] [])) (.C [] [(15,28)])))))) (.L 40 27 (.F 12 18 47 (.L 16 66 (.L 80 74 (.F 24 15 30 (.C [(28,41,62,68,78)] []) (.C [] [(41,62)])))) (.C [] [(15,28)])))) (.F 26 54 74 (.F 41 28 62 (.F 68 19 78 (.F 30 24 65 (.L 52 46 (.L 40 27 (.C [(12,18,67,80,45)] []))) (.C [(27,40,46,67,80)] [])) (.C [] [(12,65),(27,80)])) (.L 40 46 (.L 52 65 (.C [(12,18,67,80,45)] [(24,30)])))) (.C [(28,19,40,46,78)] [(12,18),(24,30),(27,62)])))) (.F 12 18 45 (.F 30 24 78 (.F 41 28 74 (.F 26 54 58 (.F 27 40 80 (.F 67 19 46 (.L 52 4 (.C [(15,64,70,37,68)] [])) (.C [] [(4,64)])) (.L 52 4 (.C [(15,64,70,37,68)] []))) (.C [(15,46,40,19,68)] [])) (.C [(27,40,46,52,58)] [(67,54),(4,64)])) (.L 41 74 (.C [(26,54,4,52,58),(19,40,27,80,67)] [(64,70)]))) (.L 26 74 (.L 30 30 (.L 41 28 (.F 40 19 46 (.L 52 4 (.C [(15,64,70,37,68)] [])) (.C [] [(4,64)]))))))) (.F 4 37 52 (.L 70 38 (.F 29 16 62 (.F 40 19 27 (.F 28 41 78 (.B 12 (.C [(26,58,67,80,74)] [(56,66)]) (.C [(18,66,45,58,67),(26,47,56,65,74)] [])) (.C [] [(12,65),(26,58),(56,66),(67,80)])) (.C [(26,47,12,65,74)] [(56,66),(45,78)])) (.C [(12,18,67,58,45)] [(26,74),(40,19),(28,78)]))) (.L 40 27 (.C [(29,38,47,41,62),(12,18,67,80,45)] [(26,74),(56,66)])))))
private theorem h25 : checkCert c25 0x1445fc5d0e7707d8d9010 13 = true := by decide +kernel

private def c26 : Cert := (.L 40 27 (.B 30 (.L 42 55 (.L 52 52 (.F 18 66 67 (.F 29 23 62 (.L 44 54 (.F 17 26 45 (.F 41 28 47 (.F 59 68 80 (.C [(5,15,64,70,37)] []) (.C [] [(64,70)])) (.C [] [(64,70)])) (.L 41 28 (.C [(15,64,70,37,68)] [])))) (.F 45 54 80 (.L 47 26 (.C [(5,15,64,70,37)] [(28,59)])) (.C [(15,28,37,70,64)] []))) (.L 44 23 (.L 29 62 (.F 41 28 47 (.F 26 5 59 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)])) (.C [] [(64,70)]))))))) (.B 20 (.L 47 79 (.L 62 2 (.F 39 18 45 (.L 78 28 (.F 43 37 64 (.F 59 24 65 (.F 5 15 55 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])) (.C [] [(17,67),(44,54)])) (.C [(36,42,63,54,67)] [])) (.L 59 65 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)]))))) (.C [(23,44,65,5,55),(37,28,15,64,43)] [(42,63)])))) (.B 45 (.L 18 67 (.F 42 55 63 (.F 44 23 65 (.F 29 62 79 (.F 2 52 70 (.C [(41,28,15,68,47)] [(59,26),(5,37),(43,64)]) (.C [(5,15,28,59,26)] [(41,47)])) (.C [(26,5,15,28,59)] [(37,43)])) (.C [(43,37,28,15,64)] [(26,47),(41,62),(70,79)])) (.C [(26,47,41,28,59),(29,62,2,70,79)] [(37,43),(44,65)]))) (.F 66 18 79 (.F 78 28 68 (.F 41 47 62 (.F 29 23 39 (.F 2 52 70 (.F 43 37 64 (.F 44 54 65 (.B 5 (.C [(17,63,42,36,67)] [(24,59)]) (.F 55 24 42 (.F 15 36 63 (.C [(17,26,59,80,67)] []) (.C [] [(59,80)])) (.C [] [(26,17),(67,80)]))) (.C [(15,24,55,42,36)] [])) (.F 42 36 63 (.F 44 54 65 (.C [(17,26,59,80,67)] []) .S) (.C [] [(44,65),(59,80)]))) (.L 44 54 (.B 5 (.C [(17,63,42,36,67)] [(24,59)]) (.F 55 24 42 (.F 15 36 63 (.C [(17,26,59,80,67)] []) (.C [] [(59,80)])) (.C [] [(26,17),(67,80)]))))) (.F 42 36 63 (.F 43 37 64 (.F 15 5 24 (.C [(26,54,67,80,59)] []) .S) (.C [(26,54,67,80,59)] [])) (.C [(24,37,5,65,59)] [(43,64)]))) (.F 39 52 70 (.F 43 37 64 (.F 59 24 65 (.F 5 15 55 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])) (.C [] [(17,67),(44,54)])) (.C [(36,42,63,54,67)] [])) (.L 59 65 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])))) (.L 59 24 (.F 5 15 55 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])) (.C [] [(17,67),(44,54)]))))) (.L 24 24 (.F 29 23 39 (.F 2 52 70 (.L 43 64 (.F 42 36 63 (.F 44 54 65 (.C [(5,26,17,67,80)] []) .S) (.C [] [(44,65),(5,80)]))) (.L 44 54 (.F 5 26 80 (.C [(17,63,42,36,67)] []) (.C [] [(42,63)])))) (.C [(42,36,26,54,63)] [(43,64),(65,5),(67,80)])))) (.F 41 28 62 (.F 2 23 52 (.F 43 37 64 (.C [(44,54,26,5,65),(36,15,68,55,42)] [(17,63),(59,80)]) (.C [(36,26,17,63,42)] [(54,44),(65,59)])) (.C [(37,5,26,59,68)] [(54,63),(42,36),(15,64)])) (.C [(36,26,5,55,42),(23,17,63,54,44)] [(64,43),(52,65)])))))))
private theorem h26 : checkCert c26 0x1c05fc8d0bfb07d968024 13 = true := by decide +kernel

private def c27 : Cert := (.L 42 55 (.B 47 (.L 74 74 (.F 5 15 37 (.L 70 64 (.F 28 19 59 (.F 29 23 62 (.L 44 54 (.F 4 17 52 (.F 40 27 46 (.C [(18,66,45,58,67)] []) (.C [] [(45,66)])) (.C [] [(18,66)]))) (.L 40 46 (.F 4 52 54 (.C [(18,66,45,58,67)] []) (.C [] [(18,66)])))) (.C [(4,17,23,44,54),(18,27,58,45,66)] [(29,62)]))) (.L 52 19 (.L 40 27 (.L 59 59 (.L 62 29 (.F 18 66 67 (.C [(17,23,44,54,45)] []) (.C [] [(23,44)])))))))) (.F 12 18 45 (.B 37 (.L 15 64 (.L 52 19 (.L 40 27 (.F 41 62 74 (.F 56 23 66 (.L 57 29 (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(26,54,67,80,59)] [])) (.C [(23,17,67,54,44)] [(57,66),(38,59)]))))) (.B 38 (.L 16 64 (.L 23 56 (.L 57 57 (.F 4 52 54 (.F 26 58 74 (.F 41 28 62 (.F 15 46 68 (.C [(19,40,27,80,67)] []) (.C [] [(27,80)])) (.C [] [(40,46),(67,80)])) (.C [(15,28,19,40,46)] [])) (.C [(15,28,41,62,68)] [(40,27),(74,80)]))))) (.F 44 23 54 (.F 56 62 66 (.F 16 29 64 (.L 57 70 (.F 4 17 52 (.F 41 28 74 (.B 46 (.C [(5,26,58,27,80)] [(19,68)]) (.F 15 5 68 (.F 19 40 67 (.C [(26,58,27,80,59)] []) (.C [] [(26,59)])) (.C [] [(40,27),(58,67)]))) (.C [(27,40,46,67,58)] [])) (.L 40 40 (.F 5 15 80 (.C [(28,41,74,68,59)] []) .S)))) (.F 5 26 80 (.C [(17,27,40,19,67),(28,41,74,68,59)] [(46,52)]) (.C [] [(41,28),(68,19),(40,46)]))) (.L 70 64 (.F 4 17 52 (.F 40 19 46 (.C [(15,5,26,59,28)] [(58,67),(74,80)]) (.C [] [(58,26),(5,80)])) (.C [(5,15,28,59,80)] [])))) (.F 5 15 80 (.F 16 64 66 (.L 57 70 (.F 58 27 52 (.C [(40,19,28,59,46)] [(41,62),(68,74)]) (.C [(28,41,74,68,59)] []))) (.C [(27,40,19,68,62)] [(52,46),(59,28),(41,74)])) (.C [] [(16,66),(40,19),(41,62),(52,58),(57,70)]))))) (.F 40 19 46 (.L 52 4 (.F 44 23 38 (.L 56 62 (.F 29 16 57 (.F 41 28 74 (.F 26 5 59 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)])) (.C [] [(64,70)])) (.F 5 15 26 (.C [(28,41,74,68,59)] []) .S))) (.L 26 74 (.L 57 57 (.F 16 37 64 (.C [(15,28,41,62,68)] []) (.C [] [(41,62)])))))) (.L 4 64 (.L 16 29 (.L 57 70 (.F 5 26 38 (.C [] [(44,23),(56,62),(41,74)]) (.C [] [(23,56),(41,62)])))))))))
private theorem h27 : checkCert c27 0x1045d4fd0f7603c8f9030 13 = true := by decide +kernel

private def c28 : Cert := (.F 40 19 27 (.F 64 15 55 (.F 42 36 63 (.B 47 (.L 59 65 (.F 44 23 54 (.F 17 45 67 (.C [(62,2,52,20,29)] [(66,18),(39,74)]) (.C [(20,29,62,2,52)] [])) (.C [(20,52,39,18,66)] []))) (.F 79 29 66 (.L 57 78 (.B 65 (.L 23 2 (.L 38 38 (.L 62 41 (.F 18 39 67 (.C [(20,26,54,45,80)] []) (.C [] [(20,26)]))))) (.F 56 23 62 (.F 41 20 74 (.F 2 12 52 (.F 18 39 67 (.F 44 38 54 (.C [(17,26,59,80,45)] []) .S) (.C [] [(26,59),(38,44)])) (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(12,18,67,17,45)] [(54,44),(38,59)])) (.L 38 59 (.F 12 18 45 (.F 39 52 74 (.C [(20,26,54,67,80)] []) (.C [] [(54,67)])) (.C [] [(52,20),(26,74)])))))) (.L 41 74 (.L 78 78 (.F 2 12 52 (.C [(44,54,26,17,65)] [(59,80)]) (.C [(17,26,59,80,67)] [(44,54)])))))) (.L 78 18 (.B 29 (.C [(41,47,12,2,74)] [(44,65),(56,66),(59,80)]) (.F 39 52 74 (.F 79 47 66 (.F 12 2 65 (.F 20 41 80 (.C [] [(59,38),(44,23),(56,62)]) (.C [] [(38,44),(23,56)])) (.C [] [(41,20)])) (.C [] [(59,65),(44,23),(2,62)])) (.C [] [(12,47),(23,44),(38,59),(56,62),(66,79)]))))) (.B 47 (.L 59 65 (.L 44 54 (.F 17 45 67 (.C [(62,2,52,20,29)] [(66,18),(39,74)]) (.C [(20,29,62,2,52)] [])))) (.F 79 29 66 (.L 57 78 (.F 56 62 65 (.F 41 20 74 (.F 2 12 52 (.F 18 39 67 (.F 44 38 54 (.C [(17,26,59,80,45)] []) .S) (.C [] [(26,59),(38,44)])) (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(12,18,67,17,45)] [(54,44),(38,59)])) (.C [(18,39,45,54,67)] [(26,20)]))) (.L 41 74 (.L 78 78 (.F 2 12 52 (.C [(44,54,26,17,65)] [(59,80)]) (.C [(17,26,59,80,67)] [(44,54)]))))))) (.F 15 63 64 (.L 42 55 (.F 78 45 57 (.F 39 29 74 (.F 2 12 23 (.C [(41,20,66,38,47),(26,54,44,65,59)] []) (.C [(38,59,26,20,66)] [])) (.C [] [(12,47),(44,54),(56,66)])) (.C [(2,23,44,65,74)] [(38,59),(26,20)]))) (.C [(2,12,47,56,23),(41,20,29,39,74)] [(26,59),(65,44),(38,66),(45,78)])))
private theorem h28 : checkCert c28 0x1c40fcbd0b7d02c9e9004 13 = true := by decide +kernel

private def c29 : Cert := (.F 18 27 67 (.F 40 19 46 (.F 42 55 63 (.B 47 (.C [(4,52,2,70,64),(5,15,28,59,65)] [(20,29),(23,44),(43,74)]) (.F 57 29 70 (.L 79 4 (.F 16 64 65 (.F 44 23 38 (.F 5 15 26 (.F 28 41 59 (.F 20 52 68 (.C [(2,62,56,43,74)] []) .S) (.C [] [(2,52),(43,56)])) (.C [(2,52,43,56,62)] [])) (.F 15 28 68 (.C [(26,20,52,43,74)] [(41,62)]) (.C [] [(43,52)]))) (.C [] [(23,2),(26,20),(28,41),(62,68)]))) (.C [(41,28,15,68,74)] [(4,52),(43,56),(44,65),(5,26)]))) (.F 4 52 79 (.F 28 41 59 (.C [(43,56,47,26,74),(2,62,29,20,70)] [(16,65),(38,44)]) (.C [] [(2,70),(16,29),(43,56)])) (.C [(26,59,28,41,74)] [(38,44),(56,62)]))) (.L 4 64 (.L 42 63 (.F 43 56 74 (.B 29 (.C [] [(2,70),(41,47),(26,5),(44,65)]) (.F 16 47 65 (.L 57 70 (.F 2 23 62 (.C [] [(41,20),(26,5),(38,44)]) (.C [] [(20,26),(5,38)]))) (.C [] [(20,70),(23,2)]))) (.C [] [(5,38),(16,29),(20,70)]))))) (.F 42 55 63 (.B 47 (.C [(4,52,2,70,64),(5,15,28,59,65)] [(20,29),(23,44),(43,74)]) (.F 57 29 70 (.L 79 4 (.F 16 64 65 (.F 44 23 38 (.L 56 43 (.F 2 52 74 (.F 5 15 26 (.C [(20,41,28,59,68)] []) .S) (.C [] [(5,15),(28,59)]))) (.C [(15,28,41,20,68)] [(26,74),(43,52)])) (.C [] [(2,23),(26,20),(28,41)]))) (.C [(41,28,15,68,74)] [(4,52),(43,56),(44,65),(5,26)]))) (.C [(4,52,2,70,79),(28,41,20,26,59),(29,16,65,44,38)] [(47,56),(43,74)])))
private theorem h29 : checkCert c29 0x845bcb90df403c9d8034 13 = true := by decide +kernel

private def c30 : Cert := (.F 66 18 20 (.F 78 28 46 (.F 40 19 27 (.F 59 24 65 (.F 5 15 55 (.F 42 36 63 (.F 44 23 54 (.F 17 4 67 (.F 29 39 62 (.C [(58,52,2,70,64)] [(43,74)]) (.C [] [(43,64)])) (.C [(29,39,70,2,62)] [(43,74)])) (.C [(58,52,39,70,64)] [(43,74)])) (.L 44 23 (.F 29 39 62 (.C [(58,52,2,70,64)] [(43,74)]) (.C [] [(43,64)])))) (.C [(17,4,52,58,67),(29,39,70,2,62)] [(43,74),(44,54)])) (.C [(23,2,70,39,29),(42,36,4,54,63)] [(43,64),(58,67)])) (.F 4 54 64 (.C [(29,23,2,70,39),(42,55,5,15,63)] [(24,59),(43,74),(44,65)]) (.C [(2,23,29,39,74)] [(5,65),(24,59)]))) (.L 5 65 (.L 24 24 (.F 42 36 63 (.F 43 64 74 (.C [(4,17,23,44,54),(2,62,29,39,70)] [(27,58)]) (.C [(17,23,29,62,27)] [(44,54)])) (.L 44 23 (.C [(29,39,70,2,62)] [(58,64),(43,74)])))))) (.L 58 64 (.L 43 74 (.L 62 2 (.F 19 28 40 (.C [(59,46,15,5,65),(36,4,17,63,42)] [(54,44),(23,55)]) (.C [(5,55,23,17,65),(4,36,42,63,54)] []))))))
private theorem h30 : checkCert c30 0x444fccd05d90399e8034 13 = true := by decide +kernel

private def c31 : Cert := (.L 12 18 (.L 40 27 (.B 15 (.L 42 55 (.L 78 57 (.F 16 29 66 (.L 79 70 (.F 41 62 74 (.L 56 23 (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(23,17,67,54,44)] [(38,59)]))) (.C [(17,26,59,80,67)] [(41,74),(44,54)])))) (.B 38 (.L 16 64 (.L 79 79 (.F 23 55 56 (.L 24 57 (.F 28 41 78 (.L 62 68 (.F 42 36 63 (.C [(26,54,67,80,74)] []) (.C [] [(74,80)]))) (.C [(26,36,42,63,54)] [(67,80)]))) (.C [(63,54,26,36,57)] [(67,80),(74,41),(28,78)])))) (.F 44 23 54 (.F 56 62 66 (.F 16 29 64 (.L 79 70 (.F 41 28 74 (.F 78 57 68 (.F 24 55 59 (.F 5 26 80 (.C [(17,63,42,36,67)] []) (.C [] [(42,63)])) (.C [] [(36,67),(17,63)])) (.C [(5,26,17,67,80)] [])) (.C [(17,63,42,36,67)] [(5,55),(24,57)]))) (.L 24 59 (.F 5 26 80 (.C [(17,63,42,36,67),(28,41,74,68,78)] []) (.C [] [(41,28),(42,63),(68,78)])))) (.C [(24,55,5,26,59),(17,63,42,36,67)] [(28,78),(64,70),(74,80)])) (.L 5 80 (.L 42 36 (.F 16 64 66 (.C [(24,57,78,28,59)] [(70,79),(41,62),(68,74)]) (.C [] [(24,59),(28,78),(41,62),(68,74)])))))))))
private theorem h31 : checkCert c31 0x1c45dcbc017503d879020 13 = true := by decide +kernel

private def c32 : Cert := (.L 42 55 (.F 40 19 27 (.F 78 18 57 (.B 29 (.C [(4,17,65,44,54),(58,26,59,80,67)] [(41,74),(66,56),(43,12),(2,70)]) (.F 16 65 66 (.F 12 2 43 (.F 39 70 74 (.F 41 20 62 (.L 56 23 (.F 44 38 54 (.F 4 17 79 (.C [(26,58,67,80,59)] []) (.C [] [(59,80)])) (.C [] [(58,79)]))) (.L 59 38 (.F 23 17 44 (.C [(4,54,67,58,79)] []) (.C [] [(58,79)])))) (.C [(4,17,23,44,54)] [(56,62),(58,67)])) (.L 39 39 (.L 41 20 (.F 44 38 54 (.F 4 17 79 (.C [(26,58,67,80,59)] []) (.C [] [(59,80)])) (.C [] [(58,79)]))))) (.C [] [(4,54),(23,2),(26,58),(39,70),(41,62),(67,80)]))) (.L 16 65 (.F 43 56 74 (.F 2 23 62 (.L 41 20 (.L 80 59 (.F 38 17 44 (.C [(4,54,26,58,79)] []) (.C [] [(58,79)])))) (.C [(4,54,26,58,79)] [(20,80),(38,59)])) (.C [(17,4,54,44,38)] [(58,79)])))) (.L 4 54 (.L 78 57 (.F 41 20 74 (.L 26 59 (.F 39 29 70 (.C [(2,12,43,56,23),(16,65,44,38,66)] []) (.C [] [(44,65),(12,43),(56,66)]))) (.C [] [(56,23),(44,38)]))))))
private theorem h32 : checkCert c32 0x1c44e4fc01fc02c9f1014 13 = true := by decide +kernel

private def c33 : Cert := (.L 44 54 (.F 5 55 80 (.L 42 36 (.F 40 19 46 (.F 58 64 79 (.F 16 29 66 (.F 56 43 62 (.F 12 2 18 (.F 24 57 59 (.F 28 41 78 (.C [(20,68,74,39,70)] []) (.C [] [(39,70)])) (.C [] [(20,41),(39,74)])) (.C [(20,41,28,59,68)] [])) (.L 20 70 (.L 39 18 (.C [(24,57,78,28,59)] [])))) (.L 24 59 (.C [(28,41,74,68,78)] [(43,12),(2,70)]))) (.L 56 62 (.F 2 12 74 (.L 39 18 (.F 20 41 68 (.C [(24,57,78,28,59)] []) (.C [] [(24,57)]))) (.C [(24,57,78,28,59)] [])))) (.L 58 64 (.F 16 29 66 (.F 20 41 70 (.L 57 24 (.F 18 12 39 (.C [(2,62,56,43,74)] []) (.C [] [(56,62)]))) (.C [] [(24,18),(12,43)])) (.C [] [(41,74),(43,12),(2,70)]))))) (.L 36 57 (.L 40 19 (.L 58 79 (.F 16 29 66 (.C [(39,18,12,2,70)] [(43,56),(62,41),(28,78)]) (.C [] [(41,28),(43,12),(2,70)])))))))
private theorem h33 : checkCert c33 0x1c4554fc05f90311d1024 13 = true := by decide +kernel

private def c34 : Cert := (.F 41 28 74 (.F 2 12 70 (.F 43 56 64 (.L 66 18 (.F 4 36 54 (.L 44 65 (.L 63 42 (.F 24 55 59 (.F 5 26 80 (.F 27 40 58 (.C [(19,67,46,78,68)] []) (.C [] [(68,78)])) (.C [(19,40,46,78,68)] [])) (.C [(19,40,27,58,67)] [])))) (.L 58 58 (.F 19 40 68 (.C [(24,55,5,65,59)] [(46,78)]) (.C [] [(65,5)]))))) (.C [(5,26,36,27,80),(24,18,67,46,59)] [(40,19),(42,63),(44,54),(68,78)])) (.L 44 54 (.L 4 36 (.L 56 66 (.L 63 42 (.F 24 55 59 (.F 5 26 80 (.F 27 40 58 (.C [(19,67,46,78,68)] []) (.C [] [(68,78)])) (.C [(19,40,46,78,68)] [])) (.C [(19,40,27,58,67)] []))))))) (.L 5 55 (.L 12 18 (.L 24 24 (.L 44 54 (.L 56 66 (.L 63 42 (.L 70 64 (.L 4 36 (.C [(27,40,46,67,58)] []))))))))))
private theorem h34 : checkCert c34 0x1445f8dc05f101d0c1034 13 = true := by decide +kernel

private def c35 : Cert := (.B 59 (.L 5 55 (.F 16 64 66 (.F 20 41 70 (.F 39 18 74 (.L 78 57 (.F 12 2 43 (.F 23 44 56 (.L 62 27 (.L 40 19 (.F 42 36 63 (.C [(4,54,67,58,79)] []) (.C [] [(58,79)])))) (.L 63 42 (.F 4 36 79 (.C [(19,40,27,58,67)] []) .S))) (.L 44 54 (.L 63 42 (.F 4 36 79 (.C [(19,40,27,58,67)] []) .S))))) (.C [(42,36,4,54,63)] [(40,19),(44,23),(56,62),(58,79)])) (.L 78 18 (.C [(4,36,42,63,54),(19,40,27,58,67)] [(12,43),(44,23)]))) (.C [(19,40,27,36,67)] [(12,2),(23,44),(39,74),(41,62),(42,63)]))) (.B 74 (.L 12 18 (.F 5 38 55 (.L 24 57 (.F 16 64 66 (.L 20 70 (.F 23 44 56 (.L 62 27 (.F 28 19 78 (.L 40 46 (.F 42 36 63 (.C [(4,54,67,58,79)] []) (.C [] [(58,79)]))) (.C [(4,36,42,63,54)] []))) (.L 63 42 (.F 4 36 79 (.F 27 40 58 (.C [(19,28,78,46,67)] []) (.C [] [(28,78)])) (.C [] [(28,78)]))))) (.C [(28,19,40,46,78),(42,36,67,54,63)] [(23,44),(27,62)]))) (.C [(40,19,67,36,27)] [(28,78),(56,62),(57,63),(54,4),(58,79)]))) (.F 39 18 70 (.F 24 55 57 (.F 42 36 63 (.B 19 (.L 46 78 (.F 4 54 64 (.F 16 65 66 (.F 12 2 43 (.F 23 44 56 (.C [(41,20,80,27,62)] [(38,5),(26,58)]) (.C [(5,26,58,27,80)] [(20,41)])) (.C [(27,58,26,5,80)] [(20,41),(38,44)])) (.C [] [(23,2),(26,58),(41,62),(27,80)])) (.C [(12,2,23,56,65),(5,38,66,20,80)] [(27,62)]))) (.F 28 41 78 (.F 40 27 46 (.F 68 20 62 (.F 2 12 23 (.F 43 56 64 (.F 4 54 79 (.F 16 65 66 (.C [(26,5,80,67,58)] [(38,44)]) (.C [] [(26,58),(67,80)])) (.C [] [(16,65),(38,5)])) (.C [(26,5,38,44,54)] [(67,80)])) (.F 16 64 66 (.C [(4,54,26,58,79)] [(38,5),(67,80)]) (.C [(5,26,54,67,80)] []))) (.C [(12,43,64,16,65),(4,54,67,58,79)] [(5,38),(23,44)])) (.L 68 20 (.F 2 12 23 (.F 4 54 64 (.L 26 5 (.C [(16,65,44,38,66)] [(43,56)])) (.C [(5,38,66,56,65)] [])) (.C [] [(4,54),(26,5),(38,66),(16,64)])))) (.L 40 27 (.F 2 12 23 (.F 43 56 64 (.F 4 54 79 (.F 16 65 66 (.C [(26,5,80,67,58)] [(38,44)]) (.C [] [(26,58),(67,80)])) (.C [] [(16,65),(38,5)])) (.C [(26,5,38,44,54)] [(67,80)])) (.F 16 64 66 (.C [(4,54,26,58,79)] [(38,5),(67,80)]) (.C [(5,26,54,67,80)] [])))))) (.F 40 19 46 (.F 28 41 78 (.F 58 64 79 (.F 16 65 66 (.F 5 38 80 (.L 20 68 (.L 44 23 (.C [(2,12,43,56,62)] []))) (.C [(12,2,23,56,43)] [(62,68)])) (.C [] [(23,2),(62,68)])) (.F 12 2 65 (.F 5 38 80 (.C [] [(20,68),(44,23),(56,62)]) (.C [] [(23,56),(62,68)])) (.C [] [(68,20)]))) (.L 80 5 (.F 2 12 23 (.F 38 44 66 (.C [(16,64,43,56,65)] [(58,79)]) (.C [] [(43,64)])) (.C [(16,64,58,79,66)] [])))) (.L 58 64 (.F 16 65 66 (.F 5 38 80 (.L 20 41 (.L 44 23 (.C [(2,12,43,56,62)] []))) (.C [(12,2,23,56,43)] [(41,62)])) (.C [] [(23,2),(41,62)]))))) (.C [(2,12,43,56,62),(4,54,26,58,79),(27,40,19,67,80)] [(16,65),(20,41),(38,44)])) (.C [(4,36,42,63,54),(28,19,68,62,41),(44,23,55,5,65)] [(26,58),(40,46),(43,56)]))))
private theorem h35 : checkCert c35 0x1c45fcfc05fd01d9d1034 14 = true := by decide +kernel

private theorem spine_0_inv : maskStabInv 0x1f67fefdcfff57fdfddbe = true := by decide +kernel
private theorem spine_0_orb : orbitOK 0x180000030000006 1 = true := by decide +kernel
private theorem spine_0 : P 0x1f67fefdcfff57fdfddbe 15 :=
  P_orbit 0x1f67fefdcfff57fdfddbe 0x180000030000006 1 14 spine_0_inv spine_0_orb
    (P_branch 0x1e45fcfd0fff07f9f993c 8 13 (P_leaf 0xe44fca90fce05f999838 27 62 12 (by decide +kernel) (P_fold 0xe44f8a90fce057999838 23 44 55 10 (by decide +kernel) (checkCert_sound c18 0xe44f8a10ece057199838 11 h18) (checkCert_sound c19 0xc44c8a10a8a056199018 10 h19))) (P_branch 0x1e45fcfd0fff07f9f983c 77 13 (checkCert_sound c20 0x1c44eced0abf04e9d9818 13 h20) (P_branch 0x1c45fcfd0fff07f9f983c 3 13 (P_leaf 0x1805f4ec0ffa07e9e8834 42 55 12 (by decide +kernel) (P_branch 0x1805f4e40fba07e9e8834 11 11 (checkCert_sound c21 0x1005f4440e3207e8c8010 11 h21) (P_branch 0x1805f4e40fba07e9e8034 79 11 (checkCert_sound c22 0x1001b4a403ba01e968024 11 h22) (checkCert_sound c23 0x1005f4e40fba07e9e8034 12 h23)))) (P_branch 0x1c45fcfd0fff07f9f9834 11 13 (P_branch 0x1445fc5d0e7707f8d9010 25 12 (checkCert_sound c24 0x1405fc0d0a7307d848000 12 h24) (checkCert_sound c25 0x1445fc5d0e7707d8d9010 13 h25)) (P_branch 0x1c45fcfd0fff07f9f9034 25 13 (checkCert_sound c26 0x1c05fc8d0bfb07d968024 13 h26) (P_branch 0x1c45fcfd0fff07d9f9034 30 13 (checkCert_sound c27 0x1045d4fd0f7603c8f9030 13 h27) (P_branch 0x1c45fcfd0fff03d9f9034 37 13 (checkCert_sound c28 0x1c40fcbd0b7d02c9e9004 13 h28) (P_branch 0x1c45fcfd0ffd03d9f9034 45 13 (checkCert_sound c29 0x845bcb90df403c9d8034 13 h29) (P_branch 0x1c45fcfd0dfd03d9f9034 47 13 (checkCert_sound c30 0x444fccd05d90399e8034 13 h30) (P_branch 0x1c45fcfd05fd03d9f9034 52 13 (checkCert_sound c31 0x1c45dcbc017503d879020 13 h31) (P_branch 0x1c45fcfc05fd03d9f9034 15 13 (checkCert_sound c32 0x1c44e4fc01fc02c9f1014 13 h32) (P_branch 0x1c45fcfc05fd03d9f1034 17 13 (checkCert_sound c33 0x1c4554fc05f90311d1024 13 h33) (P_branch 0x1c45fcfc05fd03d9d1034 29 13 (checkCert_sound c34 0x1445f8dc05f101d0c1034 13 h34) (checkCert_sound c35 0x1c45fcfc05fd01d9d1034 14 h35))))))))))))))
    spine_1


private lemma nonNbrs_bound : P 0x1f67fefdcfff57fdfddbe 15 := spine_0

private lemma indep_le_15 (s : Finset (Fin 81)) (hind : G.IsIndepSet (s : Set (Fin 81))) :
    s.card ≤ 15 := by
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    let s' : Finset (Fin 81) := s.image (shift v)
    have hcard_eq : s'.card = s.card := Finset.card_image_of_injective s (shift_inj v)
    have h0_mem : (0 : Fin 81) ∈ s' := by
      have h0 : shift v v = 0 := Fin.ext (sub81_self v.val v.isLt)
      exact h0 ▸ Finset.mem_image_of_mem (shift v) hv
    have hind' : G.IsIndepSet (s' : Set (Fin 81)) := by
      intro x hx y hy hxy hadj
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hne0 : x0 ≠ y0 := fun h => hxy (congrArg (shift v) h)
      have hadj0 : G.Adj x0 y0 := by
        show t x0 y0 = true; rw [← shift_adj v]; exact hadj
      exact hind hx0 hy0 hne0 hadj0
    have hcand : ∀ x : Fin 81, x ≠ 0 → (R 0).testBit x.val = false →
        (0x1f67fefdcfff57fdfddbe : ℕ).testBit x.val = true := by
      decide +kernel
    have hsub : ∀ x ∈ s'.erase 0, (0x1f67fefdcfff57fdfddbe : ℕ).testBit x.val = true := by
      intro x hx
      obtain ⟨hx0, hxs'⟩ := mem_erase.mp hx
      exact hcand x hx0 (not_adj_bit hind' h0_mem hxs' hx0.symm)
    have hlt := nonNbrs_bound _ hsub (hind'.mono (coe_subset.mpr (erase_subset _ _)))
    have hce := card_erase_add_one h0_mem
    omega
  · simp [not_nonempty_iff_eq_empty.mp hs]

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

theorem H_le_15_of_le_81 {n : ℕ} (hn : n ≤ 81) : Erdos151.H n ≤ 15 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 81)) : Set (Fin 81)) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_le_15 (s.map e) hi

theorem R316_ge_82 (n : ℕ) (hH : Erdos151.H n = 16) : 82 ≤ n := by
  by_contra hlt
  have hle := H_le_15_of_le_81 (n := n) (by omega)
  omega


end R316Witness

open Finset SimpleGraph
open scoped Classical

/-- Residual lone-edge `K_4`-free graphs at `H(n) = 16` restricted to the 23 finite orders
`82 ≤ n ≤ 104` (both `n ≤ 81` and `n ≥ 105` unconditionally closed), retaining all parent
structural, Folkman, `τ_2`-deletion, KNS `27/7/6`, and Full-Link Peeling hypotheses. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 16 → 82 ≤ n → n ≤ 104 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 16) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 16) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 16 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 87 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 15 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (16 ≤ n - C.card →
        let m := n - C.card
        2 * (m - 1) * (m - 15) ≤ 15 * 14 * max (15 * 16 + 2 - 2 * m) (11 ^ 2 / 2))) →
    cliqueTransversalNumber G ≤ n - 16

/-- Residual lone-edge `K_4`-free graphs at `17 ≤ Erdos151.H n`, retaining all parent structural,
Folkman, `τ_2`-deletion, KNS `27/7/6`, and Full-Link Peeling hypotheses. -/
def H2 : Prop :=
  ∀ (n : ℕ), 17 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (Erdos151.H n ≤ n - C.card →
        let m := n - C.card
        let k := Erdos151.H n - 1
        2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro hsmall hge17 n hH16 G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_cases hEq16 : Erdos151.H n = 16
  · rw [hEq16]
    by_cases h105 : 105 ≤ n
    · exact bound_ge105 h105 hEq16 G h4
    · have h82 : 82 ≤ n := R316Witness.R316_ge_82 n hEq16
      exact hsmall n hEq16 h82 (by omega) G h4
        (fun v => by have := hdeg v; omega) hcod hHasLone
        (fun x y hxy S hS hSn => by have := hbip x y hxy S hS hSn; omega)
        hfolk (fun h => htau2 (by omega))
        (fun C hC => by
          obtain ⟨h87, hkns, hpeel⟩ := hcov C hC
          refine ⟨h87 hEq16, fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)), ?_⟩
          intro h16
          have hp := hpeel (by omega)
          simpa [hEq16] using hp)
  · exact hge17 n (by omega) G h4 hdeg hcod hHasLone hbip hfolk htau2
      (fun C hC => let ⟨_, hkns, hpeel⟩ := hcov C hC; ⟨hkns, hpeel⟩)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
