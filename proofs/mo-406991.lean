import OMAStatements.S_mo_406991
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The 17 rigid points of Co₀
Source: https://mathoverflow.net/questions/406991/rigid-points-of-mathrmco-0
Credit: @Cameron-Lyons

The answer is exactly the stabilizers of the generators of the
rank-one fixed lattices. In Table 1 of G. Höhn and G. Mason,
The 290 fixed-point sublattices of the Leech lattice, J. Algebra 448
(2016), 618–637, https://arxiv.org/abs/1505.06420v3, these are
the following rows. A dot denotes an extension.

    273  Co₂                  282  3⁵.(2 × M₁₁)
    274  Co₃                  283  2⁹.S₇
    275  2¹¹.M₂₃              284  2^(1+4+6).3.S₅
    276  U₆(2).2              285  2¹⁰.(3 × A₅).2
    277  McL.2                286  L₃(4).3.2.2
    278  M₂₄                  287  3⁴.2.A₆.2.2
    279  HS.2                 288  2.M₁₂
    280  2⁹.L₃(4).3.2         289  (2³ × 3²).Q₈.S₃
    281  2⁹.A₈

The table numbers and the vectors in the statement specify the
embeddings. Note the exponent 5 in row 282. In row 276 the order is
18,393,661,440, one third of the order of the full projective
semilinear unitary group in the usual notation.

Maximality does not follow just by counting rank-one rows. One
has to rule out larger fixed spaces. The first six vector orbits
are disjoint by stabilizer order and exhaust norms 4 through 12
by orbit-stabilizer and the theta series. Among the 272 remaining
positive-rank rows of the classification, 268 already supply a
vector of one of those norms. In the four exceptional binary rows
264, 267, 268, 272, interchanging the basis vectors is an isometry
which lifts by the normalizer index. It fixes their nonzero sum,
but moves a vector fixed by H. This contradicts maximality.

The external hypotheses in LeechData use Table 1 (including column
ind) and anc/lattices.txt in the cited source, the usual Co₀ order
and the sum of coefficients q² through q⁶ of E₄³ − 720 Δ, with q
recording half the squared norm. See also N. Elkies, Math 272y,
https://people.math.harvard.edu/~elkies/M272.19/nov04.pdf, p. 1.
For each higher-rank row we use the Gram block of its first two
basis vectors. A subgroup may be replaced by the pointwise
stabilizer of its fixed lattice without changing that lattice.
The ranks, blocks, indices and order list in the statement are
explicit. This proof checks the reduction from those data,
including the passage from arbitrary real fixed vectors to
lattice vectors by summing translates of coordinate vectors.
-/

namespace OMA.S_mo_406991

open Function MulAction
open scoped Classical BigOperators

noncomputable section

/-! ## Inspect all 272 higher-rank rows -/

/- Four of the 272 rows do not immediately exhibit a short vector.
Every one of these has rank two, equal diagonal entries and full
normalizer image. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
lemma inspectBlocks : ∀ r ∈ entries,
    Short (8 * r.a) ∨ (r.rk = 2 ∧ r.a = r.c ∧ r.idx = 1) := by
  decide +kernel

/-! ## Check the representatives, their lengths and the orders -/

lemma pointNonzero : ∀ j : Fin 17, point j ≠ 0 := by
  decide +kernel

lemma orderInj : Function.Injective orders := by
  intro i j
  exact (by decide +kernel : ∀ a b : Fin 17, orders a = orders b → a = b) i j

def lengthList : Fin 17 → ℤ := ![4,6,8,12,10,12,20,24,16,18,28,40,60,42,36,24,72]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
lemma lengths : ∀ j : Fin 17, Q (point j) = 8 * lengthList j := by
  decide +kernel

/-! ## Count the six orbits -/

def firstSix : Fin 6 → Fin 17 := fun i => ⟨i.val, by omega⟩

abbrev LowVectors := {x : V // Short (Q x)}
abbrev Pack := Σ i : Fin 6, ↥(orbit Co (point (firstSix i)))

lemma low (i : Fin 6) : Short (Q (point (firstSix i))) := by
  rw [lengths]
  exact (by decide +kernel : ∀ j : Fin 6, Short (8 * lengthList (firstSix j))) i

lemma positiveOrder : ∀ i, 0 < orders i := by decide +kernel

lemma total : (∑ i : Fin 6, 8315553613086720000 / orders (firstSix i)) =
    39462040800 := by decide +kernel

lemma finiteCo (h : LeechData) : Finite Co :=
  Nat.finite_of_card_ne_zero (by rw [h.1]; decide)

lemma orbitSize (h : LeechData) (j : Fin 17) :
    Nat.card (orbit Co (point j)) = 8315553613086720000 / orders j := by
  have e := Nat.card_congr (orbitProdStabilizerEquivGroup Co (point j))
  rw [Nat.card_prod, h.1] at e
  change Nat.card (orbit Co (point j)) * Nat.card (spot j) = _ at e
  rw [h.2.2.1] at e
  rw [← e, Nat.mul_div_cancel _ (positiveOrder j)]

lemma packed (h : LeechData) : Nat.card Pack = Nat.card LowVectors := by
  have : Finite Co := finiteCo h
  have : ∀ i : Fin 6, Finite ↥(orbit Co (point (firstSix i))) :=
    fun i => Set.finite_coe_iff.mpr (Set.finite_range (fun g : Co => g • point (firstSix i)))
  unfold Pack
  rw [Nat.card_sigma, h.2.1]
  simp_rw [orbitSize h]
  exact total

/-! ## Transport stabilizers and distinguish conjugacy classes -/

lemma translate (g : Co) (j : Fin 17) :
    stabilizer Co (g • point j) = (spot j).map (MulAut.conj g).toMonoidHom :=
  stabilizer_smul_eq_stabilizer_map_conj _ _

lemma conjugateOrder (h : LeechData) {H : Subgroup Co} {j : Fin 17}
    (hc : Conjugate H (spot j)) : Nat.card H = orders j := by
  obtain ⟨g, hg⟩ := hc
  rw [hg, ← h.2.2.1 j]
  exact Nat.card_congr (Subgroup.equivMapOfInjective (spot j)
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv.symm

lemma uniqueClass (h : LeechData) {H : Subgroup Co} {i j : Fin 17}
    (hi : Conjugate H (spot i)) (hj : Conjugate H (spot j)) : i = j :=
  orderInj ((conjugateOrder h hi).symm.trans (conjugateOrder h hj))

lemma orbitStab {j : Fin 17} {x : V} (hx : x ∈ orbit Co (point j)) :
    Conjugate (stabilizer Co x) (spot j) := by
  obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hx
  exact ⟨g, translate _ _⟩

lemma Qinv (g : Co) (x : V) : Q (g • x) = Q x := g.property x

def combine (p : Pack) : LowVectors := by
  refine ⟨p.2.val, ?_⟩
  obtain ⟨g,e⟩ := mem_orbit_iff.mp p.2.property
  rw [← e, Qinv]
  exact low p.1

/-! ## Exhaust the short shells -/

lemma disjointOrbits (h : LeechData) : Injective combine := by
  rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
  have ex : x = y := congrArg Subtype.val e
  subst y
  have same : firstSix i = firstSix j :=
    uniqueClass h (orbitStab hx) (orbitStab hy)
  have ij : i = j := Fin.ext (congrArg (fun n : Fin 17 => n.val) same)
  subst j
  rfl

/-- The six exhibited orbits fill the first five shells, including
the two disjoint orbits of norm 12. -/
lemma allShort (h : LeechData) {x : V} (hx : Short (Q x)) :
    ∃ i : Fin 17, x ∈ orbit Co (point i) := by
  have : Finite LowVectors := Nat.finite_of_card_ne_zero (h.2.1.trans_ne (by decide))
  have bij := (Nat.bijective_iff_injective_and_card combine).2
    ⟨disjointOrbits h, packed h⟩
  obtain ⟨p, hp⟩ := bij.surjective ⟨x, hx⟩
  have ex : p.2.val = x := congrArg Subtype.val hp
  exact ⟨firstSix p.1, ex ▸ p.2.property⟩

/-! ## Compare the integral and real actions -/

def unitVector (i : I) : V := Pi.single i 1

lemma expansion (v : V) : (∑ i : I, v i • unitVector i) = v := by
  funext j
  simp [unitVector, Finset.sum_apply, Pi.single_apply, mul_ite]

lemma linear (g : Co) (n : ℤ) (v : V) : g • (n • v) = n • (g • v) :=
  g.val.map_smul n v

def toReal (v : V) (i : I) : ℝ := v i

lemma action_cast (g : Co) (v : V) : onReal g (toReal v) = toReal (g • v) := by
  have h : g • v = ∑ i, v i • (g • unitVector i) := by
    calc
      _ = g • ∑ i, v i • unitVector i := congrArg (g • ·) (expansion v).symm
      _ = _ := by rw [Finset.smul_sum]; simp_rw [linear]
  funext j
  rw [h]
  simp only [onReal, toReal, Finset.sum_apply, Pi.smul_apply, Int.cast_sum,
    smul_eq_mul, Int.cast_mul, unitVector]

lemma point_of_integral {H : Subgroup Co} {v : V} (hne : v ≠ 0) (hv : fixed H v) :
    HasPoint H := by
  refine ⟨toReal v, ?_, fun g hg => by rw [action_cast, hv g hg]⟩
  intro e
  apply hne
  funext j
  have eq : (v j : ℝ) = 0 := congrFun e j
  exact Int.cast_eq_zero.mp eq

/-! ## Recover a lattice vector from a real fixed point -/

section

variable (H : Subgroup Co) [Fintype H]

def orbitSum (v : V) := ∑ g : H, (g.val : Co) • v

lemma fixedSum (v : V) : fixed H (orbitSum H v) := by
  intro g hg
  unfold orbitSum
  rw [Finset.smul_sum]
  simp_rw [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨g,hg⟩ : H)) (fun b : H => b.val • v)

lemma sumAction (x : I → ℝ) (j : I) :
    (∑ g : H, onReal g.val x j) =
      ∑ i : I, x i * (↑((orbitSum H (unitVector i)) j) : ℝ) := by
  unfold onReal
  rw [Finset.sum_comm]
  simp only [orbitSum, unitVector, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]

/-- A nonzero real fixed vector implies that one of the integral
columns of the sum of the group matrices is nonzero. -/
lemma integralWitness (hp : HasPoint H) : ∃ v : V, v ≠ 0 ∧ fixed H v := by
  obtain ⟨x, hx, hp⟩ := hp
  by_contra bad
  have hzero (i : I) : orbitSum H (unitVector i) = 0 := by
    by_contra n
    exact bad ⟨_, n, fixedSum H (unitVector i)⟩
  apply hx
  funext j
  have e := sumAction H x j
  have each (g : H) : onReal g.val x j = x j := congrFun (hp g.val g.property) j
  simp only [each, hzero, Pi.zero_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  have ne : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp e).resolve_left ne

end

/-! ## Fixed lattices on the proposed lines -/

lemma moved_ne_zero (g : Co) (j : Fin 17) : g • point j ≠ 0 := by
  intro e
  apply pointNonzero j
  rw [← inv_smul_smul g (point j), e, smul_zero]

lemma lineFixed (h : LeechData) (g : Co) (j : Fin 17) {x : V}
    (hx : fixed (stabilizer Co (g • point j)) x) :
    ∃ n : ℤ, x = n • (g • point j) := by
  have f : fixed (spot j) (g⁻¹ • x) := by
    intro k hk
    have tk : (g * k * g⁻¹) ∈ stabilizer Co (g • point j) := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul]
      exact congrArg (g • ·) (mem_stabilizer_iff.mp hk)
    have e := hx _ tk
    rw [mul_smul, mul_smul] at e
    exact (inv_smul_eq_iff.mpr e.symm).symm
  obtain ⟨n, hn⟩ := h.2.2.2.1 j _ f
  exact ⟨n, by rw [← linear, ← hn, smul_inv_smul]⟩

lemma fixed_of_multiple (g : Co) (v : V) (a : ℤ) (ha : a ≠ 0)
    (e : g • (a • v) = a • v) : g • v = v := by
  rw [linear] at e
  funext j
  exact mul_left_cancel₀ ha (congrFun e j)

lemma integerPoint (h : LeechData) {H : Subgroup Co} (a : HasPoint H) :
    ∃ v : V, v ≠ 0 ∧ fixed H v := by
  have : Finite Co := finiteCo h
  let _ := Fintype.ofFinite H
  exact integralWitness H a

/-! ## Maximality and its necessary consequence -/

lemma eq_stab {H : Subgroup Co} (r : Rigid H) {v : V} (hn : v ≠ 0) (hf : fixed H v) :
    H = stabilizer Co v := r.2 _ (fun g hg => mem_stabilizer_iff.mpr (hf g hg))
      (point_of_integral hn (fun _ ha => mem_stabilizer_iff.mp ha))

lemma maximalLine (h : LeechData) (g : Co) (j : Fin 17) : Rigid (stabilizer Co (g • point j)) := by
  refine ⟨point_of_integral (moved_ne_zero g j) (fun _ ha => mem_stabilizer_iff.mp ha), ?_⟩
  intro K le hp
  obtain ⟨x, ne, fx⟩ := integerPoint h hp
  obtain ⟨a,e⟩ := lineFixed h g j (x := x) (fun k hk => fx k (le hk))
  have na : a ≠ 0 := by
    intro h0
    exact ne (by rw [e,h0,zero_smul])
  refine le.antisymm ?_
  intro k hk
  exact mem_stabilizer_iff.mpr (fixed_of_multiple k _ a na (by rw [← e]; exact fx k hk))

lemma maxOfConj (h : LeechData) {H : Subgroup Co} {j : Fin 17}
    (hc : Conjugate H (spot j)) : Rigid H := by
  obtain ⟨g,e⟩ := hc
  rw [e,← translate]
  exact maximalLine h g j

/-! ## Eliminate all other possibilities, including the four binary exceptions -/

lemma ofBlock (h : LeechData) {H : Subgroup Co} (R : Rigid H)
    (r : Row) (hr : r ∈ entries) (b : HasBlock H r) :
    ∃ j : Fin 17, Conjugate H (spot j) := by
  obtain ⟨x,y,fx,fy,ind,form,full⟩ := b
  rcases inspectBlocks r hr with lowx | ⟨two,eq,idx⟩
  · have nz : x ≠ 0 := by
      intro e
      have := (ind 1 0 (by simp [e])).1
      norm_num at this
    have sq : Q x = 8 * r.a := by simpa [Row.form] using form 1 0
    obtain ⟨i,oi⟩ := allShort h (x := x) (by rw [sq]; exact lowx)
    rw [eq_stab R nz fx]
    exact ⟨i,orbitStab oi⟩
  · obtain ⟨g,gx,gy⟩ := full two idx 0 1 1 0 (by norm_num)
      (by intro m n; unfold Row.form; rw [eq]; ring)
    simp only [zero_smul,one_smul,zero_add,add_zero] at gx gy
    have nz : x+y ≠ 0 := by
      intro e
      have := (ind 1 1 (by simpa using e)).1
      norm_num at this
    have neq : x ≠ y := by
      intro e
      have := (ind 1 (-1) (by simp [e])).1
      norm_num at this
    have st := eq_stab R nz (by intro k hk; rw [smul_add,fx k hk,fy k hk])
    have gm : g ∈ H := by rw [st,mem_stabilizer_iff,smul_add,gx,gy,add_comm]
    exact (neq ((fx g gm).symm.trans gx)).elim

/-! ## Existence and uniqueness of the class -/

lemma complete (h : LeechData) {H : Subgroup Co} (R : Rigid H) :
    ∃ j : Fin 17, Conjugate H (spot j) := by
  rcases h.2.2.2.2 H (integerPoint h R.1) with ⟨j,g,e⟩ | ⟨r,hr,b⟩
  · have hg := (e (g • point j)).2 ⟨1,(one_smul ℤ _).symm⟩
    exact ⟨j,g,(eq_stab R (moved_ne_zero g j) hg).trans (translate g j)⟩
  · exact ofBlock h R r hr b

lemma classify (h : LeechData) (H : Subgroup Co) :
    Rigid H ↔ ∃! j : Fin 17, Conjugate H (spot j) := by
  constructor
  · intro R
    obtain ⟨j,hj⟩ := complete h R
    exact ⟨j,hj,fun i hi => uniqueClass h hi hj⟩
  · rintro ⟨j,hj,-⟩
    exact maxOfConj h hj

end

end OMA.S_mo_406991

open OMA.S_mo_406991

theorem OMA.solution : type_of% @OMA.S_mo_406991.main := by
  intro h
  exact ⟨fun j => by simpa only [one_smul, spot] using maximalLine h 1 j, classify h⟩
