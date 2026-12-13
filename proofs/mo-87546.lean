import OMAStatements.S_mo_87546
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tangent lines and the norm to a Fermat quotient

Credit: @tangodelta217

An independent formalization. Cuspidal torsion on Fermat curves is classical
(Rohrlich). See also R. F. Coleman, Trans. Amer. Math. Soc. 311 (1989),
185-208, https://doi.org/10.1090/S0002-9947-1989-0974774-5, for the
cuspidal torsion packet of abelian three-point covers in genus at least
two. We make no priority claim. Here a uniform, explicit multiple n works
in every genus, including the case of two points over the same value.

A tangent at a cusp cuts out n times that point. The product over H of the
translates of a tangent is invariant. Computing its local equation counts
each lift with its stabilizer, so the ratio of two such products descends
with exactly the required divisor. This works even for noncyclic quotients.
-/

open OMA.S_mo_87546 MvPolynomial
open scoped Classical

namespace OMA.FermatNorm

variable {n : ℕ}

private lemma phase_pow (g : Deck n) (i : Fin 3) : phase g i ^ n = 1 := by
  unfold phase
  split
  · exact (mem_rootsOfUnity' n _).mp g.1.property
  split
  · exact (mem_rootsOfUnity' n _).mp g.2.property
  · exact one_pow n

private lemma phase_ne_zero (g : Deck n) (i : Fin 3) : phase g i ≠ 0 := by
  unfold phase
  split
  · exact g.1.val.ne_zero
  split
  · exact g.2.val.ne_zero
  · exact one_ne_zero

private lemma act_mul (g h : Deck n) (x : Coord) : act g (act h x) = act (g * h) x := by
  funext i
  have he : phase (g * h) i = phase g i * phase h i := by
    unfold phase
    split
    · rfl
    split
    · rfl
    · exact (one_mul 1).symm
  simp only [act, he, mul_assoc]

private noncomputable def linear (g : Deck n) (i : Fin 3) : Form := C (phase g i) * X i

private noncomputable def tangent (P : Cusp n) (g : Deck n) : Form :=
  linear g (P.σ 1) - C P.a * linear g (P.σ 2)

private lemma eval_linear (g : Deck n) (x : Coord) (i : Fin 3) :
    eval x (linear g i) = act g x i := by
  simp only [linear, act, eval_mul, eval_C, eval_X]

private lemma eval_tangent (P : Cusp n) (g : Deck n) (x : Coord) :
    eval x (tangent P g) = act g x (P.σ 1) - P.a * act g x (P.σ 2) := by
  simp only [tangent, map_sub, eval_mul, eval_C, eval_linear]

private lemma difference (P : Cusp n) (g : Deck n) {x : Coord} (hx : OnFermat n x) :
    act g x (P.σ 1) ^ n - (P.a * act g x (P.σ 2)) ^ n = -(x (P.σ 0) ^ n) := by
  have h := hx.1
  rw [← Equiv.sum_comp P.σ (fun i => x i ^ n), Fin.sum_univ_three] at h
  simp only [act, mul_pow, phase_pow, P.eqn, one_mul]
  linear_combination h

private lemma tangent_zero (P : Cusp n) (g : Deck n) {x : Coord} (hx : OnFermat n x) :
    eval x (tangent P g) = 0 ↔ Represents P (act g x) := by
  rw [eval_tangent, sub_eq_zero]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hd := difference P g hx
  rw [h, sub_self, eq_comm, neg_eq_zero] at hd
  exact mul_eq_zero_of_right _ (eq_zero_of_pow_eq_zero hd)

variable [NeZero n]

private lemma cusp_nonzero (P : Cusp n) (g : Deck n) {x : Coord} (hx : OnFermat n x)
    (h : Represents P (act g x)) : act g x (P.σ 1) ≠ 0 := by
  intro h1
  have ha : P.a ≠ 0 := by
    intro he
    have := P.eqn
    rw [he, zero_pow (NeZero.ne n)] at this
    exact (neg_ne_zero.mpr one_ne_zero) this.symm
  have h2 := (mul_eq_zero.mp (h.2.symm.trans h1)).resolve_left ha
  have hz : ∀ i, act g x (P.σ i) = 0 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    exact ⟨h.1, h1, h2, fun i => Fin.elim0 i⟩
  obtain ⟨j, hj⟩ := hx.2
  obtain ⟨i, rfl⟩ := P.σ.surjective j
  exact mul_ne_zero (phase_ne_zero g _) hj (hz i)

/-- The second factor in the difference of nth powers. -/
private noncomputable def cofactor (P : Cusp n) (g : Deck n) : Form :=
  ∑ i ∈ Finset.range n, linear g (P.σ 1) ^ i * (C P.a * linear g (P.σ 2)) ^ (n - 1 - i)

private lemma cofactor_nonzero (P : Cusp n) (g : Deck n) {x : Coord} (hx : OnFermat n x)
    (h : Represents P (act g x)) : eval x (cofactor P g) ≠ 0 := by
  simp only [cofactor, map_sum, map_mul, map_pow, eval_linear, eval_C, ← h.2, geom_sum₂_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) (pow_ne_zero _ (cusp_nonzero P g hx h))

private lemma tangent_order (P : Cusp n) (g : Deck n) {x : Coord} (hx : OnFermat n x) :
    SameDivisorAt n x (tangent P g)
      (X (P.σ 0) ^ (n * (if Represents P (act g x) then 1 else 0))) := by
  classical
  by_cases h : Represents P (act g x)
  · rw [if_pos h, mul_one]
    refine ⟨cofactor P g, -1, cofactor_nonzero P g hx h, by simp, ?_⟩
    intro y hy
    rw [mul_comm]
    simp only [eval_tangent, cofactor, map_sum, map_mul, map_pow, eval_linear, eval_C,
      geom_sum₂_mul, difference P g hy, eval_X, map_neg, map_one, mul_neg_one]
  · rw [if_neg h, mul_zero, pow_zero]
    exact ⟨1, tangent P g, by simp, (tangent_zero P g hx).not.mpr h,
      fun y _ => by simp⟩

omit [NeZero n] in
private lemma same_prod {ι : Type} [Fintype ι] {x : Coord} {F G : ι → Form}
    (h : ∀ i, SameDivisorAt n x (F i) (G i)) :
    SameDivisorAt n x (∏ i, F i) (∏ i, G i) := by
  unfold SameDivisorAt at h
  choose A B ha hb hab using h
  refine ⟨∏ i, A i, ∏ i, B i, ?_, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  · intro y hy
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hab i y hy

omit [NeZero n] in
private lemma same_ratio {x : Coord} {F G U V : Form}
    (hF : SameDivisorAt n x F U) (hG : SameDivisorAt n x G V) :
    SameDivisorAt n x (F * V) (G * U) := by
  obtain ⟨A, B, ha, hb, h⟩ := hF
  obtain ⟨D, E, hd, he, k⟩ := hG
  refine ⟨A * E, B * D, ?_, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero ha he
  · rw [eval_mul]
    exact mul_ne_zero hb hd
  · intro y hy
    simp only [eval_mul]
    calc
      _ = (eval y F * eval y A) * (eval y V * eval y E) := by ring
      _ = _ := by rw [h y hy, ← k y hy]; ring

variable (H : Subgroup (Deck n)) [Fintype H]

private noncomputable def orbitProduct (P : Cusp n) : Form :=
  ∏ g : H, tangent P g.val

omit [NeZero n] in
private lemma homogeneous (P : Cusp n) :
    (orbitProduct H P).IsHomogeneous (∑ _ : H, (1 : ℕ)) := by
  apply IsHomogeneous.prod
  intro g _
  exact (isHomogeneous_C_mul_X _ _).sub ((isHomogeneous_C_mul_X _ _).C_mul _)

omit [NeZero n] in
private lemma invariant (P : Cusp n) (h : H) (x : Coord) :
    eval (act h.val x) (orbitProduct H P) = eval x (orbitProduct H P) := by
  unfold orbitProduct
  rw [map_prod, map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulRight h) (fun g : H => eval x (tangent P g.val)))
  apply Finset.prod_congr rfl
  intro g _
  simp only [eval_tangent, act_mul]
  rfl

omit [NeZero n] in
private lemma product_nonzero (P : Cusp n) {x : Coord} (hx : OnFermat n x)
    (hnz : ∀ i, x i ≠ 0) : eval x (orbitProduct H P) ≠ 0 := by
  unfold orbitProduct
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro g _ he
  have hh := (tangent_zero P g.val hx).mp he
  exact mul_ne_zero (phase_ne_zero g.val _) (hnz _) hh.1

private lemma product_order (P : Cusp n) {x : Coord} (hx : OnFermat n x) :
    SameDivisorAt n x (orbitProduct H P) (X (P.σ 0) ^ (n * multiplicity H P x)) := by
  have he := same_prod (fun g : H => tangent_order P g.val hx)
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, Finset.sum_boole] at he
  unfold OMA.S_mo_87546.multiplicity
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact he

private lemma off_cusps : ∃ x : Coord, OnFermat n x ∧ ∀ i, x i ≠ 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : ℂ) (Nat.pos_of_ne_zero (NeZero.ne n))
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow (NeZero.ne n)] at hz
    norm_num at hz
  refine ⟨![1, 1, z], ⟨?_, 0, one_ne_zero⟩, ?_⟩
  · simp [Fin.sum_univ_three, hz]
    ring
  · simp [Fin.forall_fin_succ, hz0]

omit [Fintype H] in
/-- No hypothesis on the three inertia groups is needed for the norm calculation. -/
theorem norm_divisor (P Q : Cusp n) : PrincipalMultiple H P Q n := by
  let _ : Fintype H := Fintype.ofFinite H
  refine ⟨orbitProduct H P, orbitProduct H Q, _, homogeneous H P, homogeneous H Q, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hnz⟩ := off_cusps (n := n)
    exact ⟨x, hx, product_nonzero H P hx hnz, product_nonzero H Q hx hnz⟩
  · intro h x _
    rw [invariant H P h x, invariant H Q h x, mul_comm]
  · intro x hx
    exact same_ratio (product_order H P hx) (product_order H Q hx)

end OMA.FermatNorm

theorem OMA.solution : type_of% @OMA.S_mo_87546.main := by
  intro n hn H _ P Q
  exact ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), OMA.FermatNorm.norm_divisor H P Q⟩
