import OMAStatements.S_mo_403769
import Mathlib

open OMA.S_mo_403769 Polynomial Finset
namespace TodaProof
noncomputable section

variable {R : Type} [CommRing R]

lemma extSw {d : ℕ} (f g : CohBSO d →+* R)
    (h : ∀ k, 2 ≤ k → k ≤ 2*d → f (sw d k) = g (sw d k)) : f = g := by
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro i
  have hi := i.isLt
  simpa [sw, show i.val + 2 ≤ 2*d by omega] using h (i.val+2) (by omega) (by omega)

def shift (n k : ℕ) (w : ℕ → R) (x : R) :=
  ∑ j ∈ range (k+1), (Nat.choose (n-j) (k-j) : R) * w j * x^(k-j)

lemma act (d k : ℕ) (hk : k ≤ 2*d) :
    todaCoaction d (sw d k) = shift (2*d) k (fun j => C (sw d j)) X := by
  match k with
  | 0 => simp [sw, shift]
  | 1 => simp [sw, shift, sum_range_succ, CharTwo.two_eq_zero]
  | k+2 =>
    rw [sw, if_neg (by omega), dif_pos ⟨by omega,hk⟩, todaCoaction, MvPolynomial.aeval_X]
    rfl

lemma triangle (k : ℕ) (f : ℕ → ℕ → R) :
    (∑ j ∈ range (k+1), ∑ i ∈ range (j+1), f i j) =
    ∑ i ∈ range (k+1), ∑ t ∈ range (k-i+1), f i (i+t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => ∑ t ∈ range (k+1-i+1), f i (i+t)),
      sum_range_succ (fun i => f i (k+1)), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show k+1-i = k-i+1 by omega, sum_range_succ _ (k-i+1), show i+(k-i+1)=k+1 by omega]
    · simp

lemma twice (n k : ℕ) (w : ℕ → R) (x y : R) :
    shift n k (fun j => shift n j w x) y = shift n k w (x+y) := by
  unfold shift
  simp only [mul_sum, sum_mul]
  rw [triangle]
  refine sum_congr rfl fun i hi => ?_
  rw [add_pow, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.mp ht
  rw [Nat.add_sub_cancel_left, ← Nat.sub_sub, ← Nat.sub_sub]
  have e := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n-i) (k := k-i) (s := t) (by omega))
  simp only [Nat.cast_mul] at e
  linear_combination - w i * x^t * y^(k-i-t) * e

lemma counit (d : ℕ) (f : CohBSO d) : eval 0 (todaCoaction d f) = f := by
  suffices (evalRingHom 0).comp (todaCoaction d).toRingHom = RingHom.id _ from
    DFunLike.congr_fun this f
  apply extSw
  intro k _ hk
  change eval 0 (todaCoaction d (sw d k)) = sw d k
  rw [act d k hk, shift, sum_range_succ, eval_add]
  have z : ∀ i ∈ range k, eval 0
      ((Nat.choose (2*d-i) (k-i) : Polynomial (CohBSO d)) * C (sw d i) * X^(k-i)) = 0 := by
    intro i hi
    have := mem_range.mp hi
    simp [zero_pow (show k-i ≠ 0 by omega)]
  rw [eval_finsetSum, sum_eq_zero z]
  simp

lemma coassoc (d : ℕ) (f : CohBSO d) :
    (todaCoaction d f).map (todaCoaction d).toRingHom =
    eval₂ ((C (R := Polynomial (CohBSO d))).comp C) (C X + X) (todaCoaction d f) := by
  let a := (todaCoaction d).toRingHom
  let b : Polynomial (CohBSO d) →+* Polynomial (Polynomial (CohBSO d)) :=
    eval₂RingHom (S := Polynomial (Polynomial (CohBSO d)))
      ((C (R := Polynomial (CohBSO d))).comp C) (C X + X)
  suffices (mapRingHom a).comp a = b.comp a from DFunLike.congr_fun this f
  refine extSw (R := Polynomial (Polynomial (CohBSO d))) (d := d) _ _ ?_
  intro k _ hk
  change mapRingHom a (todaCoaction d (sw d k)) = b (todaCoaction d (sw d k))
  rw [act d k hk]
  refine Eq.trans ?_ ((twice (2*d) k (fun i => C (C (sw d i))) (C X) X).trans ?_)
  · unfold shift
    rw [map_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp only [map_mul, map_pow, map_natCast]
    simp [a, act d j (by omega), shift]
  · simp only [shift, map_sum, map_mul, map_natCast, map_pow]
    simp [b]

lemma invol (d : ℕ) (f : CohBSO d) :
    eval X ((todaCoaction d f).map (todaCoaction d).toRingHom) = C f := by
  rw [coassoc]
  generalize he : todaCoaction d f = p
  have h := counit d f
  rw [he] at h
  rw [← h]
  clear he h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, eval_add, map_add, hp, hq]
  | monomial n r => simp [eval₂_monomial, eval_monomial, CharTwo.add_self_eq_zero]

variable [CharP R 2]

lemma oddBin (n k : ℕ) : (Nat.choose (2*n) (2*k+1) : R) = 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp [CharTwo.two_eq_zero]
    | succ k =>
      rw [Nat.mul_succ, Nat.mul_succ]
      simp only [Nat.choose_succ_succ', Nat.cast_add, ih, zero_add]
      rw [show 2*k+2 = 2*(k+1) by omega, ih, add_zero]
      rw [Nat.mul_succ]
      exact CharTwo.add_self_eq_zero _

lemma bin2 (n : ℕ) : (Nat.choose (2*n) 2 : R) = (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ]
    rw [Nat.choose_succ_succ', Nat.choose_succ_succ' (2*n) 1, Nat.cast_add, Nat.cast_add, ih]
    simp [CharTwo.two_eq_zero, add_comm]

lemma two (d : ℕ) (h : 1 ≤ d) :
    todaCoaction d (sw d 2) = C (sw d 2) + (if Odd d then X ^ 2 else 0) := by
  rw [act d 2 (by omega)]
  simp [shift, sum_range_succ, bin2, show sw d 0 = 1 by rfl, show sw d 1 = 0 by rfl]
  rcases Nat.even_or_odd d with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · simp [← two_mul, CharTwo.two_eq_zero]
  · simp [CharTwo.two_eq_zero, add_comm]

lemma three (d : ℕ) (h : 2 ≤ d) : todaCoaction d (sw d 3) = C (sw d 3) := by
  rw [act d 3 (by omega)]
  simp [shift, sum_range_succ, oddBin (R := Polynomial (CohBSO d)) d 1,
    show sw d 1 = 0 by rfl, show 2*d-2 = 2*(d-1) by omega, CharTwo.two_eq_zero]

set_option maxHeartbeats 1200000 in
lemma five (d : ℕ) (h : 3 ≤ d) (ho : Odd d) :
    todaCoaction d (sw d 5) = C (sw d 5) + C (sw d 3) * X^2 := by
  rw [act d 5 (by omega)]
  obtain ⟨k,rfl⟩ := ho
  have e : (Nat.choose (2*(2*k+1)-3) 2 : Polynomial (CohBSO (2*k+1))) = 1 := by
    rw [show 2*(2*k+1)-3 = 2*(2*(k-1)+1)+1 by omega, Nat.choose_succ_succ']
    rw [Nat.cast_add, bin2]
    simp [CharTwo.two_eq_zero]
  simp [shift, sum_range_succ, oddBin (R := Polynomial (CohBSO (2*k+1))) (2*k+1) 2,
    show sw (2*k+1) 1 = 0 by rfl, show 2*(2*k+1)-2 = 2*(2*k) by omega,
    show 2*(2*k+1)-4 = 2*(2*k-1) by omega,
    oddBin (R := Polynomial (CohBSO (2*k+1))) (2*k) 1, e, CharTwo.two_eq_zero]
  exact add_comm _ _

lemma fixed {d : ℕ} (q : CohBSO d →+* Polynomial (CohBSO d))
    (g : Polynomial (CohBSO d)) (hg : g.natDegree ≠ 0)
    (ha : (eval₂RingHom (S := Polynomial (CohBSO d)) C g).comp q =
      (todaCoaction d).toRingHom)
    (f : CohBSO d) (hf : IsTodaInvariant d f) : f = eval 0 (q f) := by
  have e : (q f).comp g = C f := (DFunLike.congr_fun ha f).trans hf
  have m := congrArg natDegree e
  rw [natDegree_comp, natDegree_C] at m
  rw [eq_C_of_natDegree_eq_zero ((Nat.mul_eq_zero.mp m).resolve_right hg), eval_C]
  rw [eq_C_of_natDegree_eq_zero ((Nat.mul_eq_zero.mp m).resolve_right hg), C_comp] at e
  exact C_injective e.symm

lemma invEval {d n : ℕ} (v : Fin n → CohBSO d) (h : ∀ i, IsTodaInvariant d (v i))
    (p : MvPolynomial (Fin n) (ZMod 2)) : IsTodaInvariant d (MvPolynomial.aeval v p) := by
  suffices (todaCoaction d).toRingHom.comp (MvPolynomial.aeval v).toRingHom =
      C.comp (MvPolynomial.aeval v).toRingHom from DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro i
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.aeval_X]
  exact h i

lemma oneCase (f : CohBSO 1) : IsTodaInvariant 1 f ↔
    f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  let q := (MvPolynomial.aeval (R := ZMod 2) (fun _ : Fin (2*1-1) =>
    (X : Polynomial (CohBSO 1)))).toRingHom
  constructor
  · intro hf
    have e : (evalRingHom 0).comp q =
        (MvPolynomial.C (σ := Fin (2*1-1))).comp MvPolynomial.constantCoeff := by
      apply extSw (d := 1)
      intro k a b
      interval_cases k
      simp [q, sw]
    refine (fixed q (C (sw 1 2) + X^2) ?_ ?_ f hf).trans (DFunLike.congr_fun e f)
    · rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp
    · refine extSw (d := 1) (R := Polynomial (CohBSO 1)) _ _ ?_
      intro k a b
      interval_cases k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [two 1 (by decide), if_pos (by decide)]
      simp [q, sw]
  · intro h
    rw [h]
    unfold IsTodaInvariant
    exact DFunLike.congr_fun (show (todaCoaction 1).toRingHom.comp MvPolynomial.C =
      C.comp MvPolynomial.C from Subsingleton.elim _ _) _

lemma four : todaCoaction 2 (sw 2 4) =
    (X^4 + C (sw 2 2)*X^2 + C (sw 2 3)*X + C (sw 2 4)) := by
  rw [act 2 4 (by decide)]
  norm_num [shift, sum_range_succ, Nat.choose, show sw 2 1 = 0 by rfl, show sw 2 0 = 1 by rfl]

lemma twoCase (f : CohBSO 2) : IsTodaInvariant 2 f ↔
    ∃ p : MvPolynomial (Fin 2) (ZMod 2),
      f = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then sw 2 2 else sw 2 3) p := by
  let v := fun i : Fin 2 => if i = 0 then sw 2 2 else sw 2 3
  have t : todaCoaction 2 (sw 2 2) = C (sw 2 2) := by simp [two 2 (by decide)]
  constructor
  · intro hf
    let u := fun i : Fin (2*2-1) => if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))
      else if i = 1 then MvPolynomial.X 1 else 0
    let q := (MvPolynomial.aeval (R := ZMod 2) (fun i : Fin (2*2-1) =>
      if i = 0 then C (sw 2 2) else if i = 1 then C (sw 2 3) else X)).toRingHom
    have e : (evalRingHom 0).comp q =
        (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.aeval u).toRingHom := by
      apply extSw (d := 2)
      intro k a b
      interval_cases k <;> norm_num [q, u, v, sw]
    refine ⟨MvPolynomial.aeval u f, (fixed q (todaCoaction 2 (sw 2 4)) ?_ ?_ f hf).trans
      (DFunLike.congr_fun e f)⟩
    · intro h
      have z := congrArg (fun p : Polynomial (CohBSO 2) => p.coeff 4) (eq_C_of_natDegree_eq_zero h)
      rw [four] at z
      norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at z
    · refine extSw (d := 2) (R := Polynomial (CohBSO 2)) _ _ ?_
      intro k a b
      interval_cases k <;> simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, t, three 2 (by decide)] <;> norm_num [q, sw]
  · rintro ⟨p,rfl⟩
    apply invEval
    intro i
    split
    · exact t
    · exact three 2 (by decide)

lemma four3 : todaCoaction 3 (sw 3 4) = X^4 + C (sw 3 3)*X + C (sw 3 4) := by
  rw [act 3 4 (by decide)]
  norm_num [shift, sum_range_succ, Nat.choose, show sw 3 1 = 0 by rfl, show sw 3 0 = 1 by rfl]
  grind

lemma six3 : todaCoaction 3 (sw 3 6) =
    X^6 + C (sw 3 2)*X^4 + C (sw 3 3)*X^3 + C (sw 3 4)*X^2 + C (sw 3 5)*X + C (sw 3 6) := by
  rw [act 3 6 (by decide)]
  norm_num [shift, sum_range_succ, Nat.choose, show sw 3 1 = 0 by rfl, show sw 3 0 = 1 by rfl]

set_option maxHeartbeats 1600000 in
lemma gens (i : Fin 6) : IsTodaInvariant 3 (bpso6Gen i) := by
  have h : Odd 3 := by decide
  unfold IsTodaInvariant
  fin_cases i <;> simp [bpso6Gen, two 3 (by decide), three 3 (by decide), four3,
    five 3 (by decide) h, six3, h] <;> grind

lemma rel : bpso6Gen 4 ^ 2 + bpso6Gen 1 ^ 2 * bpso6Gen 5 + bpso6Gen 2 ^ 2 * bpso6Gen 3 = 0 := by
  simp [bpso6Gen]
  grind

lemma independent (p : MvPolynomial (Fin 4) (ZMod 2)) :
    bpso6Gen 4 ≠ MvPolynomial.aeval (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => bpso6Gen 1
      | ⟨1, _⟩ => bpso6Gen 2
      | ⟨2, _⟩ => bpso6Gen 3
      | ⟨3, _⟩ => bpso6Gen 5) p := by
  let v := fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => bpso6Gen 1
    | ⟨1, _⟩ => bpso6Gen 2
    | ⟨2, _⟩ => bpso6Gen 3
    | ⟨3, _⟩ => bpso6Gen 5
  let a := fun x : DualNumber (ZMod 2) => MvPolynomial.aeval (R := ZMod 2)
    (fun i : Fin (2*3-1) => if i.val = 1 then 1 else if i.val = 4 then x else 0)
  have e : (a DualNumber.eps).comp (MvPolynomial.aeval v) =
      (a 0).comp (MvPolynomial.aeval v) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> norm_num [v, a, bpso6Gen, sw, DualNumber.eps_pow_two]
  intro h
  have t : a DualNumber.eps (bpso6Gen 4) = a 0 (bpso6Gen 4) := by
    rw [h]
    exact DFunLike.congr_fun e p
  norm_num [a, bpso6Gen, sw] at t
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg TrivSqZeroExt.snd t)

end
end TodaProof
open TodaProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_403769.main := by
  refine ⟨fun d f => ⟨counit d f, coassoc d f, invol d f⟩,
    ⟨?_, three, ?_⟩, ⟨oneCase, twoCase⟩, gens, rel, ?_, ?_⟩
  · intro d hd
    refine ⟨two d hd, ?_⟩
    unfold IsTodaInvariant
    rw [two d hd]
    simp [← Nat.not_odd_iff_even]
  · intro d hd ho
    refine ⟨five d hd ho, ?_⟩
    unfold IsTodaInvariant
    rw [map_add, map_mul, five d hd ho, two d (by omega), if_pos ho, three d (by omega),
      map_add, map_mul]
    grind
  · let a := MvPolynomial.aeval (R := ZMod 2) bpso6Gen
    have e : todaIdealBPSO6 ≤ RingHom.ker a.toRingHom := by
      rw [todaIdealBPSO6, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [RingHom.mem_ker, a, rel, show bpso6Gen 0 = 0 by rfl]
    refine ⟨Ideal.Quotient.liftₐ todaIdealBPSO6 a (fun x hx => e hx), ?_, ?_⟩
    · intro i
      exact MvPolynomial.aeval_X bpso6Gen i
    · intro z
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact invEval bpso6Gen gens p
  · rintro ⟨p,h⟩
    exact independent p h
