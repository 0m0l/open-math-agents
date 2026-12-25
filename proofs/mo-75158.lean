import OMAStatements.S_mo_75158
import Mathlib

open Polynomial OMA.S_mo_75158

namespace OMA_Helpers

lemma ab (t : ℂ) (h : t^4 + 1 = 0) : 1 + 3*t^2 ≠ 0 := by
  intro e
  apply one_ne_zero (α := ℂ)
  linear_combination 9/10*h - (3*t^2-1)/10*e

lemma bd : branchData := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num [branch]⟩
  · intro t y h
    unfold branch at h
    by_contra! e
    obtain ⟨d,f⟩ := e
    have r : (t^4+1)*(y^2-1)*(y^2+1) = 0 := by
      linear_combination y/2*f - h
    rcases mul_eq_zero.mp r with r|r
    · rcases mul_eq_zero.mp r with a|r
      · rw [a, zero_mul, zero_add] at h
        have z : y = 0 := by simpa using (mul_eq_zero.mp h).resolve_left (ab t a)
        subst y
        norm_num at d
        simp_all
      · have u : 2*t^4+3*t^2+3 = 0 := by
          linear_combination h - ((t^4+1)*(y^2+1)+(1+3*t^2))*r
        have v : 8*t^3+6*t = 0 := by
          linear_combination d - (4*t^3*(y^2+1)+6*t)*r
        grind
    · have u : 2*t^4-3*t^2+1 = 0 := by
        linear_combination h - ((t^4+1)*(y^2-1)+(1+3*t^2))*r
      have v : 8*t^3-6*t = 0 := by
        linear_combination d - (4*t^3*(y^2-1)+6*t)*r
      grind
  · intro y h e
    simp at e
    simp [e] at h
  · intros
    unfold branch
    ring
  · rintro t y (rfl|rfl) (rfl|rfl) <;> norm_num

lemma roots (f : ℂ[X]) (h : f ≠ 0) : {t | f.eval t = 0}.Finite :=
  finite_setOfPred_isRoot h

lemma graph (n : ℕ) (hn : n ≠ 0) :
    (p n).natDegree = n ∧ (q n).natDegree ≤ n ∧
    (p n).eval 1 ≠ 0 ∧ (q n).eval 1 = 1 ∧
    (∀ t, (p n).eval t ≠ 0 ∨ (q n).eval t ≠ 0) ∧
    (∀ t, (p n).eval (-t) * (q n).eval t =
    -((p n).eval t * (q n).eval (-t))) := by
  by_cases e : Even n
  · simp [p,q,hn,e,e.neg_pow]
    grind [zero_pow]
  · simp [p,q,hn,e,(Nat.not_even_iff_odd.mp e).neg_pow]

noncomputable def res (a b c : ℂ[X]) :=
  (a * derivative c - c * derivative a)^2 -
  (a * derivative b - b * derivative a)*(b * derivative c - c * derivative b)

lemma rn (P Q : ℂ[X]) (hp : P.eval 1 ≠ 0) (hq : Q.eval 1 = 1) :
    res (A*P^4) (B*P^2*Q^2) (A*Q^4) ≠ 0 := by
  intro e
  have h := congrArg (eval (1 : ℂ)) e
  simp [res,A,B,derivative_mul,derivative_pow,hq] at h
  have z : 16 * (P.eval 1)^8 = 0 := by
    linear_combination h
  simp [hp] at z

lemma elim (a b c u v w z : ℂ) (h : a*z^2+b*z+c = 0)
    (d : u*z^2+v*z+w = 0) :
    (a*w-c*u)^2-(a*v-b*u)*(b*w-c*v) = 0 := by
  have hc : c = -(a*z^2+b*z) := by linear_combination h
  have hw : w = -(u*z^2+v*z) := by linear_combination d
  rw [hc,hw]
  ring

lemma fin (a b c : ℂ) (h : a ≠ 0 ∨ c ≠ 0) :
    {k : ℕ | a*((k : ℂ)^2)^2+b*(k : ℂ)^2+c = 0}.Finite := by
  let f : ℂ[X] := C a * X^4 + C b * X^2 + C c
  have hf : f ≠ 0 := by
    intro e
    have u := congrArg (fun g : ℂ[X] => g.coeff 4) e
    have v := congrArg (eval (0 : ℂ)) e
    simp [f,coeff_X_pow] at u v
    tauto
  have r := (roots f hf).preimage (Nat.cast_injective (R := ℂ)).injOn
  simpa [Set.preimage,f,← pow_mul] using r

lemma da : A.natDegree = 4 := by
  simpa [A] using (natDegree_X_pow_add_C (R := ℂ) (n := 4) (r := 1))

lemma deg (n k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0) :
    (restricted n k).natDegree = 4*n+4 := by
  obtain ⟨hp,hq,_⟩ := graph n hn
  have ha : A.natDegree = 4 := da
  have hb : B.natDegree ≤ 2 := by
    unfold B
    compute_degree
  have hu : (C (k : ℂ) * p n).natDegree = n := by
    rw [natDegree_C_mul (by exact_mod_cast hk),hp]
  have hq' : (q n).natDegree < n := by
    by_cases h : Even n
    · simp [q,hn,h]
      obtain ⟨m,hm⟩ := h
      omega
    · simp [q,hn,h,Nat.pos_of_ne_zero hn]
  have hi : ((C (k : ℂ) * p n)^4 + q n ^ 4).natDegree = 4*n := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, hu]
    rw [natDegree_pow,natDegree_pow,hu]
    omega
  have hj : (A * ((C (k : ℂ) * p n)^4 + q n ^ 4)).natDegree = 4*n+4 := by
    rw [natDegree_mul (by intro e; simp [e] at ha)
      (by intro e; rw [e,natDegree_zero] at hi; omega), ha,hi]
    omega
  unfold restricted
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hj
  rw [hj]
  apply lt_of_le_of_lt (natDegree_mul_le)
  apply lt_of_le_of_lt (Nat.add_le_add natDegree_mul_le le_rfl)
  rw [natDegree_pow,natDegree_pow,hu]
  omega

lemma finiteBad (n : ℕ) : {k : ℕ | ¬goodGraph n k}.Finite := by
  by_cases hn : n = 0
  · subst n
    apply (Set.finite_singleton 0).subset
    intro k h
    by_contra hk
    apply h
    have e : restricted 0 k = A := by simp [restricted,p,q]
    refine ⟨Nat.pos_of_ne_zero hk, by simp [p,q], by simp [q], by simp [p], ?_, ?_⟩
    · simp [e, da]
    rw [e]
    intro t ht
    simp [A,derivative_pow]
    grind [A,eval_add,eval_pow,eval_X,eval_one]
  obtain ⟨hp,hq,u,v,w,l⟩ := graph n hn
  let a := A * p n ^ 4
  let b := B * p n ^ 2 * q n ^ 2
  let c := A * q n ^ 4
  let S (t : ℂ) := {k : ℕ | (restricted n k).eval t = 0 ∧
    (derivative (restricted n k)).eval t = 0}
  have eq (k : ℕ) : restricted n k =
      a*C (((k : ℂ)^2)^2) + b*C ((k : ℂ)^2) + c := by
    unfold restricted a b c
    rw [map_pow,map_pow]
    ring
  have pair (t : ℂ) (k : ℕ) (h : k ∈ S t) :
      a.eval t*((k : ℂ)^2)^2+b.eval t*(k : ℂ)^2+c.eval t = 0 ∧
      (derivative a).eval t*((k : ℂ)^2)^2+(derivative b).eval t*(k : ℂ)^2+
        (derivative c).eval t = 0 := by
    simpa only [S, Set.mem_ofPred_eq, eq k, derivative_add, derivative_mul,
      derivative_C, mul_zero, add_zero, eval_add, eval_mul, eval_C] using h
  have fs (t : ℂ) : (S t).Finite := by
    by_cases h : A.eval t = 0
    · have hd : (derivative A).eval t ≠ 0 := by
        simp [A] at h
        simp [A,derivative_pow]
        grind
      apply (fin ((derivative a).eval t) ((derivative b).eval t)
        ((derivative c).eval t) ?_).subset (fun k hk => (pair t k hk).2)
      simpa [a,c,derivative_mul,h,hd] using w t
    · apply (fin (a.eval t) (b.eval t) (c.eval t) ?_).subset (fun k hk => (pair t k hk).1)
      simpa [a,c,h] using w t
  have fr := roots (res a b c) (rn _ _ u v)
  apply (Set.Finite.insert 0 (fr.biUnion (t := S) (fun t _ => fs t))).subset
  intro k hk
  by_cases h : k = 0
  · exact Or.inl h
  by_contra he
  apply hk
  refine ⟨Nat.pos_of_ne_zero h, by omega, w,l,deg n k hn h, ?_⟩
  intro t ht dt
  have m : k ∈ S t := ⟨ht,dt⟩
  obtain ⟨x,y⟩ := pair t k m
  apply he
  right
  refine Set.mem_biUnion ?_ m
  simp only [Set.mem_ofPred_eq,res,eval_sub,eval_mul,eval_pow]
  exact elim _ _ _ _ _ _ _ x y

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_75158.main := by
  refine ⟨bd, finiteBad, fun s => ?_⟩
  have e : (∃ g : ℕ, s = 2*(g : ℤ) - 2) ↔ Even s ∧ -2 ≤ s := by
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨(g : ℤ)-1, by ring⟩, by omega⟩
    · rintro ⟨⟨z,h⟩,hs⟩
      exact ⟨(z+1).toNat, by omega⟩
  refine ⟨e, ?_⟩
  rw [← e]
  constructor
  · rintro (⟨h,_⟩|⟨n,k,h,_⟩)
    · exact ⟨0, by omega⟩
    · exact ⟨n+1, by omega⟩
  · rintro ⟨_|n,h⟩
    · left
      exact ⟨by omega, fun y => by unfold branch; ring⟩
    obtain ⟨k,_,hk⟩ := Set.infinite_univ.exists_notMem_finite (finiteBad n)
    exact Or.inr ⟨n,k,by omega,not_not.mp hk⟩
