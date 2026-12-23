import OMAStatements.S_mo_75158

/-!
# All even squares from −2 up on one Enriques surface
Source: https://mathoverflow.net/questions/75158/selfintersection-of-curves-inside
Credit: @Cameron-Lyons

For smooth connected complex curves the answer is exactly the even
integers ≥ −2. The necessity is the adjunction observation in the
comments by J. C. Ottem and N. D. Elkies. The canonical bundle is
torsion, hence D² = 2g − 2. Here is a uniform explicit construction
for sufficiency, with rational coefficients even for the curves.

On Q = ℙ¹ × ℙ¹ use the (4,4) homogenization of
  F = (t⁴+1)(y⁴+1) + (1+3t²)y².
The lemma smooth checks that this is a smooth branch divisor,
including the reciprocal t chart at infinity. The reciprocal y chart
has identical equation. Simultaneous negation preserves it and avoids
branching at all four fixed corners. The double cover X given by
w² = 2F, with w a fiber coordinate of O(2,2), is a smooth K3.
Indeed the canonical bundle formula gives K_X = 0, and the
pushforward O ⊕ O(−2,−2) gives h⁰ = 1 and h¹ = 0. The lift
(t,y,w) ↦ (−t,−y,−w) acts freely as the natural sign action on
O(2,2) is trivial on each fixed fiber before multiplication by −1.
The quotient S is Enriques by the standard K3 cover characterization
(Horikawa model, see Creutz and Viray, On Brauer groups of double
covers of ruled surfaces, section on Enriques surfaces).

At t=1 the cover splits as two sections. Either section is a smooth
rational curve disjoint from its translate over t=−1. Hence its image
is a smooth rational curve on S and has square −2.

For n ≥ 0 take the graph of y=k p(t)/q(t) in Q as in the statement.
For any goodGraph parameter the pair is base-point-free, also at
infinity by the degree check. Its ratio is odd, and the graph is a
smooth invariant copy of ℙ¹ of bidegree (n,1). The restriction of 2F
has 4n+4 simple zeros with none at infinity. Its inverse image is
therefore smooth and connected (a branched double cover). It descends
étale locally to a smooth connected curve on S. Since both finite maps
have degree two, the self-intersection on S equals the square of the
graph on Q, namely 2n. This is one fixed surface for the entire range.

Lean checks the explicit algebraic criteria above and the arithmetic
of adjunction. The cover facts, divisor geometry and intersection
formulas just given are the geometric interpretation. For n positive,
write a=t⁴+1, b=1+3t², N=p², V=q², u=k² N, v=V. Elimination of a
multiple root of a(u²+v²)+buv forces a zero of
  (ab'−ba')² N²V² − a²(b²−4a²)(N'V−NV')².
This polynomial is nonzero by evaluation at the split fiber t=1.
Only finitely many parameters can lie over these zeros, as checked
below. The constant map for n=0 is treated separately.
-/

namespace OMA.S_mo_75158

open Function Set Polynomial
open scoped Classical BigOperators

noncomputable section

/-! ## The branch divisor and the four fixed points -/

lemma simpleA (t : ℂ) (ha : t^4+1 = 0) : 4*t^3 ≠ 0 := by
  have ht : t ≠ 0 := by rintro rfl; norm_num at ha
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)

lemma separate (t : ℂ) (ha : t^4+1 = 0) : 1+3*t^2 ≠ 0 := by
  intro hb
  have h : (10 : ℂ) = 0 := by linear_combination 9 * ha - (3*t^2-1) * hb
  norm_num at h

lemma smoothAux (t z : ℂ) (hz : z^2 = 1)
    (h : 2*(t^4+1)+(1+3*t^2)*z = 0)
    (ht : 4*t^3*(1+1)+6*t*z = 0) : False := by
  have hz' := sq_eq_one_iff.mp hz
  by_cases h0 : t = 0
  · rcases hz' with rfl | rfl <;> norm_num [h0] at h
  have hu : 4*t^2+3*z = 0 := by
    apply (mul_eq_zero.mp (show 2*t*(4*t^2+3*z) = 0 by linear_combination ht)).resolve_left
    exact mul_ne_zero (by norm_num) h0
  have hv : 7+8*z = 0 := by
    linear_combination 8*h - (4*t^2+3*z)*hu + 9*hz
  rcases hz' with rfl | rfl <;> norm_num at hv

lemma smooth : branchData := by
  refine ⟨?_, simpleA, ?_, ?_, by norm_num [branch]⟩
  · intro t y h
    unfold branch at h
    by_contra! han
    obtain ⟨ht, hy⟩ := han
    by_cases hy0 : y = 0
    · subst y
      simp at h ht
      simp [ht] at h
    have hu : 2*(t^4+1)*y^2 + (1+3*t^2) = 0 := by
      apply (mul_eq_zero.mp (show 2*y*(2*(t^4+1)*y^2 + (1+3*t^2)) = 0 by
        linear_combination hy)).resolve_left
      exact mul_ne_zero (by norm_num) hy0
    have ha : t^4+1 ≠ 0 := by
      intro ha
      rw [ha, mul_zero, zero_mul, zero_add] at hu
      exact separate t ha hu
    have h4 := (mul_eq_zero.mp (show (t^4+1)*(y^4-1) = 0 by
      linear_combination y^2 * hu - h)).resolve_left ha
    rw [sub_eq_zero] at h4
    rw [h4] at ht
    apply smoothAux t (y^2) _ _ ht
    · rw [← pow_mul]; exact h4
    · linear_combination y^2 * hu - 2*(t^4+1)*h4
  · intros; unfold branch; ring
  · rintro t y (rfl | rfl) (rfl | rfl) <;> norm_num

/-! ## Odd rational functions with prescribed degree -/

lemma mapFacts (n : ℕ) (hn : n ≠ 0) :
    (p n).natDegree = n ∧ (q n).natDegree < n ∧
    (∀ t, (p n).eval t ≠ 0 ∨ (q n).eval t ≠ 0) ∧
    ∀ t, (p n).eval (-t) * (q n).eval t =
      -((p n).eval t * (q n).eval (-t)) := by
  by_cases he : Even n
  · have hn' : 1 < n := by obtain ⟨m,hm⟩ := he; omega
    simp only [p, q, if_neg hn, if_pos he, if_pos (And.intro hn he),
      natDegree_X_pow_add_C, natDegree_X, eval_add, eval_X, eval_pow, eval_C]
    refine ⟨trivial, hn', ?_, ?_⟩
    · intro t
      by_cases ht : t = 0
      · left; simp [ht, zero_pow hn]
      · exact Or.inr ht
    · intro t
      rw [he.neg_pow]
      ring
  · have ho := Nat.not_even_iff_odd.mp he
    simp [p,q,hn,he,ho.neg_pow,Nat.pos_of_ne_zero hn]

lemma away (n : ℕ) (hn : n ≠ 0) (t : ℂ) (ha : t^4+1 = 0) :
    (p n).eval t ≠ 0 ∧ (q n).eval t ≠ 0 := by
  have ht : t ≠ 0 := by intro ht; simp [ht] at ha
  by_cases he : Even n
  · simp only [p,q, if_neg hn, if_pos he, if_pos (And.intro hn he),
      eval_add,eval_X,eval_pow,eval_C]
    refine ⟨?_, ht⟩
    intro heq
    have h₁ : t^n = -2 := eq_neg_of_add_eq_zero_left heq
    have h₂ : t^4 = -1 := eq_neg_of_add_eq_zero_left ha
    have h₃ : (t^n)^4 = (t^4)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    rw [h₁,h₂,he.neg_one_pow] at h₃
    norm_num at h₃
  · simp [p,q,hn,he,pow_ne_zero n ht]

lemma degA : A.natDegree = 4 := by
  simpa [A] using (natDegree_X_pow_add_C (R := ℂ) (n := 4) (r := 1))

lemma degB : B.natDegree = 2 := by
  have hb : (C 3 * X^2 : ℂ[X]).natDegree = 2 := by
    rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
  unfold B
  rw [natDegree_add_eq_right_of_natDegree_lt, hb]
  rw [natDegree_one, hb]
  decide

lemma fullDegree (n : ℕ) (hn : n ≠ 0) (k : ℂ) (hk : k ≠ 0) :
    (restricted n k).natDegree = 4*n+4 := by
  obtain ⟨hp,hq,-⟩ := mapFacts n hn
  have he : ((C k*p n)^4+q n^4).natDegree = 4*n := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, natDegree_C_mul hk, hp]
    rw [natDegree_pow, natDegree_pow, natDegree_C_mul hk, hp]
    omega
  have hu : (A * ((C k*p n)^4+q n^4)).natDegree = 4*n+4 := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by rw [degA]; decide))
      (ne_zero_of_natDegree_gt (n := 0) (by rw [he]; omega)), degA, he, Nat.add_comm]
  unfold restricted
  rw [natDegree_add_eq_left_of_natDegree_lt, hu]
  apply lt_of_le_of_lt natDegree_mul_le
  apply lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _)
  rw [degB, natDegree_pow, natDegree_pow, natDegree_C_mul hk, hp, hu]
  omega

/-! ## Eliminating a multiple root -/

lemma eliminate (a b da db u v du dv : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : a*(u^2+v^2)+b*u*v=0)
    (hd : da*(u^2+v^2)+a*(2*u*du+2*v*dv)+db*u*v+b*du*v+b*u*dv=0) :
    (a*db-b*da)^2*u^2*v^2 = a^2*(b^2-4*a^2)*(du*v-u*dv)^2 := by
  have he : (a*db-b*da)*(u*v)^2 = -(a^2*(u^2-v^2)*(du*v-u*dv)) := by
    linear_combination a*u*v*hd - (da*u*v+a*(du*v+u*dv))*h
  have hf : a^2*(u^2-v^2)^2 = (b^2-4*a^2)*u^2*v^2 := by
    linear_combination (a*(u^2+v^2)-b*u*v)*h
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hu hv))
  calc
    _ = ((a*db-b*da)*(u*v)^2)^2 := by ring
    _ = a^2*(a^2*(u^2-v^2)^2)*(du*v-u*dv)^2 := by rw [he]; ring
    _ = _ := by rw [hf]; ring

/-! ## A nonzero polynomial independent of the parameter -/

def N (n : ℕ) : ℂ[X] := p n ^ 2
def V (n : ℕ) : ℂ[X] := q n ^ 2
def U (n : ℕ) (k : ℂ) : ℂ[X] := C (k^2) * N n

def critical (n : ℕ) : ℂ[X] :=
  (A*derivative B-B*derivative A)^2*N n^2*V n^2 -
  A^2*(B^2-4*A^2)*(derivative (N n)*V n-N n*derivative (V n))^2

lemma normalize (n : ℕ) (k : ℂ) :
    restricted n k = A * (U n k ^ 2 + V n ^ 2) + B * U n k * V n := by
  unfold restricted U N V
  rw [map_pow]
  ring

lemma nontrivialCritical (n : ℕ) (hn : n ≠ 0) : critical n ≠ 0 := by
  have hp : (N n).eval 1 ≠ 0 := by
    by_cases he : Even n <;> norm_num [N,p,hn,he]
  have hq : (V n).eval 1 ≠ 0 := by
    by_cases he : Even n <;> norm_num [V,q,hn,he]
  intro heq
  have h := congrArg (fun f : ℂ[X] => f.eval 1) heq
  norm_num [critical,A,B,derivative_mul,derivative_pow] at h
  tauto

lemma rootEquation (n : ℕ) (k t : ℂ) (hr : (restricted n k).eval t = 0) :
    A.eval t * ((U n k).eval t ^ 2 + (V n).eval t ^ 2) +
      B.eval t * (U n k).eval t * (V n).eval t = 0 := by
  simpa only [normalize, eval_mul, eval_pow, eval_add] using hr

lemma rootNonzero (n : ℕ) (hn : n ≠ 0) (k t : ℂ) (hk : k ≠ 0)
    (hr : (restricted n k).eval t = 0) :
    A.eval t ≠ 0 ∧ (U n k).eval t ≠ 0 ∧ (V n).eval t ≠ 0 := by
  have h := rootEquation n k t hr
  have hA : A.eval t ≠ 0 := by
    intro ha
    rw [ha, zero_mul, zero_add] at h
    simp only [A,eval_add,eval_pow,eval_X,eval_one] at ha
    obtain ⟨hp,hq⟩ := away n hn t ha
    have hb := separate t ha
    simp [B,U,N,V,hb,hk,hp,hq] at h
  have hc : (U n k).eval t ≠ 0 ∨ (V n).eval t ≠ 0 := by
    simpa [U,N,V,hk] using (mapFacts n hn).2.2.1 t
  refine ⟨hA,?_,?_⟩
  · intro hu
    have hv := hc.resolve_left (not_not.mpr hu)
    simp [hu,hv,hA] at h
  · intro hv
    have hu := hc.resolve_right (not_not.mpr hv)
    simp [hu,hv,hA] at h

lemma differentiate (a b u v : ℂ[X]) (t : ℂ)
    (hd : (derivative (a*(u^2+v^2)+b*u*v)).eval t = 0) :
    (derivative a).eval t*(u.eval t^2+v.eval t^2) +
    a.eval t*(2*u.eval t*(derivative u).eval t+2*v.eval t*(derivative v).eval t) +
    (derivative b).eval t*u.eval t*v.eval t+b.eval t*(derivative u).eval t*v.eval t+
    b.eval t*u.eval t*(derivative v).eval t=0 := by
  simp only [derivative_mul,derivative_add,derivative_pow,eval_mul,eval_add,eval_C,eval_pow,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  linear_combination hd

lemma criticalRoot (n : ℕ) (hn : n ≠ 0) (k t : ℂ) (hk : k ≠ 0)
    (hr : (restricted n k).eval t = 0)
    (hd : (derivative (restricted n k)).eval t = 0) : (critical n).IsRoot t := by
  obtain ⟨-,hu,hv⟩ := rootNonzero n hn k t hk hr
  rw [normalize] at hd
  have h := eliminate _ _ _ _ _ _ _ _ hu hv (rootEquation n k t hr)
    (differentiate _ _ _ _ t hd)
  simp only [U, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C] at h
  rw [IsRoot.def]
  simp only [critical,eval_mul,eval_sub,eval_pow,eval_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero 4 hk)
  rw [mul_zero]
  linear_combination h

/-! ## Finitely many exceptional parameters -/

def pencil (n : ℕ) (t : ℂ) : ℂ[X] :=
  C (A.eval t * (N n).eval t ^ 2) * X^4 +
  C (B.eval t * (N n).eval t * (V n).eval t) * X^2 +
  C (A.eval t * (V n).eval t ^ 2)

lemma parameterRoot (n : ℕ) (k t : ℂ) (hr : (restricted n k).eval t = 0) :
    (pencil n t).IsRoot k := by
  have h := rootEquation n k t hr
  simp only [U,eval_C,eval_mul] at h
  simp only [IsRoot.def,pencil,eval_mul,eval_add,eval_pow,eval_X,eval_C]
  linear_combination h

lemma finiteParameters (n : ℕ) (hn : n ≠ 0) :
    {k : ℂ | ∃ t : ℂ, k ≠ 0 ∧ (restricted n k).eval t = 0 ∧
      (derivative (restricted n k)).eval t = 0}.Finite := by
  let S := {t : ℂ | (critical n).IsRoot t ∧ A.eval t ≠ 0 ∧ (V n).eval t ≠ 0}
  have hS : S.Finite :=
    (finite_setOfPred_isRoot (nontrivialCritical n hn)).subset fun _ h => h.1
  have hf : ∀ t ∈ S, {k : ℂ | (pencil n t).IsRoot k}.Finite := by
    rintro t ⟨-,ha,hv⟩
    apply finite_setOfPred_isRoot
    intro h
    have h' := congrArg (fun f : ℂ[X] => f.eval 0) h
    simp [pencil,ha,hv] at h'
  apply (hS.biUnion hf).subset
  rintro k ⟨t,hk,hr,hd⟩
  obtain ⟨ha,-,hv⟩ := rootNonzero n hn k t hk hr
  exact mem_biUnion (x := t) ⟨criticalRoot n hn k t hk hr hd,ha,hv⟩ (parameterRoot n k t hr)

lemma constantGraph (k : ℕ) (hk : 0 < k) : goodGraph 0 k := by
  have he : restricted 0 k = A := by simp [restricted,p,q]
  unfold goodGraph
  rw [he, degA]
  refine ⟨hk, by simp [p,q], by simp [q], by simp [p,q], rfl, ?_⟩
  intro t
  simpa [A,derivative_pow] using simpleA t

/-! ## All self-intersection numbers -/

lemma allButFinite (n : ℕ) : {k : ℕ | ¬goodGraph n k}.Finite := by
  by_cases hn : n = 0
  · subst n
    apply (finite_singleton 0).subset
    intro k hb
    by_contra hk
    exact hb (constantGraph k (Nat.pos_of_ne_zero hk))
  have hf := (finiteParameters n hn).preimage
    (Nat.cast_injective (R := ℂ)).injOn
  apply (hf.insert 0).subset
  intro k hb
  by_cases hk : k = 0
  · exact Or.inl hk
  right
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  obtain ⟨hp,hq,hc',hs⟩ := mapFacts n hn
  by_contra h
  apply hb
  refine ⟨Nat.pos_of_ne_zero hk,by rw [hp,max_eq_left hq.le],hc',hs,
    fullDegree n hn k hc,?_⟩
  exact fun t hr hd => h ⟨t,hc,hr,hd⟩

lemma realizes (s : ℤ) : attained s ↔ Even s ∧ -2 ≤ s := by
  rw [Int.even_iff]
  constructor
  · rintro (⟨he,-⟩ | ⟨n,k,he,-⟩) <;> omega
  · rintro ⟨he,hl⟩
    by_cases h : s = -2
    · exact Or.inl ⟨h,fun y => by unfold branch; ring⟩
    let n := (s / 2).toNat
    obtain ⟨k,hk⟩ := (allButFinite n).exists_notMem
    exact Or.inr ⟨n,k,by dsimp [n]; omega,not_not.mp hk⟩

end

end OMA.S_mo_75158

open OMA.S_mo_75158

theorem OMA.solution : type_of% @OMA.S_mo_75158.main := by
  refine ⟨smooth, allButFinite, fun s => ⟨?_, realizes s⟩⟩
  rw [Int.even_iff]
  constructor
  · rintro ⟨g,hg⟩
    omega
  · intro h
    exact ⟨(s/2+1).toNat, by omega⟩
