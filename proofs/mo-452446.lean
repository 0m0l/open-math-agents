import OMAStatements.S_mo_452446

/-!
Source: https://mathoverflow.net/questions/452446
Credit: @Cameron-Lyons (Codex)

The entire line works, including the point at infinity and the collisions
(for rigidity and the tangent test). For the endomorphisms, independent
motions of the fixed points give a single common line of defect matrices.
Three nonzero defects are impossible by quadratic interpolation. At
least 2g−1 sample points remain, forcing polynomial identities and then
a common scalar in both Hodge blocks. Integrality recovers the integer.
-/

namespace OMA.S_mo_452446
noncomputable section
open Module Polynomial
open scoped Classical

variable {n g : ℕ}

open TrivSqZeroExt in
private theorem liftMotion (R : Type) [CommRing R] [Algebra R ℂ] [Algebra.FormallySmooth R ℂ]
    (f : R →+* DualNumber ℂ) (h : ∀ r, (f r).fst = algebraMap R ℂ r) :
    ∃ D : Motion, ∀ r, D.d (algebraMap R ℂ r) = (f r).snd := by
  let : Algebra R (DualNumber ℂ) := f.toAlgebra
  let π : DualNumber ℂ →ₐ[R] ℂ :=
    { (fstHom ℚ ℂ ℂ).toRingHom with commutes' := h }
  have hs : Function.Surjective π := fun z => ⟨inl z, rfl⟩
  have hk : IsNilpotent (RingHom.ker (π : DualNumber ℂ →+* ℂ)) := by
    refine ⟨2, ?_⟩
    change RingHom.ker (π : DualNumber ℂ →+* ℂ) ^ 2 = ⊥
    refine (pow_two (RingHom.ker (π : DualNumber ℂ →+* ℂ))).trans ?_
    apply eq_bot_iff.mpr
    refine Ideal.mul_le.mpr ?_
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · change x.fst * y.fst = 0
      rw [hx, zero_mul]
    · rw [DualNumber.snd_mul, hx, hy]
      simp
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℂ) π hs hk
  have hl : ∀ x, (l x).fst = x :=
    fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R ℂ) π hs hk x
  refine ⟨⟨fun x => (l x).snd, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [map_add]
    rfl
  · intro x y
    rw [map_mul, DualNumber.snd_mul, hl, hl]
  · intro r
    change (l (algebraMap R ℂ r)).snd = _
    rw [l.commutes]
    rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
open TrivSqZeroExt in
private theorem moveBasis {ι : Type} {b : ι → ℂ}
    (hb : IsTranscendenceBasis ℚ b) (v : ι → ℂ) :
    ∃ D : Motion, ∀ i, D.d (b i) = v i := by
  let R := Algebra.adjoin ℚ (Set.range b)
  let K := IntermediateField.adjoin ℚ (Set.range b)
  have : Algebra.FormallySmooth R K := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.IsAlgebraic K ℂ := hb.isAlgebraic_field
  have : Algebra.FormallyEtale K ℂ := .of_isSeparable K ℂ
  have : Algebra.FormallySmooth R ℂ := .comp R K ℂ
  let u : ι → DualNumber ℂ := fun i => inl (b i) + inr (v i)
  let f : R →ₐ[ℚ] DualNumber ℂ := (MvPolynomial.aeval u).comp hb.1.repr
  have hf (i : ι) : f (hb.1.aevalEquiv (MvPolynomial.X i)) = u i := by
    simp [f,AlgebraicIndependent.repr]
  have hc : (fstHom ℚ ℂ ℂ).comp (MvPolynomial.aeval u) = MvPolynomial.aeval b := by
    ext i
    simp [u]
  have h (r : R) : (f r).fst = algebraMap R ℂ r := by
    change ((fstHom ℚ ℂ ℂ).comp (MvPolynomial.aeval u)) (hb.1.repr r) = _
    rw [hc, hb.1.aeval_repr]
    rfl
  obtain ⟨D, hD⟩ := liftMotion R f.toRingHom h
  refine ⟨D, fun i => ?_⟩
  have e := hD (hb.1.aevalEquiv (MvPolynomial.X i))
  change D.d (MvPolynomial.aeval b (MvPolynomial.X i)) =
    (f (hb.1.aevalEquiv (MvPolynomial.X i))).snd at e
  simpa [hf,u] using e

open Cardinal in
private theorem existFree (n : ℕ) : ∃ a : Fin n → ℂ, FreePoints a := by
  obtain ⟨ι,b,hb⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have hn : Nonempty ι := by
    rw [hb.nonempty_iff_transcendental, Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
    rw [mk_complex,mk_eq_aleph0 ℚ,max_self] at h
    exact aleph0_lt_continuum.not_ge h
  have : Infinite ι := by
    by_contra! hf
    have h := hb.lift_cardinalMk_eq_max_lift
    have hs : Cardinal.mk ι ≤ ℵ₀ := mk_le_aleph0
    simp only [lift_id, mk_complex, mk_eq_aleph0 ℚ, max_eq_left hs, max_self] at h
    exact aleph0_lt_continuum.ne h.symm
  let e : Fin n ↪ ι := (Fin.valEmbedding : Fin n ↪ ℕ).trans (Infinite.natEmbedding ι)
  refine ⟨b ∘ e,hb.1.comp _ e.injective,fun i => ?_⟩
  obtain ⟨D,hD⟩ := moveBasis hb (fun j => if j = e i then 1 else 0)
  exact ⟨D,fun j => by simp [hD]⟩

private theorem tooMany {a : Fin n → ℂ} (ha : Function.Injective a) (S : Finset (Fin n))
    (P : ℂ[X]) (h : ∀ i ∈ S, P.eval (a i) = 0) (hc : P.natDegree < S.card) : P = 0 := by
  by_contra hP
  have hr : (S.image a).val ⊆ P.roots := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots hP).mpr (h i hi)
  have hh := card_le_degree_of_subset_roots hr
  rw [Finset.card_image_of_injective S ha] at hh
  exact hc.not_ge hh

private theorem quadratic {a : Fin n → ℂ} (ha : Function.Injective a) (S : Finset (Fin n))
    (hc : 2 < S.card) {p q r : ℂ} (h : ∀ i ∈ S, p*(a i)^2+q*a i+r = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have hP := tooMany ha S (C p * X ^ 2 + C q * X + C r)
    (by intro i hi; simpa using h i hi) (lt_of_le_of_lt natDegree_quadratic_le hc)
  have f (x : ℂ) : p*x^2+q*x+r = 0 := by
    simpa using congrArg (eval x) hP
  have h₀ : r = 0 := by simpa using f 0
  refine ⟨?_,?_,h₀⟩
  · linear_combination (f 1 + f (-1))/2 - h₀
  · linear_combination (f 1 - f (-1))/2

private theorem dropOne (S : Finset (Fin n)) {α : Type} (b : Fin n → α)
    (hb : Function.Injective b) (t : α) :
    S.card ≤ (S.filter (fun i => b i ≠ t)).card + 1 := by
  classical
  by_cases ht : ∃ j, b j = t
  · obtain ⟨j,rfl⟩ := ht
    have h : S.erase j ⊆ S.filter (fun i => b i ≠ b j) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2,hb.ne (Finset.mem_erase.mp hi).1⟩
    have hh := Finset.card_le_card h
    by_cases hj : j ∈ S
    · rw [Finset.card_erase_of_mem hj] at hh
      omega
    · rw [Finset.erase_eq_of_notMem hj] at hh
      omega
  · have h : ∀ i ∈ S, b i ≠ t := fun i _ he => ht ⟨i,he⟩
    rw [Finset.filter_true_of_mem h]
    omega

private theorem tangent {a : Fin n → ℂ} (ha : Function.Injective a) (hn : 4 ≤ n) :
    Immersed a := by
  intro t p q r δ h he
  let b : Fin n → P1 := fun i => ↑(a i)
  have hb : Function.Injective b := OnePoint.coe_injective.comp ha
  have hs := dropOne Finset.univ b hb t
  rw [Finset.card_univ,Fintype.card_fin] at hs
  obtain ⟨rfl,rfl,rfl⟩ := quadratic ha (Finset.univ.filter (fun i => b i ≠ t))
    (by omega) (p:=p) (q:=q) (r:=r)
    (fun i hi => h i (Ne.symm (Finset.mem_filter.mp hi).2))
  have hv : vf 0 0 0 t = 0 := by
    unfold vf; cases (show Option ℂ from t) <;> simp
  rw [he,hv,mul_zero]

/-- Differentiate the fractional-linear identity at a stationary input. -/
private theorem differentiated (D : Motion) {x y u v w r : ℂ} (h : u*x+v = y*(w*x+r))
    (hx : D.d x = 0) :
    (D.d u*w-u*D.d w)*x^2 +
      (D.d u*r+D.d v*w-u*D.d r-v*D.d w)*x +
      (D.d v*r-v*D.d r) = D.d y*(w*x+r)^2 := by
  have e := congrArg D.d h
  simp only [D.add,D.mul,hx,mul_zero,zero_add] at e
  linear_combination (w*x+r) * e - (D.d w*x+D.d r) * h

/-- No nontrivial match of the fixed branch points on the common part.
The derivative of a fractional linear map has quadratic numerator. -/
private theorem fixedPart {a : Fin n → ℂ} (ha : FreePoints a)
    (S : Finset (Fin n)) (hS : 5 ≤ S.card) {M : P1 ≃ P1} (hM : Fractional M)
    (h : ∀ i ∈ S, ∃ j, M ↑(a i) = ↑(a j)) :
    ∀ i ∈ S, M ↑(a i) = ↑(a i) := by
  obtain ⟨u,v,w,r,hn,hm⟩ := hM
  intro i hi
  obtain ⟨j,hj⟩ := h i hi
  by_cases hij : i = j
  · simpa [hij] using hj
  obtain ⟨D,hD⟩ := ha.2 j
  let T := (S.erase i).erase j
  have ht : 2 < T.card := by
    unfold T
    by_cases hj' : j ∈ S.erase i
    · rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
      omega
    · rw [Finset.erase_eq_of_notMem hj', Finset.card_erase_of_mem hi]
      omega
  have hq := fun (k l : Fin n) (hkl : M ↑(a k) = ↑(a l)) (hk : k ≠ j) =>
    differentiated D ((hm _ _).mp hkl) (by rw [hD, if_neg hk])
  have hz : ∀ k ∈ T, (D.d u*w-u*D.d w)*(a k)^2 +
      (D.d u*r+D.d v*w-u*D.d r-v*D.d w)*(a k) + (D.d v*r-v*D.d r) = 0 := by
    intro k hk
    obtain ⟨hkj,hki,hks⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ S from by
      simpa only [T,Finset.mem_erase] using hk)
    obtain ⟨l,hl⟩ := h k hks
    have hlj : l ≠ j := by
      intro e
      rw [e] at hl
      exact hki (ha.1.injective (OnePoint.coe_injective (M.injective (hl.trans hj.symm))))
    rw [hq k l hl hkj,hD,if_neg hlj,zero_mul]
  obtain ⟨hp,hq',hr⟩ := quadratic ha.1.injective T ht hz
  have hi' := hq i j hj hij
  rw [hp,hq',hr,hD,if_pos rfl,zero_mul,zero_mul,add_zero,add_zero,one_mul] at hi'
  have he := sq_eq_zero_iff.mp hi'.symm
  have hv := (hm _ _).mp hj
  rw [he,mul_zero] at hv
  exact (hn (by linear_combination u * he - w * hv)).elim

private theorem rigid {a : Fin n → ℂ} (ha : FreePoints a) (hn : 6 ≤ n)
    (t s : P1) (M : P1 ≃ P1) (hm : Matches a t s M) :
    M = Equiv.refl P1 ∧ t = s := by
  obtain ⟨hM,e,he⟩ := hm
  let b := fun i => M ↑(a i)
  have hb : Function.Injective b := M.injective.comp (OnePoint.coe_injective.comp ha.1.injective)
  let S := Finset.univ.filter (fun i => b i ≠ s)
  have hc : 5 ≤ S.card := by
    have h := dropOne Finset.univ b hb s
    rw [Finset.card_univ,Fintype.card_fin] at h
    unfold S
    omega
  have H : ∀ i ∈ S, ∃ j, M ↑(a i) = ↑(a j) := by
    intro i hi
    have h := he (some i)
    cases hj : e (some i) with
    | none =>
      rw [hj] at h
      exact ((Finset.mem_filter.mp hi).2 h).elim
    | some j =>
      rw [hj] at h
      exact ⟨j,h⟩
  have hS := fixedPart ha S hc hM H
  obtain ⟨u,v,w,r,_,hf⟩ := hM
  have hh : ∀ i ∈ S, w*(a i)^2+(r-u)*(a i)+(-v) = 0 := by
    intro i hi
    linear_combination - ((hf _ _).mp (hS i hi))
  obtain ⟨hw,hru,hv⟩ := quadratic ha.1.injective S (by omega) hh
  have hfin (x : ℂ) : M ↑x = ↑x := by
    apply (hf x x).mpr
    rw [hw,sub_eq_zero.mp hru,neg_eq_zero.mp hv]
    ring
  have hId : M = Equiv.refl P1 := by
    apply Equiv.ext
    rw [OnePoint.forall]
    refine ⟨?_,hfin⟩
    by_contra h
    obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp h
    exact OnePoint.coe_ne_infty x (M.injective ((hfin x).trans hx))
  refine ⟨hId,?_⟩
  rw [hId] at he
  have he₀ := he none
  cases h₀ : e none with
  | none => rw [h₀] at he₀; exact he₀
  | some i =>
    rw [h₀] at he₀
    have he₁ := he (some i)
    cases h₁ : e (some i) with
    | none =>
      rw [h₁] at he₁
      exact Eq.trans (show t = ↑(a i) from he₀) he₁
    | some j =>
      rw [h₁] at he₁
      have hij : i = j := ha.1.injective (OnePoint.coe_injective he₁)
      subst j
      cases (e.injective (h₀.trans h₁.symm))

private theorem wt {a : Fin n → ℂ} (ha : Function.Injective a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) (i : Fin n) : weight a t i ≠ 0 := by
  apply inv_ne_zero
  apply mul_ne_zero
  · revert t
    rw [OnePoint.forall]
    constructor
    · intro _
      exact one_ne_zero
    · intro z h
      exact sub_ne_zero.mpr (fun e => h i (by rw [e]))
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    exact sub_ne_zero.mpr (ha.ne (Ne.symm (Finset.mem_erase.mp hj).1))

private def defect (A B : Forms g) (x : ℂ) := atPoint g x * A - B * atPoint g x

private theorem common {a : Fin n → ℂ} (ha : FreePoints a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) {A B : Forms g}
    (hc : ∀ D : Motion, period g a t D * A = B * period g a t D) :
    ∃ E : Forms g, ∀ i, ∃ u : ℂ, defect A B (a i) = u • E := by
  refine ⟨B * extra g a t - extra g a t * A, fun i => ?_⟩
  obtain ⟨D,hD⟩ := ha.2 i
  have h := hc D
  have hp : period g a t D = weight a t i • atPoint g (a i) + speed D t • extra g a t := by
    simp [period,hD,ite_mul,ite_smul]
  rw [hp,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm] at h
  have e : weight a t i • defect A B (a i) =
      speed D t • (B * extra g a t - extra g a t * A) := by
    rw [defect, smul_sub,smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
  refine ⟨(weight a t i)⁻¹ * speed D t,?_⟩
  rw [mul_smul,← e,inv_smul_smul₀ (wt ha.1.injective ht i)]

/-- Polynomial representing the action on one of the monomials. -/
private def column (A : Forms g) (j : Fin g) : ℂ[X] :=
  ∑ k : Fin g, C (A k j) * X ^ k.val

private theorem col_le (A : Forms g) (j : Fin g) :
    (column A j).natDegree ≤ g-1 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

private theorem col_coeff (A : Forms g) (k j : Fin g) :
    (column A j).coeff k.val = A k j := by
  simp [column,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]

private theorem entries (A B : Forms g) (x : ℂ) (i j : Fin g) :
    defect A B x i j = x^i.val*(column A j).eval x - x^j.val*(column B.transpose i).eval x := by
  simp only [defect,atPoint,Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply,
    column,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Matrix.transpose_apply,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

private theorem identityOfBad {a : Fin n → ℂ} (A B E : Forms g) (z : Fin g)
    (hz : z.val = 0) (S : Finset (Fin n))
    (hb : ∀ k ∈ S, defect A B (a k) ≠ 0)
    (he : ∀ k, ∃ u : ℂ, defect A B (a k) = u • E) :
    ∀ i j, ∀ k ∈ S, E i j - a k ^ i.val * E z j - a k ^ j.val * E i z +
      a k ^ i.val * a k ^ j.val * E z z = 0 := by
  intro i j k hk
  obtain ⟨u,hu⟩ := he k
  have hne : u ≠ 0 := fun h => hb k hk (by rw [hu,h,zero_smul])
  have e (l m : Fin g) :
      u * E l m = a k ^ l.val * (column A m).eval (a k) -
        a k ^ m.val * (column B.transpose l).eval (a k) := by
    rw [← entries,hu]
    rfl
  apply (mul_eq_zero.mp ?_).resolve_left hne
  rw [mul_add,mul_sub,mul_sub,mul_left_comm u (a k ^ i.val),mul_left_comm u (a k ^ j.val),
    mul_left_comm u (a k ^ i.val * a k ^ j.val),e,e,e,e,hz,pow_zero]
  ring

/-- A nonzero common defect cannot lie in the tangent spaces to the
rank-one locus at three independent points of the rational normal curve. -/
private theorem fewBad (hg : 3 ≤ g) {a : Fin n → ℂ} (ha : Function.Injective a)
    (A B E : Forms g) (he : ∀ k, ∃ u : ℂ, defect A B (a k) = u • E) :
    (Finset.univ.filter (fun k => defect A B (a k) ≠ 0)).card ≤ 2 := by
  let S := Finset.univ.filter (fun k => defect A B (a k) ≠ 0)
  change S.card ≤ 2
  by_contra! hs
  have hb : ∀ k ∈ S, defect A B (a k) ≠ 0 := fun _ hk => (Finset.mem_filter.mp hk).2
  let z : Fin g := ⟨0,by omega⟩
  let o : Fin g := ⟨1,by omega⟩
  let t : Fin g := ⟨2,by omega⟩
  have h1 : o.val = 1 := rfl
  have h2 : t.val = 2 := rfl
  have f := identityOfBad A B E z rfl S hb he
  have h11 : ∀ k ∈ S, E z z*(a k)^2 + (-(E z o + E o z)) * a k + E o o = 0 := by
    intro k hk
    have e := f o o k hk
    rw [h1,pow_one] at e
    linear_combination e
  obtain ⟨hzz,hsum,_⟩ := quadratic ha S hs h11
  have h12 : ∀ k ∈ S, (-E o z)*(a k)^2 + (-E z t) * a k + E o t = 0 := by
    intro k hk
    have e := f o t k hk
    rw [h1,h2,pow_one,hzz,mul_zero] at e
    linear_combination e
  have hoz := neg_eq_zero.mp (quadratic ha S hs h12).1
  have hzo := (add_eq_zero_iff_eq_neg.mp (neg_eq_zero.mp hsum)).trans (by rw [hoz,neg_zero])
  have hcol (i : Fin g) : E i z = 0 := by
    have h : ∀ k ∈ S, (0:ℂ)*(a k)^2 + (-E i z)*a k + E i o = 0 := by
      intro k hk
      have e := f i o k hk
      rw [h1,pow_one,hzz,hzo,mul_zero,mul_zero] at e
      linear_combination e
    exact neg_eq_zero.mp (quadratic ha S hs h).2.1
  have hrow (j : Fin g) : E z j = 0 := by
    have h : ∀ k ∈ S, (0:ℂ)*(a k)^2 + (-E z j)*a k + E o j = 0 := by
      intro k hk
      have e := f o j k hk
      rw [h1,pow_one,hzz,hoz,mul_zero,mul_zero] at e
      linear_combination e
    exact neg_eq_zero.mp (quadratic ha S hs h).2.1
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hz : E = 0 := by
    ext i j
    simpa [hcol,hrow] using f i j k hk
  obtain ⟨u,hu⟩ := he k
  exact hb k hk (by rw [hu,hz,smul_zero])

private theorem fromEvals {a : Fin n → ℂ} (ha : Function.Injective a)
    (S : Finset (Fin n)) (hc : (g-1)+(g-1) < S.card) (A : Forms g) (P : ℂ[X])
    (hp : P.natDegree ≤ g-1)
    (he : ∀ k ∈ S, ∀ j : Fin g, (column A j).eval (a k) = (a k)^j.val * P.eval (a k))
    (j : Fin g) : column A j = X ^ j.val * P := by
  apply sub_eq_zero.mp
  refine tooMany ha S _ ?_ ?_
  · intro k hk
    rw [eval_sub,eval_mul,eval_pow,eval_X,he k hk,sub_self]
  · refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans ?_) hc
    refine max_le ((col_le A j).trans (by omega)) ?_
    apply (natDegree_mul_le).trans
    rw [natDegree_X_pow]
    omega

private theorem fromPoly {A : Forms g} {c : ℂ}
    (he : ∀ j : Fin g, column A j = X ^ j.val * C c) :
    A = c • (1 : Forms g) := by
  ext i j
  rw [← col_coeff A i j,he,mul_comm]
  simp [coeff_C_mul,coeff_X_pow,Matrix.one_apply,Fin.val_inj]

private theorem scalarBlocks (hg : 3 ≤ g)
    {a : Fin (2*g+1) → ℂ} (ha : FreePoints a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) {A B : Forms g}
    (hc : ∀ D : Motion, period g a t D * A = B * period g a t D) :
    ∃ c : ℂ, A = c • (1 : Forms g) ∧ B = c • (1 : Forms g) := by
  obtain ⟨E,hE⟩ := common ha ht hc
  have hb := fewBad hg ha.1.injective A B E hE
  let S := Finset.univ.filter (fun k => defect A B (a k) = 0)
  have hS : (g-1)+(g-1) < S.card := by
    have hf := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
      (fun k => defect A B (a k) = 0)
    rw [Finset.card_univ,Fintype.card_fin] at hf
    change S.card + (Finset.univ.filter (fun k => defect A B (a k) ≠ 0)).card = 2*g+1 at hf
    omega
  let z : Fin g := ⟨0,by omega⟩
  let l : Fin g := ⟨g-1,by omega⟩
  have eq (k) (hk : k ∈ S) (i j : Fin g) :
      a k ^ i.val * (column A j).eval (a k) = a k ^ j.val * (column B.transpose i).eval (a k) := by
    have h : defect A B (a k) = 0 := (Finset.mem_filter.mp hk).2
    rw [← sub_eq_zero,← entries,h]
    rfl
  have hA := fromEvals ha.1.injective S hS A (column B.transpose z) (col_le _ _)
    (fun k hk j => by simpa [z] using eq k hk z j)
  have hB := fromEvals ha.1.injective S hS B.transpose (column A z) (col_le _ _)
    (fun k hk i => by simpa [z] using (eq k hk i z).symm)
  have hk : (column B.transpose z).natDegree = 0 := by
    by_cases hp : column B.transpose z = 0
    · rw [hp,natDegree_zero]
    have hd := col_le A l
    rw [hA, natDegree_X_pow_mul _ hp] at hd
    change (column B.transpose z).natDegree + (g-1) ≤ g-1 at hd
    omega
  have he := eq_C_of_natDegree_eq_zero hk
  refine ⟨(column B.transpose z).coeff 0, fromPoly (fun j => (hA j).trans ?_), ?_⟩
  · exact congrArg (X ^ j.val * ·) he
  · have hz : column A z = column B.transpose z := by simpa [z] using hA z
    have he' : B.transpose = (column B.transpose z).coeff 0 • (1 : Forms g) :=
      fromPoly (fun j => (hB j).trans (congrArg (X ^ j.val * ·) (hz.trans he)))
    simpa using congrArg Matrix.transpose he'

private theorem mapScalar (g : ℕ) (m : ℤ) :
    (Matrix.scalar (H g) m).map (Int.castRingHom ℂ) = (m:ℂ) • (1 : Matrix (H g) (H g) ℂ) := by
  ext i j
  rw [Matrix.map_apply,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal,Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split <;> simp

private theorem classification (hg : 3 ≤ g)
    {a : Fin (2*g+1) → ℂ} (ha : FreePoints a)
    {t : P1} (ht : ∀ i, t ≠ ↑(a i)) (T : Matrix (H g) (H g) ℤ) :
    JacobianAction a t T ↔ ∃ m : ℤ, T = Matrix.scalar (H g) m := by
  have split (c : ℂ) : Matrix.fromBlocks (c • (1 : Forms g)) 0 0 (c • (1 : Forms g)) =
      c • (1 : Matrix (H g) (H g) ℂ) := by
    simpa only [Matrix.fromBlocks_one,smul_zero] using
      (Matrix.fromBlocks_smul c (1 : Forms g) 0 0 (1 : Forms g)).symm
  constructor
  · rintro ⟨P,A,B,hP,h,hc⟩
    obtain ⟨c,rfl,rfl⟩ := scalarBlocks hg ha ht hc
    rw [split,mul_smul_comm,mul_one] at h
    have eq : T.map (Int.castRingHom ℂ) = c • (1 : Matrix (H g) (H g) ℂ) := by
      apply hP.mul_right_cancel
      rw [smul_mul_assoc, one_mul, h]
    let i : H g := Sum.inl ⟨0,by omega⟩
    have hcast : (T i i:ℂ) = c := by
      simpa using congrArg (fun N => N i i) eq
    refine ⟨T i i,?_⟩
    apply Matrix.map_injective (f:=Int.castRingHom ℂ) Int.cast_injective
    dsimp only
    rw [eq,mapScalar,hcast]
  · rintro ⟨m,rfl⟩
    refine ⟨1,(m:ℂ) • 1,(m:ℂ) • 1,isUnit_one,?_,fun D => ?_⟩
    · rw [mul_one,one_mul,mapScalar,split]
    · rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

/-- Fix independent branch points once and for all. The endomorphism
test is uniform for every smooth parameter on the entire line. -/
theorem movingBranch :
    ∀ g : ℕ, 3 ≤ g → ∃ a : Fin (2*g+1) → ℂ, FreePoints a ∧ Pencil g a := by
  intro g hg
  obtain ⟨a,ha⟩ := existFree (2*g+1)
  exact ⟨a,ha,ha.1.injective,isCompact_univ,rigid ha (by omega),
    tangent ha.1.injective (by omega),fun _ ht => classification hg ha ht⟩

end
end OMA.S_mo_452446

open OMA.S_mo_452446

theorem OMA.solution : type_of% @OMA.S_mo_452446.main := by
  exact movingBranch
