import OMAStatements.S_mo_309660
import Mathlib.RingTheory.KrullDimension.Polynomial

open MvPolynomial
open scoped BigOperators Matrix
open OMA.S_mo_309660
namespace OMA.MatPower

noncomputable def special {R : Type} [Ring R] {m : ℕ} (t : Fin m → R) :
    Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of fun i j => Fin.cases 0 (fun l => if i = 0 ∨ i = l.succ then t l else 0) j

@[simp] lemma special_zero {R : Type} [Ring R] {m : ℕ} (t : Fin m → R) (i : Fin (m+1)) :
    special t i 0 = 0 := rfl

@[simp] lemma special_succ {R : Type} [Ring R] {m : ℕ} (t : Fin m → R) (i : Fin (m+1)) (j : Fin m) :
    special t i j.succ = if i = 0 ∨ i = j.succ then t j else 0 := rfl

lemma special_mul {R : Type} [Ring R] {m : ℕ} (x y : Fin m → R) :
    special x * special y = special (fun i => x i * y i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [special_zero, special_succ, zero_mul, Fin.succ_ne_zero,
      Fin.succ_inj, false_or, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split <;> simp_all

lemma special_pow {R : Type} [Ring R] {m : ℕ} (x : Fin m → R) (k : ℕ) :
    special x ^ (k+1) = special (fun i => x i ^ (k+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, special_mul]; simp only [pow_succ]

lemma special_map {R T : Type} [Ring R] [Ring T] {m : ℕ} (x : Fin m → R) (f : R →+* T) :
    (special x).map f = special (fun i => f (x i)) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · change f (special x i 0) = _
    simp
  · change f (special x i j.succ) = _
    simp only [special_succ]
    split <;> simp

lemma td_mul {R σ ι : Type} [CommRing R] [Fintype ι]
    (A B : Matrix ι ι (MvPolynomial σ R)) (a b : ℕ)
    (ha : ∀ i j, (A i j).totalDegree ≤ a) (hb : ∀ i j, (B i j).totalDegree ≤ b) :
    ∀ i j, ((A * B) i j).totalDegree ≤ a+b := by
  intro i j
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro l hl
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (ha i l) (hb l j))

lemma td_pow {R σ ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ R)) (hA : ∀ i j, (A i j).totalDegree ≤ 1) :
    ∀ (k : ℕ) i j, ((A ^ k) i j).totalDegree ≤ k := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ]
    exact td_mul _ _ _ _ ih hA

lemma td_diff {R σ ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A S : Matrix ι ι (MvPolynomial σ R)) (hA : ∀ i j, (A i j).totalDegree ≤ 0)
    (hS : ∀ i j, (S i j).totalDegree ≤ 1) :
    ∀ (k : ℕ) i j, (((A+S) ^ (k+1) - S ^ (k+1)) i j).totalDegree ≤ k := by
  have hAS : ∀ i j, ((A+S) i j).totalDegree ≤ 1 := fun i j =>
    (totalDegree_add _ _).trans (max_le ((hA i j).trans (by simp)) (hS i j))
  intro k
  induction k with
  | zero => intro i j; simpa using hA i j
  | succ k ih =>
    have he : (A+S)^(k+1+1) - S^(k+1+1) = (A+S)^(k+1)*A + ((A+S)^(k+1)-S^(k+1))*S := by
      rw [pow_succ, pow_succ S, mul_add, sub_mul, add_sub_assoc]
    rw [he]
    intro i j
    exact (totalDegree_add _ _).trans (max_le
      (by simpa using td_mul _ _ _ _ (td_pow _ hAS (k+1)) hA i j)
      (td_mul _ _ _ _ ih hS i j))

lemma td_mono_bound {R σ : Type} [CommRing R] [Fintype σ] (p : MvPolynomial σ R)
    {e : σ →₀ ℕ} (he : e ∈ p.support) : (∑ i, e i) ≤ p.totalDegree := by
  rw [← Finsupp.sum_fintype e (fun _ a => a) (fun _ => rfl)]
  exact le_totalDegree he

lemma finite_of_degree_relations {R T σ : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Fintype σ] (x : σ → T) (hs : Function.Surjective (aeval x : MvPolynomial σ R →ₐ[R] T))
    (k : ℕ) (p : σ → MvPolynomial σ R) (hd : ∀ i, (p i).totalDegree ≤ k)
    (hp : ∀ i, x i ^ (k+1) = aeval x (p i)) : Module.Finite R T := by
  classical
  let g : (σ → Fin (k+1)) → T := fun e => ∏ i, x i ^ (e i : ℕ)
  let M := Submodule.span R (Set.range g)
  have hm : ∀ e : σ → ℕ, (∏ i, x i ^ e i) ∈ M := by
    intro e
    induction e using WellFounded.induction (measure (fun e : σ → ℕ => ∑ i, e i)).wf with
    | h e ih =>
      by_cases h : ∀ i, e i < k+1
      · exact Submodule.subset_span ⟨fun i => ⟨e i, h i⟩, rfl⟩
      · push Not at h
        obtain ⟨j, hj⟩ := h
        let b : σ → ℕ := Function.update e j (e j - (k+1))
        have hb (i : σ) : b i + (if i = j then k+1 else 0) = e i := by
          by_cases h : i = j
          · subst i; simpa [b] using Nat.sub_add_cancel hj
          · simp [b, h]
        have hsum : (∑ i, b i) + (k+1) = ∑ i, e i := by
          have hif : (∑ i : σ, if i = j then k+1 else 0) = k+1 := by simp
          rw [← hif, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => hb i)
        have heq : (∏ i, x i ^ e i) = (∏ i, x i ^ b i) * x j ^ (k+1) := by
          conv_lhs => arg 2; ext i; rw [← hb i, pow_add]
          rw [Finset.prod_mul_distrib]
          congr 1
          simp [apply_ite]
        rw [heq, hp j, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
        apply Submodule.sum_mem
        intro a ha
        have hdeg := (td_mono_bound _ ha).trans (hd j)
        have hh : (∏ i, x i ^ (b i + a i)) ∈ M := by
          apply ih (fun i => b i + a i)
          change (∑ i, (b i + a i)) < ∑ i, e i
          rw [Finset.sum_add_distrib]
          omega
        rw [show (∏ i, x i ^ b i) * (algebraMap R T ((p j).coeff a) * ∏ i, x i ^ a i) =
            (p j).coeff a • (∏ i, x i ^ (b i + a i)) by
              simp only [Algebra.smul_def, pow_add, Finset.prod_mul_distrib]; ac_rfl]
        exact M.smul_mem _ hh
  refine ⟨?_⟩
  have htop : M = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨q, rfl⟩ := hs t
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Submodule.sum_mem
    intro a ha
    simpa [Algebra.smul_def] using M.smul_mem (q.coeff a) (hm a)
  exact htop ▸ Submodule.fg_span (Set.finite_range g)

lemma finite_of_symm {R T : Type} [CommRing R] [Nontrivial R] [CommRing T] [Algebra R T] {m k : ℕ}
    (A : Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Fin m) R)) (t : Fin m → T)
    (hA : ∀ i j, (A i j).totalDegree ≤ 0)
    (ht : Function.Surjective (aeval t : MvPolynomial (Fin m) R →ₐ[R] T))
    (hs : ((A.map (aeval t) + special t) ^ (k+1)).IsSymm) : Module.Finite R T := by
  let S := special (X : Fin m → MvPolynomial (Fin m) R)
  let E := (aeval t : MvPolynomial (Fin m) R →ₐ[R] T).toRingHom
  let D := (A+S)^(k+1) - S^(k+1)
  have hS : ∀ i j, (S i j).totalDegree ≤ 1 := by
    intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [S]
    · simp only [S, special_succ]; split <;> simp
  have hD := td_diff A S hA hS k
  have hmap : D.map E = (A.map E + special t)^(k+1) - (special t)^(k+1) := by
    have h : S.map E = special t := by
      change (special X).map E = special t
      rw [special_map]
      exact congrArg special (funext (aeval_X t))
    change E.mapMatrix ((A+S)^(k+1) - S^(k+1)) = _
    rw [map_sub, map_pow, map_add, map_pow]
    change (A.map E + S.map E)^(k+1) - (S.map E)^(k+1) = _
    rw [h]
  refine finite_of_degree_relations t ht k (fun j => D j.succ 0 - D 0 j.succ) ?_ ?_
  · intro j
    exact (totalDegree_sub _ _).trans (max_le (hD _ _) (hD _ _))
  · intro j
    change t j ^ (k+1) = E (D j.succ 0 - D 0 j.succ)
    rw [map_sub]
    change _ = (D.map E) j.succ 0 - (D.map E) 0 j.succ
    rw [hmap, special_pow]
    simp only [Matrix.sub_apply, special_zero, special_succ, true_or, if_true, sub_zero]
    let W : Matrix (Fin (m+1)) (Fin (m+1)) T := (A.map E + special t)^(k+1)
    change t j ^ (k+1) = W j.succ 0 - (W 0 j.succ - t j ^ (k+1))
    have hh : W j.succ 0 = W 0 j.succ := hs.apply 0 j.succ
    rw [hh]
    abel

abbrev vars (n : ℕ) := Fin n × Fin n
abbrev vr (n : ℕ) := MvPolynomial (vars n) ℝ
noncomputable abbrev vi (n k : ℕ) := vanishingIdeal ℝ (powerSymmetric n k)
abbrev coord (n k : ℕ) := vr n ⧸ vi n k
noncomputable def generic (n : ℕ) : Matrix (Fin n) (Fin n) (vr n) := Matrix.of fun i j => X (i,j)

lemma generic_map {n : ℕ} {T : Type} [CommRing T] [Algebra ℝ T]
    (A : Matrix (Fin n) (Fin n) T) :
    (generic n).map (aeval (fun ij : vars n => A ij.1 ij.2) : vr n →ₐ[ℝ] T) = A := by
  ext i j; simp [generic]

lemma generic_symm (n k : ℕ) :
    (((generic n).map (Ideal.Quotient.mk (vi n k))) ^ k).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have hp : ((generic n ^ k) j i - (generic n ^ k) i j) ∈ vi n k := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => x (a,b)
    have h : (A ^ k).IsSymm := hx
    have he : (aeval x : vr n →ₐ[ℝ] ℝ) = aeval (fun ij : vars n => A ij.1 ij.2) := rfl
    have hm : (generic n ^ k).map (aeval x : vr n →ₐ[ℝ] ℝ) = A ^ k := by
      rw [he]
      exact (Matrix.map_pow _ (aeval _).toRingHom _).trans (congrArg (· ^ k) (generic_map A))
    rw [map_sub, sub_eq_zero]
    exact (congr_fun (congr_fun hm j) i).trans ((h.apply i j).trans (congr_fun (congr_fun hm i) j).symm)
  have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  rw [map_sub, sub_eq_zero] at hq
  have hh := Matrix.map_pow (generic n) (Ideal.Quotient.mk (vi n k)) k
  exact (congr_fun (congr_fun hh j) i).symm.trans (hq.trans (congr_fun (congr_fun hh i) j))

abbrev uv (m : ℕ) := Option (Fin m × Fin (m+1))

lemma cardinal (m : ℕ) : Fintype.card (uv m) = (m+1)^2 - (m+1) + 1 := by
  simp [uv, Nat.pow_two, Nat.succ_mul]

lemma polynomial_dim (σ : Type) [Fintype σ] :
    ringKrullDim (MvPolynomial σ ℝ) = (↑(Fintype.card σ : ENat) : WithBot ENat) := by
  have h : ringKrullDim ℝ = 0 := Order.krullDim_eq_zero_of_unique
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, h, zero_add, Nat.card_eq_fintype_card]
  rfl

lemma genSurj (n k : ℕ) {R σ : Type} [CommRing R] [Algebra R (coord n k)]
    (t : σ → coord n k)
    (hC : ∀ r : ℝ, Ideal.Quotient.mk (vi n k) (C r) ∈ (aeval t : MvPolynomial σ R →ₐ[R] coord n k).range)
    (hX : ∀ i : vars n, Ideal.Quotient.mk (vi n k) (X i) ∈ (aeval t : MvPolynomial σ R →ₐ[R] coord n k).range) :
    Function.Surjective (aeval t : MvPolynomial σ R →ₐ[R] coord n k) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (vi n k) p ∈ (aeval t : MvPolynomial σ R →ₐ[R] coord n k).range
  induction p using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => simpa only [map_add] using Subalgebra.add_mem _ hp hq
  | mul_X p i hp => simpa only [map_mul] using Subalgebra.mul_mem _ hp (hX i)

lemma dim_le_integral {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Algebra.IsIntegral R T] : ringKrullDim T ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R T))
  intro p q hpq
  let := p.isPrime
  exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := p.asIdeal) (J := q.asIdeal) hpq

set_option synthInstance.maxHeartbeats 100000 in
lemma upper (m k : ℕ) : powerSymmetricDim (m+1) (k+1) ≤ (((m+1)^2-(m+1)+1 : ℕ) : WithBot ENat) := by
  classical
  let B := MvPolynomial (uv m) ℝ
  let T := coord (m+1) (k+1)
  let q := Ideal.Quotient.mk (vi (m+1) (k+1))
  let U : Matrix (Fin (m+1)) (Fin (m+1)) T := (generic (m+1)).map q
  let t : Fin m → T := fun i => U 0 i.succ
  let b : uv m → T := fun w => match w with
    | none => U 0 0
    | some (i,j) => U i.succ j - if i.succ = j then t i else 0
  let f : B →ₐ[ℝ] T := aeval b
  letI : Algebra B T := f.toRingHom.toAlgebra
  letI : Module B T := Algebra.toModule
  let E : MvPolynomial (Fin m) B →ₐ[B] T := aeval t
  let A : Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Fin m) B) := Matrix.of fun i j =>
    Fin.cases (Fin.cases (C (X none)) (fun _ => 0) j) (fun l => C (X (some (l,j)))) i
  have hX (u : uv m) : algebraMap B T (X u) = b u := aeval_X b u
  have hM : A.map E + special t = U := by
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · change E (C (X none)) + 0 = U 0 0
      simp only [E, aeval_C, hX, b, add_zero]
    · change E 0 + (if (0 : Fin (m+1)) = 0 ∨ 0 = j.succ then t j else 0) = U 0 j.succ
      simp [t]
    · change E (C (X (some (i,0)))) + 0 = U i.succ 0
      simp [E, hX, b]
    · change E (C (X (some (i,j.succ)))) + (if i.succ = 0 ∨ i.succ = j.succ then t j else 0) = U i.succ j.succ
      simp only [E, aeval_C, hX, b, Fin.succ_ne_zero, false_or, Fin.succ_inj]
      split <;> simp_all
  have hC (r : ℝ) : q (C r) ∈ E.range := by
    refine ⟨C (C r), ?_⟩
    change (aeval t) (C (C r)) = _
    rw [aeval_C]
    exact f.commutes r
  have hXX (u : vars (m+1)) : q (X u) ∈ E.range := by
    rcases u with ⟨i,j⟩
    change U i j ∈ E.range
    rw [← hM]
    apply E.range.add_mem
    · exact ⟨A i j, rfl⟩
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa only [special_zero] using E.range.zero_mem
      · rw [special_succ]
        split
        · exact ⟨X l, aeval_X _ _⟩
        · exact E.range.zero_mem
  have hd : ∀ i j, (A i j).totalDegree ≤ 0 := by
    intro i j
    refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j) (fun i => ?_) i <;> simp [A]
  have hsym : ((A.map E + special t) ^ (k+1)).IsSymm := hM.symm ▸ generic_symm _ _
  haveI : Module.Finite B T := finite_of_symm A t hd (genSurj _ _ t hC hXX) hsym
  haveI := Algebra.IsIntegral.of_finite B T
  calc
    powerSymmetricDim (m+1) (k+1) ≤ ringKrullDim B := dim_le_integral
    _ = _ := by rw [polynomial_dim, cardinal, WithBot.coe_natCast]

noncomputable def shift {R : Type} [CommRing R] (m : ℕ) (z : R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of fun i j => Fin.lastCases (Pi.single (M := fun _ : Fin (m+1) => R) 0 z i)
    (fun l : Fin m => Pi.single (M := fun _ : Fin (m+1) => R) l.succ 1 i) j

lemma shift_next {R : Type} [CommRing R] {m : ℕ} (z : R) (j : Fin m) :
    shift m z *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
  ext i
  simp [Matrix.mulVec_single, shift]

lemma shift_last {R : Type} [CommRing R] {m : ℕ} (z : R) :
    shift m z *ᵥ Pi.single (Fin.last m) 1 = z • Pi.single (M := fun _ : Fin (m+1) => R) 0 1 := by
  rw [Matrix.mulVec_single_one]
  ext i
  simp [shift, Matrix.col, Pi.single, Pi.smul_apply, Function.update_apply]

lemma shift_first {R : Type} [CommRing R] {m : ℕ} (z : R) (k : ℕ) (hk : k < m+1) :
    shift m z ^ k *ᵥ Pi.single 0 1 = Pi.single (⟨k,hk⟩ : Fin (m+1)) 1 := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ k ih =>
    have hk' : k < m := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    exact shift_next z (⟨k,hk'⟩ : Fin m)

lemma shift_pow {R : Type} [CommRing R] {m : ℕ} (z : R) :
    shift m z ^ (m+1) = z • (1 : Matrix (Fin (m+1)) (Fin (m+1)) R) := by
  have hf : shift m z ^ (m+1) *ᵥ Pi.single 0 1 = z • Pi.single (M := fun _ : Fin (m+1) => R) 0 1 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, shift_first z m (by omega)]
    exact shift_last z
  ext i j
  have he := shift_first z j.val j.isLt
  change shift m z ^ j.val *ᵥ Pi.single 0 1 = Pi.single j 1 at he
  have h : shift m z ^ (m+1) *ᵥ Pi.single j 1 = z • Pi.single (M := fun _ : Fin (m+1) => R) j 1 := calc
    _ = shift m z ^ (m+1+j.val) *ᵥ Pi.single 0 1 := by
      rw [pow_add (shift m z) (m+1) j.val, ← Matrix.mulVec_mulVec, he]
    _ = shift m z ^ (j.val+(m+1)) *ᵥ Pi.single 0 1 := by simp only [Nat.add_comm]
    _ = _ := by rw [pow_add (shift m z) j.val (m+1), ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_smul, he]
  rw [Matrix.mulVec_single_one] at h
  simpa [Matrix.col, Matrix.one_apply, Pi.single, Pi.smul_apply, Function.update_apply] using congrFun h i

abbrev cv (m : ℕ) := Option (Fin (m+1) × Fin m)

noncomputable def basisMat {R : Type} [CommRing R] {m : ℕ} (x : cv m → R) :
    Matrix (Fin (m+1)) (Fin (m+1)) R := Matrix.of fun i j =>
  Fin.cases ((1 : Matrix (Fin (m+1)) (Fin (m+1)) R) i 0) (fun l => x (some (i,l))) j

noncomputable def chart {R : Type} [CommRing R] {m : ℕ} (x : cv m → R) :
    Matrix (Fin (m+1)) (Fin (m+1)) R := basisMat x * shift m (x none) * (basisMat x)⁻¹

lemma chart_pow {R : Type} [CommRing R] {m : ℕ} (x : cv m → R) (h : IsUnit (basisMat x).det)
    (k : ℕ) : chart x ^ k = basisMat x * shift m (x none) ^ k * (basisMat x)⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv _ h]
  | succ k ih =>
    rw [pow_succ, ih, chart, pow_succ]
    simp only [mul_assoc, ← mul_assoc ((basisMat x)⁻¹), Matrix.nonsing_inv_mul _ h, one_mul]

lemma chart_scalar {R : Type} [CommRing R] {m : ℕ} (x : cv m → R) (h : IsUnit (basisMat x).det) :
    chart x ^ (m+1) = x none • (1 : Matrix (Fin (m+1)) (Fin (m+1)) R) := by
  rw [chart_pow x h, shift_pow, Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_nonsing_inv _ h]

lemma chart_rec {R : Type} [CommRing R] {m : ℕ} (x : cv m → R) (h : IsUnit (basisMat x).det)
    (i : Fin (m+1)) (j : Fin m) : (chart x ^ j.succ.val) i 0 = x (some (i,j)) := by
  have hP : basisMat x *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [Matrix.mulVec_single_one]
    ext a; simp [Matrix.col, basisMat, Matrix.one_apply, Pi.single, Function.update_apply]
  have hA : (chart x ^ j.succ.val) * basisMat x = basisMat x * shift m (x none) ^ j.succ.val := by
    rw [chart_pow x h, mul_assoc, Matrix.nonsing_inv_mul _ h, mul_one]
  have hh := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) R => A *ᵥ Pi.single 0 1) hA
  change (chart x ^ j.succ.val * basisMat x) *ᵥ Pi.single 0 1 =
    (basisMat x * shift m (x none) ^ j.succ.val) *ᵥ Pi.single 0 1 at hh
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, shift_first _ _ j.succ.isLt] at hh
  simp only [Matrix.mulVec_single_one] at hh
  exact congrFun hh i

lemma basisMat_map {R T : Type} [CommRing R] [CommRing T] {m : ℕ} (x : cv m → R) (f : R →+* T) :
    (basisMat x).map f = basisMat (fun i => f (x i)) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · change f ((1 : Matrix (Fin (m+1)) (Fin (m+1)) R) i 0) = (1 : Matrix (Fin (m+1)) (Fin (m+1)) T) i 0
    simp only [Matrix.one_apply]; split <;> simp
  · rfl

lemma shift_map {R T : Type} [CommRing R] [CommRing T] (m : ℕ) (z : R) (f : R →+* T) :
    (shift m z).map f = shift m (f z) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · by_cases h : i = 0 <;> simp [shift, Pi.single, Function.update_apply, h]
  · by_cases h : i = j.succ <;> simp [shift, Pi.single, Function.update_apply, h]

lemma chart_map {R T : Type} [CommRing R] [CommRing T] {m : ℕ} (x : cv m → R)
    (h : IsUnit (basisMat x).det) (f : R →+* T) :
    (chart x).map f = chart (fun i => f (x i)) := by
  let y : cv m → T := fun i => f (x i)
  have hp : basisMat y = (basisMat x).map f := (basisMat_map x f).symm
  have hy : IsUnit (basisMat y).det := by
    rw [hp]
    change IsUnit (f.mapMatrix (basisMat x)).det
    rw [← RingHom.map_det]
    exact h.map f
  have hone : (1 : Matrix (Fin (m+1)) (Fin (m+1)) R).map f = 1 := map_one f.mapMatrix
  have hi : ((basisMat x)⁻¹).map f = (basisMat y)⁻¹ := calc
    _ = (basisMat y)⁻¹ * (basisMat y * ((basisMat x)⁻¹).map f) := by
      rw [← mul_assoc, Matrix.nonsing_inv_mul _ hy, one_mul]
    _ = _ := by rw [hp, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ h, hone, mul_one]
  change (chart x).map f = chart y
  simp only [chart, Matrix.map_mul, hi, basisMat_map, shift_map, y]

lemma away_eval_zero {σ : Type} {b : MvPolynomial σ ℝ} (c : σ → ℝ)
    (hb : eval c b ≠ 0) (p : Localization.Away b)
    (hp : ∀ x : σ → ℝ, ∀ hx : eval x b ≠ 0,
      (IsLocalization.Away.lift (S := Localization.Away b) b (g := eval x) (isUnit_iff_ne_zero.mpr hx)) p = 0) : p = 0 := by
  let B := MvPolynomial σ ℝ
  let L := Localization.Away b
  obtain ⟨⟨a,s⟩, h⟩ := IsLocalization.surj (Submonoid.powers b) p
  have ha : a = 0 := by
    have hab : a*b = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hx : eval x b = 0
      · rw [hx, mul_zero]
      · let E : L →+* ℝ := IsLocalization.Away.lift b (g := eval x) (isUnit_iff_ne_zero.mpr hx)
        have he := congrArg E h
        change E (p * algebraMap B L s) = E (algebraMap B L a) at he
        rw [map_mul, hp x hx, zero_mul, IsLocalization.Away.lift_eq] at he
        rw [← he, zero_mul]
    exact (mul_eq_zero.mp hab).resolve_right (fun h => hb (by rw [h, map_zero]))
  change p * algebraMap B L s = algebraMap B L a at h
  rw [ha, map_zero] at h
  obtain ⟨u, hu⟩ := IsLocalization.map_units L s
  rw [← hu] at h
  have hh := congrArg (fun x : L => x * ↑u⁻¹) h
  simpa [mul_assoc] using hh

lemma dim_of_chart {σ Q : Type} [Fintype σ] [CommRing Q] {b : MvPolynomial σ ℝ}
    (c : σ → ℝ) (hb : eval c b ≠ 0) (f : Q →+* Localization.Away b)
    (hr : ∀ i : σ, ∃ q : Q, f q = algebraMap (MvPolynomial σ ℝ) (Localization.Away b) (X i - C (c i))) :
    (↑(Fintype.card σ : ENat) : WithBot ENat) ≤ ringKrullDim Q := by
  classical
  let B := MvPolynomial σ ℝ
  let L := Localization.Away b
  let am := algebraMap B L
  let N := Fintype.card σ
  let e : σ ≃ Fin N := Fintype.equivFin σ
  let s : Fin (N+1) → B →ₐ[ℝ] B := fun k => aeval fun i => if (e i).val < k.val then C (c i) else X i
  have sX (i : Fin (N+1)) (u : σ) : s i (X u) = if (e u).val < i.val then C (c u) else X u := aeval_X _ _
  have sC (i : Fin (N+1)) (r : ℝ) : s i (C r) = C r := (s i).commutes r
  have hcomp (i j : Fin (N+1)) (hij : i ≤ j) : (s j).comp (s i) = s j := by
    apply MvPolynomial.algHom_ext
    intro u
    rw [AlgHom.comp_apply, sX i]
    split
    · rename_i h
      rw [sX j, if_pos (h.trans_le hij), sC]
    · rfl
  have heval (i : Fin (N+1)) : (eval c).comp (s i).toRingHom = eval c := by
    apply MvPolynomial.ringHom_ext
    · intro r; change eval c (s i (C r)) = _; rw [sC]
    · intro u; change eval c (s i (X u)) = _; rw [sX]; split <;> simp
  let p (i : Fin (N+1)) := RingHom.ker (s i).toRingHom
  have hp (i : Fin (N+1)) : (p i).IsPrime := RingHom.ker_isPrime _
  have hd (i : Fin (N+1)) : Disjoint (↑(Submonoid.powers b) : Set B) ↑(p i) := by
    refine Set.disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨l,rfl⟩ := ha
    have hzero : s i (b ^ l) = 0 := ha'
    have hh := DFunLike.congr_fun (heval i) (b ^ l)
    change eval c (s i (b ^ l)) = eval c (b ^ l) at hh
    rw [hzero, map_zero, map_pow] at hh
    exact pow_ne_zero l hb hh.symm
  let J (i : Fin (N+1)) := Ideal.map am (p i)
  have hJ (i : Fin (N+1)) : (J i).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b) L _ (hp i) (hd i)
  have hcJ (i : Fin (N+1)) : Ideal.comap am (J i) = p i :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers b) L (hp i) (hd i)
  let F (i : Fin (N+1)) : PrimeSpectrum Q := ⟨Ideal.comap f (J i), (hJ i).comap f⟩
  have hF : StrictMono F := by
    intro i j hij
    have hm : p i ≤ p j := by
      intro a ha
      change s i a = 0 at ha
      change s j a = 0
      rw [← DFunLike.congr_fun (hcomp i j hij.le) a]
      change s j (s i a) = 0
      rw [ha, map_zero]
    apply lt_of_le_of_ne (Ideal.comap_mono (Ideal.map_mono hm))
    intro he
    change (F i).asIdeal = (F j).asIdeal at he
    let u := e.symm ⟨i.val, by exact lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
    have hu : (e u).val = i.val := by simp [u]
    obtain ⟨q,hq⟩ := hr u
    have hmem (k : Fin (N+1)) : q ∈ (F k).asIdeal ↔ X u - C (c u) ∈ p k := by
      change f q ∈ J k ↔ _
      rw [hq]
      change X u - C (c u) ∈ Ideal.comap am (J k) ↔ _
      rw [hcJ]
    have hj : q ∈ (F j).asIdeal := (hmem j).2 (by
      change s j (X u - C (c u)) = 0
      rw [map_sub, sX, sC, hu, if_pos (show i.val < j.val from hij), sub_self])
    have hi := (hmem i).1 (he ▸ hj)
    change s i (X u - C (c u)) = 0 at hi
    rw [map_sub, sX, sC, hu, if_neg (Nat.lt_irrefl _), sub_eq_zero] at hi
    have h1 := congrArg (eval (Function.update c u (c u + 1))) hi
    simp at h1
  let l : LTSeries (PrimeSpectrum Q) := ⟨N, F, fun _ => hF Fin.castSucc_lt_succ⟩
  exact Order.LTSeries.length_le_krullDim l

lemma lower (m : ℕ) : (↑(((m+1)^2-(m+1)+1 : ℕ) : ENat) : WithBot ENat) ≤ powerSymmetricDim (m+1) (m+1) := by
  classical
  let B := MvPolynomial (cv m) ℝ
  let b : B := (basisMat (X : cv m → B)).det
  let L := Localization.Away b
  let am := algebraMap B L
  let c : cv m → ℝ := fun u => match u with
    | none => 0
    | some (i,j) => (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) i j.succ
  have hd {R : Type} [CommRing R] (f : B →+* R) : f b = (basisMat (fun u => f (X u))).det := by
    exact (RingHom.map_det f _).trans (congrArg Matrix.det (basisMat_map X f))
  have hc : basisMat c = 1 := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  have hfun (x : cv m → ℝ) : (fun u : cv m => eval x (X u)) = x := by
    funext u
    exact eval_X u
  have hb : eval c b ≠ 0 := by
    rw [hd (eval c), hfun c, hc, Matrix.det_one]
    exact one_ne_zero
  let y : cv m → L := fun u => am (X u)
  have hy : IsUnit (basisMat y).det := by
    rw [← hd am]
    exact IsLocalization.Away.algebraMap_isUnit b
  let A : Matrix (Fin (m+1)) (Fin (m+1)) L := chart y
  let E : vr (m+1) →+* L := eval₂Hom (am.comp C) (fun u => A u.1 u.2)
  have hE : ∀ p ∈ vi (m+1) (m+1), E p = 0 := by
    intro p hp
    apply away_eval_zero c hb
    intro x hx
    let g : L →+* ℝ := IsLocalization.Away.lift b (g := eval x) (isUnit_iff_ne_zero.mpr hx)
    have gx (u : cv m) : g (y u) = x u := by
      change g (am (X u)) = x u
      rw [IsLocalization.Away.lift_eq, eval_X]
    have hAx : A.map g = chart x := by
      change (chart y).map g = _
      rw [chart_map y hy, show (fun u => g (y u)) = x from funext gx]
    let tx : vars (m+1) → ℝ := fun u => chart x u.1 u.2
    have ht : tx ∈ powerSymmetric (m+1) (m+1) := by
      change (chart x ^ (m+1)).IsSymm
      have hx' : IsUnit (basisMat x).det := by
        apply isUnit_iff_ne_zero.mpr
        rw [hd (eval x), hfun x] at hx
        exact hx
      rw [chart_scalar x hx']
      apply Matrix.IsSymm.ext
      intro i j
      simp only [Matrix.smul_apply, Matrix.one_apply, eq_comm (a := j) (b := i)]
    have hg : g.comp E = eval tx := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change g ((eval₂Hom (am.comp C) _) (C r)) = _
        rw [eval₂Hom_C]
        change g (am (C r)) = _
        rw [IsLocalization.Away.lift_eq, eval_C, eval_C]
      · intro u
        change g ((eval₂Hom (am.comp C) _) (X u)) = _
        rw [eval₂Hom_X', eval_X]
        exact congr_fun (congr_fun hAx u.1) u.2
    change (g.comp E) p = 0
    rw [hg]
    exact (mem_vanishingIdeal_iff.mp hp) tx ht
  let f : coord (m+1) (m+1) →+* L := Ideal.Quotient.lift _ E hE
  have hEg : (generic (m+1)).map E = A := by
    ext i j
    change eval₂Hom (am.comp C) _ (X (i,j)) = _
    rw [eval₂Hom_X']
  have hpow (k : ℕ) (i j : Fin (m+1)) : E ((generic (m+1) ^ k) i j) = (A ^ k) i j := by
    have hh := (Matrix.map_pow (generic (m+1)) E k).trans (congrArg (· ^ k) hEg)
    exact congr_fun (congr_fun hh i) j
  have hcard : Fintype.card (cv m) = Fintype.card (uv m) := by simp [cv, uv, Nat.mul_comm]
  rw [← cardinal m, ← hcard]
  change _ ≤ ringKrullDim (coord (m+1) (m+1))
  apply dim_of_chart c hb f
  intro u
  let P : vr (m+1) := match u with
    | none => (generic (m+1) ^ (m+1)) 0 0
    | some (i,j) => (generic (m+1) ^ j.succ.val) i 0
  have hP : E P = am (X u) := by
    cases u with
    | none =>
      change E ((generic (m+1) ^ (m+1)) 0 0) = _
      rw [hpow, chart_scalar y hy]
      simp [y]
    | some ij =>
      rcases ij with ⟨i,j⟩
      change E ((generic (m+1) ^ j.succ.val) i 0) = _
      rw [hpow]
      exact chart_rec y hy i j
  refine ⟨Ideal.Quotient.mk _ (P - C (c u)), ?_⟩
  change E (P - C (c u)) = am (X u - C (c u))
  rw [map_sub, map_sub, hP]
  exact congrArg (fun z : L => am (X u) - z) (eval₂Hom_C _ _ _)

end OMA.MatPower

theorem OMA.solution : type_of% @OMA.S_mo_309660.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    constructor
    · apply le_antisymm (OMA.MatPower.upper m m)
      simpa only [WithBot.coe_natCast] using OMA.MatPower.lower m
    · intro k hk
      cases k with
      | zero => omega
      | succ l => exact OMA.MatPower.upper m l
