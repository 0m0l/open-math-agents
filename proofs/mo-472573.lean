import OMAStatements.S_mo_472573
import Mathlib

-- Problem: mo-472573
-- Upstream: https://mathoverflow.net/questions/472573
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_472573
open PowerSeries OMA.S_mo_472573
noncomputable section
variable {K : Type*} [Field K] {m : ℕ}

def recSeq {A : Type*} [Zero A] (F : ℕ → (ℕ → A) → A) (n : ℕ) : A :=
  F n fun k => if _h : k < n then recSeq F k else 0
termination_by n

lemma fixed {A : Type*} [Zero A] (F : ℕ → (ℕ → A) → A)
    (h : ∀ n f g, (∀ k < n, f k = g k) → F n f = F n g) :
    ∃! f, ∀ n, f n = F n f := by
  have e : ∀ n, recSeq F n = F n (recSeq F) := by
    intro n
    conv => lhs; rw [recSeq]
    exact h _ _ _ fun k hk => dif_pos hk
  refine ⟨_, e, fun g hg => funext fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih => exact (hg n).trans ((h n _ _ ih).trans (e n).symm)

lemma dep (a : Coeffs K m) (n : ℕ) (f g : Series K)
    (h : ∀ k < n + m, coeff k f = coeff k g) :
    coeff n (lower a f) = coeff n (lower a g) := by
  simp only [lower, map_sum, coeff_mul, dx, coeff_mk, coeff_iterate_derivative]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h _ (by omega)]

lemma solve [CharZero K] (a : Coeffs K m) (b : Series K) (d : Fin m → PowerSeries K) :
    ∃! f, op a f = b ∧ traces m f = d := by
  let F : ℕ → (ℕ → PowerSeries K) → PowerSeries K := fun k f =>
    if h : k < m then d ⟨k,h⟩ else
    C (((k-m+1).ascFactorial m : K)⁻¹) * coeff (k-m) (b + lower a (mk f))
  have dh : ∀ k f g, (∀ i < k, f i = g i) → F k f = F k g := by
    intro k f g h
    unfold F
    split
    · rfl
    · simp only [map_add]
      rw [dep a (k-m) (mk f) (mk g) (fun i hi => by simpa using h i (by omega))]
  have eq (f : Series K) : (op a f = b ∧ traces m f = d) ↔
      ∀ k, coeff k f = F k (fun i => coeff i f) := by
    have em : mk (fun i => coeff i f) = f := PowerSeries.ext fun i => coeff_mk _ _
    have step (n : ℕ) : coeff n ((derivative (PowerSeries K))^[m] f) =
        coeff n (b + lower a f) ↔ coeff (n+m) f = F (n+m) (fun i => coeff i f) := by
      simp only [F, Nat.not_lt_of_ge (Nat.le_add_left m n), dite_false,
        Nat.add_sub_cancel, em, coeff_iterate_derivative]
      have hn : ((n+1).ascFactorial m : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos n m).ne'
      rw [← map_natCast (C (R := K)) ((n+1).ascFactorial m)]
      exact ⟨fun h => by rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul],
        fun h => by rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]⟩
    rw [op, sub_eq_iff_eq_add]
    constructor
    · rintro ⟨h,t⟩ k
      by_cases hk : k < m
      · simpa only [traces, F, dif_pos hk] using congrFun t ⟨k,hk⟩
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
        exact (step n).mp (congrArg (coeff n) h)
    · intro h
      refine ⟨PowerSeries.ext fun n => (step n).mpr (h _), funext fun j => ?_⟩
      simpa only [traces, F, dif_pos j.isLt] using h j.val
  obtain ⟨f,h,u⟩ := fixed F dh
  refine ⟨mk f, (eq _).mpr (by simpa only [coeff_mk] using h), fun g hg => ?_⟩
  exact PowerSeries.ext fun i => (congrFun (u _ ((eq g).mp hg)) i).trans (coeff_mk i f).symm

lemma positive [NeZero m] (a : Coeffs K m)
    (h : ∀ d, ∃! f, op a f = 0 ∧ traces m f = d) : CharZero K := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra hn'
  let r := n*m
  have hr : m ≤ r := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn')
  let z : Series K := X ^ r
  have hz : derivative (PowerSeries K) z = 0 := by
    have e : (r : Series K) = 0 := by
      have e : (n : Series K) = 0 := by
        simpa using congrArg (algebraMap K (Series K)) hn
      simp [r,e]
    rw [show z = X ^ r from rfl, derivative_pow, e, zero_mul, zero_mul]
  have dy (j : ℕ) (f : Series K) :
      (derivative (PowerSeries K))^[j] (z*f) = z * (derivative (PowerSeries K))^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, Derivation.leibniz, hz,
        smul_eq_mul, mul_zero, add_zero]
  have dd (i : ℕ) (f : Series K) : dx i (z*f) = z * dx i f := by
    apply PowerSeries.ext
    intro k
    simp only [dx, coeff_mk, z, coeff_X_pow_mul']
    split
    · rfl
    · induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have shift (f : Series K) : op a (z*f) = z * op a f := by
    simp only [op, lower, dy, dd, mul_sub, Finset.mul_sum, mul_left_comm z]
  obtain ⟨f,⟨hf,ht⟩,_⟩ := h (fun _ => 1)
  have he : z*f = z*0 := by
    apply (h 0).unique
    · refine ⟨by rw [shift, hf, mul_zero], funext fun j => ?_⟩
      simp [traces, z, coeff_X_pow_mul', show ¬r ≤ j.val by omega]
    · have d0 (i : ℕ) : dx i (0 : Series K) = 0 := by
        exact PowerSeries.ext fun k => by simp [dx]
      simp [op, lower, d0, traces, funext_iff]
  have hf0 := mul_left_cancel₀ (show z ≠ 0 from pow_ne_zero _ X_ne_zero) he
  simpa [hf0,traces] using congrFun ht 0

lemma dadd {R : Type*} [CommRing R] (n : ℕ) (f g : PowerSeries R) :
    (derivative R)^[n] (f+g) = (derivative R)^[n] f + (derivative R)^[n] g :=
  PowerSeries.ext fun i => by simp [coeff_iterate_derivative]

lemma dsmul {R : Type*} [CommRing R] [Algebra K R] (n : ℕ) (c : K) (f : PowerSeries R) :
    (derivative R)^[n] (c • f) = c • (derivative R)^[n] f :=
  PowerSeries.ext fun i => by simp only [coeff_iterate_derivative, coeff_smul, mul_smul_comm]

def lin (a : Coeffs K m) : Series K →ₗ[K] Series K where
  toFun := op a
  map_add' f g := by
    have da (i : ℕ) (u v : Series K) : dx i (u+v) = dx i u + dx i v :=
      PowerSeries.ext fun k => by simp [dx]
    simp only [op, lower, dadd, da, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    have ds (i : ℕ) (u : Series K) : dx i (c • u) = c • dx i u :=
      PowerSeries.ext fun k => by simp only [dx,coeff_mk,coeff_smul,dsmul]
    simp only [op,lower,dsmul,ds,mul_smul_comm,Finset.smul_sum,smul_sub,RingHom.id_apply]

def weave (K : Type*) [Field K] (m : ℕ) [NeZero m] :
    (Fin m → PowerSeries K) ≃ₗ[K] PowerSeries K :=
  let e := Nat.divModEquiv m
  { toFun := fun f => mk fun n => coeff (e n).1 (f (e n).2)
    invFun := fun g j => mk fun i => coeff (e.symm (i,j)) g
    left_inv := fun f => funext fun j => PowerSeries.ext fun i => by simp
    right_inv := fun g => PowerSeries.ext fun n => by simp
    map_add' := fun f g => PowerSeries.ext fun n => by simp
    map_smul' := fun c f => PowerSeries.ext fun n => by simp }

lemma linear [NeZero m] [CharZero K] (a : Coeffs K m) :
    ∃ S : Submodule K (Series K), (∀ f, f ∈ S ↔ op a f = 0) ∧
        Nonempty (S ≃ₗ[K] PowerSeries K) := by
  let S := LinearMap.ker (lin a)
  let t : S →ₗ[K] (Fin m → PowerSeries K) :=
    { toFun := fun f => traces m f.val
      map_add' := fun f g => funext fun j => by simp [traces]
      map_smul' := fun c f => funext fun j => by simp [traces] }
  refine ⟨S, fun _ => Iff.rfl, ⟨(LinearEquiv.ofBijective t ?_).trans (weave K m)⟩⟩
  constructor
  · intro f g h
    exact Subtype.ext ((solve a 0 (t g)).unique ⟨f.property,h⟩ ⟨g.property,rfl⟩)
  · intro d
    obtain ⟨f,⟨hf,ht⟩,_⟩ := solve a 0 d
    exact ⟨⟨f,hf⟩,ht⟩

lemma productDx (f g : Series K) : dx 1 (f*g) = f * dx 1 g + g * dx 1 f := by
  apply PowerSeries.ext
  intro n
  rw [mul_comm g]
  simp only [dx, coeff_mk, Function.iterate_one, map_add, coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

lemma first (a : Coeffs K 1) (f : Series K) :
    op a f = derivative (PowerSeries K) f - (a 0 0 * f + a 0 1 * dx 1 f) := by
  have e : dx 0 f = f := PowerSeries.ext fun n => by simp [dx]
  simp [op,lower,Fin.sum_univ_two,e]

lemma closed (a : Coeffs K 1) (h : op a 1 = 0) (f g : Series K)
    (hf : op a f = 0) (hg : op a g = 0) : op a (f*g) = 0 := by
  have e : dx 1 (1 : Series K) = 0 := by
    apply PowerSeries.ext
    intro n
    simp only [dx,coeff_mk,coeff_one,Function.iterate_one,map_zero]
    split <;> simp
  rw [first] at h hf hg ⊢
  simp only [e,derivative_one,mul_one,mul_zero,add_zero,zero_sub,neg_eq_zero] at h
  simp only [Derivation.leibniz, smul_eq_mul, sub_eq_zero.mp hf,
    sub_eq_zero.mp hg, productDx, h]
  ring

lemma necessary [CharZero K] [NeZero m] (a : Coeffs K m)
    (h : ∀ f, op a f = 0 → op a (f*f) = 0) : m = 1 ∧ op a 1 = 0 := by
  have hm : m ≠ 0 := NeZero.ne _
  have em : m = 1 := by
    by_contra he
    let d : Fin m → PowerSeries K := fun j => if j.val = m-1 then 1 else 0
    obtain ⟨f,⟨hf,ht⟩,_⟩ := solve a 0 d
    have low (i : ℕ) (hi : i < m-1) : coeff i f = 0 := by
      simpa only [traces,d,if_neg hi.ne] using congrFun ht ⟨i,by omega⟩
    have ht2 : traces m (f*f) = 0 := by
      funext j
      rw [traces, coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have ep := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases e : p.1 < m-1
      · rw [low _ e,zero_mul]
      · rw [low p.2 (by omega),mul_zero]
    have eq : f*f = 0 := (solve a 0 0).unique ⟨h f hf,ht2⟩
      ⟨(lin a).map_zero, funext fun j => by simp [traces]⟩
    have ef := mul_self_eq_zero.mp eq
    simpa [traces,ef,d] using congrFun ht ⟨m-1,by omega⟩
  subst m
  obtain ⟨f,⟨hf,ht⟩,hu⟩ := solve a 0 (fun _ => 1)
  have ec : constantCoeff f = 1 := by
    simpa only [traces,Fin.val_zero,coeff_zero_eq_constantCoeff] using congrFun ht 0
  have ef : f*f = f := hu _ ⟨h f hf, by
    funext j
    fin_cases j
    simp [traces,coeff_zero_eq_constantCoeff,ec]⟩
  have fn : f ≠ 0 := fun e => by simp [e] at ec
  have e1 : f = 1 := mul_left_cancel₀ fn (ef.trans (mul_one f).symm)
  exact ⟨rfl,e1 ▸ hf⟩

lemma algebraic [CharZero K] (a : Coeffs K 1) (h : op a 1 = 0) : literal a := by
  let V := LinearMap.ker (lin a)
  let S : Subalgebra K (Series K) :=
    { V with
      one_mem' := h
      mul_mem' := fun {f g} => closed a h f g
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact V.smul_mem c h }
  let t : S →ₐ[K] PowerSeries K :=
    { toFun := fun f => constantCoeff f.val
      map_zero' := constantCoeff.map_zero
      map_one' := constantCoeff.map_one
      map_add' := fun f g => constantCoeff.map_add f.val g.val
      map_mul' := fun f g => constantCoeff.map_mul f.val g.val
      commutes' := fun c => by
        change constantCoeff (algebraMap K (Series K) c) = _
        rw [PowerSeries.algebraMap_apply,constantCoeff_C] }
  have tr (f : S) : traces 1 f.val = fun _ => t f := by
    funext j
    fin_cases j
    simp [traces,coeff_zero_eq_constantCoeff,t]
  have bt : Function.Bijective t := by
    constructor
    · intro f g e
      exact Subtype.ext ((solve a 0 (traces 1 g.val)).unique
        ⟨f.property, by rw [tr f,tr g,e]⟩ ⟨g.property,rfl⟩)
    · intro d
      obtain ⟨f,⟨hf,ht⟩,_⟩ := solve a 0 (fun _ => d)
      exact ⟨⟨f,hf⟩,congrFun ((tr ⟨f,hf⟩).symm.trans ht) 0⟩
  exact ⟨S,fun _ => Iff.rfl,AlgEquiv.ofBijective t bt,fun _ => rfl⟩

end
end OMA.Aux_mo_472573

open OMA.Aux_mo_472573 in
theorem OMA.solution : type_of% @OMA.S_mo_472573.main := by
  intro K _ m _ a
  refine ⟨⟨positive a, fun _ => solve a 0⟩, fun _ =>
    ⟨solve a, linear a, ⟨necessary a, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨rfl,h⟩ f hf
    exact closed a h f f hf hf
  · rintro ⟨S,hS,_⟩
    exact necessary a fun f hf => (hS _).mp (S.mul_mem ((hS f).mpr hf) ((hS f).mpr hf))
  · rintro ⟨rfl,h⟩
    exact algebraic a h
