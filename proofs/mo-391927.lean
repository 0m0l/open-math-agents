import OMAStatements.S_mo_391927
import Mathlib

open scoped TensorProduct BigOperators
open OMA.S_mo_391927

namespace OMA_Helpers
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

theorem diff_zero (x : tensorPow R S 0) :
    amitsurDiff R S 0 x = ((1 : S) ⊗ₜ[R] x : S ⊗[R] tensorPow R S 0) := by
  simp [amitsurDiff]
  rfl

theorem coface_zero (n : ℕ) (x : tensorPow R S n) :
    coface R S n 0 x = ((1 : S) ⊗ₜ[R] x : S ⊗[R] tensorPow R S n) := by
  cases n <;> rfl

theorem coface_comm_zero (n : ℕ) (j : Fin (n+1)) (x : tensorPow R S n) :
    coface R S (n+1) j.succ (coface R S n 0 x) = coface R S (n+1) 0 (coface R S n j x) :=
  (congrArg (coface R S (n+1) j.succ) (coface_zero R S n x)).trans
    (coface_zero R S (n+1) (coface R S n j x)).symm

theorem coface_comm (n : ℕ) (i j : Fin (n+1)) (h : i ≤ j) (x : tensorPow R S n) :
    coface R S (n+1) j.succ (coface R S n i x) = coface R S (n+1) i.castSucc (coface R S n j x) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact coface_comm_zero R S 0 j x
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact coface_comm_zero R S (n+1) j x
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        have h' : i ≤ j := by simpa using h
        have e : (coface R S (n+1) j.succ).toLinearMap ∘ₗ (coface R S n i).toLinearMap
          = (coface R S (n+1) i.castSucc).toLinearMap ∘ₗ (coface R S n j).toLinearMap :=
          LinearMap.ext fun y => ih i j h' y
        have e2 := congrArg (LinearMap.lTensor S) e
        rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp] at e2
        exact LinearMap.congr_fun e2 x

theorem alt_prod {A : Type*} [CommGroup A] (n : ℕ) (F : Fin (n+2) → Fin (n+1) → A)
    (h : ∀ i j : Fin (n+1), i ≤ j → F j.succ i = F i.castSucc j) :
    ∏ j : Fin (n+2), ∏ i : Fin (n+1), (F j i) ^ ((-1 : ℤ)^(i:ℕ) * (-1 : ℤ)^(j:ℕ)) = 1 := by
  induction n with
  | zero =>
    have := h 0 0 le_rfl
    simp [Fin.prod_univ_succ] at this ⊢
    simp [this]
  | succ n ih =>
    have := ih (fun j i => F j.castSucc i.castSucc) (fun i j hij => by
      have := h i.castSucc j.castSucc (by simpa using hij)
      simpa using this)
    have key : ∀ G : Fin (n+3) → Fin (n+2) → A, ∏ j, ∏ i, G j i =
        (∏ j : Fin (n+2), ∏ i : Fin (n+1), G j.castSucc i.castSucc) *
          ∏ i : Fin (n+2), (G i.castSucc (Fin.last _) * G (Fin.last _) i) := by
      intro G
      rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib, ← mul_assoc]
      refine congrArg (· * _) ?_
      exact (Finset.prod_congr rfl fun (j : Fin (n+2)) _ =>
        Fin.prod_univ_castSucc (G j.castSucc)).trans Finset.prod_mul_distrib
    refine (key _).trans ?_
    simp only [Fin.val_castSucc] at this ⊢
    rw [this, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    have e := h i (Fin.last _) (Fin.le_last i)
    rw [Fin.succ_last] at e
    rw [e, ← zpow_add]
    have : ((-1:ℤ)^((Fin.last (n+1) : Fin (n+2)):ℕ) * (-1:ℤ)^(i:ℕ) + (-1:ℤ)^(i:ℕ) * (-1:ℤ)^((Fin.last (n+2) : Fin (n+3)):ℕ)) = 0 := by
      simp only [Fin.val_last]; ring
    rw [this, zpow_zero]

theorem units_apply (n : ℕ) (u : (tensorPow R S n)ˣ) : amitsurUnitsDiff R S n u =
    ∏ i : Fin (n + 1), (Units.map (coface R S n i).toRingHom.toMonoidHom u) ^ ((-1 : ℤ) ^ (i : ℕ)) :=
  rfl

theorem units_sq (n : ℕ) (u : (tensorPow R S n)ˣ) :
    amitsurUnitsDiff R S (n + 1) (amitsurUnitsDiff R S n u) = 1 := by
  have := alt_prod n (fun j i => Units.map (coface R S (n+1) j).toRingHom.toMonoidHom
    (Units.map (coface R S n i).toRingHom.toMonoidHom u)) (fun i j hij => by
      ext
      exact coface_comm R S n i j hij u)
  rw [← this, units_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [units_apply, map_prod, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, zpow_mul]

theorem diff_apply (n : ℕ) (x : tensorPow R S n) :
    amitsurDiff R S n x = ∑ i : Fin (n+1), ((-1:ℤ)^(i:ℕ)) • coface R S n i x := by
  unfold amitsurDiff
  rw [LinearMap.sum_apply]
  rfl

theorem diff_succ (n : ℕ) (x : S ⊗[R] tensorPow R S n) :
    amitsurDiff R S (n+1) x = ((1 : S) ⊗ₜ[R] (x : tensorPow R S (n+1)) : S ⊗[R] tensorPow R S (n+1))
      - (LinearMap.lTensor S (amitsurDiff R S n)) x := by
  have e : LinearMap.lTensor S (amitsurDiff R S n) =
      ∑ i : Fin (n+1), ((-1:ℤ)^(i:ℕ)) • LinearMap.lTensor S (coface R S n i).toLinearMap := by
    unfold amitsurDiff
    change LinearMap.lTensorHom S _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
  refine (diff_apply R S (n+1) x).trans ?_
  rw [e, Fin.sum_univ_succ, sub_eq_add_neg, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine congrArg₂ (fun a b : S ⊗[R] tensorPow R S (n+1) => a + b) ?_ ?_
  · exact (one_zsmul _).trans (coface_zero R S (n+1) x)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]
    rfl

theorem eq_sub_of_zero {A : Type*} [AddGroup A] (a b : A) (h : b = 0) : a = a - b := by simp [h]

theorem diff_sq (n : ℕ) (x : tensorPow R S n) :
    amitsurDiff R S (n+1) (amitsurDiff R S n x) = 0 := by
  induction n with
  | zero =>
    refine (diff_succ R S 0 _).trans (sub_eq_zero.mpr ?_)
    refine Eq.trans ?_ (congrArg (LinearMap.lTensor S (amitsurDiff R S 0)) (diff_zero R S x)).symm
    exact (LinearMap.lTensor_tmul _ _ _ _).symm
  | succ n ih =>
    have e : LinearMap.lTensor S (amitsurDiff R S (n+1)) ∘ₗ LinearMap.lTensor S (amitsurDiff R S n) = 0 := by
      rw [← LinearMap.lTensor_comp, (LinearMap.ext ih : amitsurDiff R S (n+1) ∘ₗ amitsurDiff R S n = 0), LinearMap.lTensor_zero]
    refine (diff_succ R S (n+1) _).trans (sub_eq_zero.mpr ?_)
    refine Eq.trans ?_ (congrArg (LinearMap.lTensor S (amitsurDiff R S (n+1))) (diff_succ R S n x)).symm
    rw [map_sub, LinearMap.lTensor_tmul]
    exact eq_sub_of_zero _ _ (LinearMap.congr_fun e x)

/-- contraction for a retraction -/
noncomputable def con (e : S →ₐ[R] R) (T : Type u) [AddCommGroup T] [Module R T] : S ⊗[R] T →ₗ[R] T :=
  (TensorProduct.lid R T).toLinearMap ∘ₗ LinearMap.rTensor T e.toLinearMap

theorem con_nat (e : S →ₐ[R] R) {T T' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
    (f : T →ₗ[R] T') (x : S ⊗[R] T) : con R S e T' (LinearMap.lTensor S f x) = f (con R S e T x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => simp [con]

theorem con_one (e : S →ₐ[R] R) {T : Type u} [AddCommGroup T] [Module R T] (x : T) :
    con R S e T (1 ⊗ₜ x) = x := by simp [con]

/-- contraction after base change -/
noncomputable def mu (T : Type u) [AddCommGroup T] [Module R T] : S ⊗[R] (S ⊗[R] T) →ₗ[R] S ⊗[R] T :=
  LinearMap.rTensor T (LinearMap.mul' R S) ∘ₗ (TensorProduct.assoc R S S T).symm.toLinearMap

theorem mu_nat {T T' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
    (f : T →ₗ[R] T') (x : S ⊗[R] (S ⊗[R] T)) :
    mu R S T' (LinearMap.lTensor S (LinearMap.lTensor S f) x) = LinearMap.lTensor S f (mu R S T x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s y =>
    induction y with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s t => simp [mu]

theorem mu_one {T : Type u} [AddCommGroup T] [Module R T] (x : S ⊗[R] T) :
    mu R S T (LinearMap.lTensor S (TensorProduct.mk R S T 1) x) = x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => simp [mu]

theorem retr_inj (e : S →ₐ[R] R) : Function.Injective (amitsurDiff R S 0) := by
  intro x y h
  rw [diff_zero, diff_zero] at h
  have := congrArg (con R S e (tensorPow R S 0)) h
  rwa [con_one, con_one] at this

theorem retr_exact (e : S →ₐ[R] R) (n : ℕ) :
    Function.Exact (amitsurDiff R S n) (amitsurDiff R S (n+1)) := by
  intro x
  constructor
  · intro h
    refine ⟨con R S e (tensorPow R S n) x, ?_⟩
    have h1 := (diff_succ R S n x).symm.trans h
    have h2 := sub_eq_zero.mp h1
    have h3 := congrArg (con R S e (tensorPow R S (n+1))) h2
    rw [con_one] at h3
    exact (con_nat R S e (amitsurDiff R S n) x).symm.trans h3.symm
  · rintro ⟨y, rfl⟩
    exact diff_sq R S n y

theorem ff_exact [Module.FaithfullyFlat R S] (n : ℕ) :
    Function.Exact (amitsurDiff R S n) (amitsurDiff R S (n+1)) := by
  refine Module.FaithfullyFlat.lTensor_reflects_exact R S _ _ ?_
  intro x
  constructor
  · intro h
    refine ⟨mu R S (tensorPow R S n) x, ?_⟩
    let g : S ⊗[R] tensorPow R S n →ₗ[R] S ⊗[R] tensorPow R S (n+1) :=
      TensorProduct.mk R S (tensorPow R S (n+1)) 1
    let d : S ⊗[R] tensorPow R S n →ₗ[R] S ⊗[R] tensorPow R S (n+1) := amitsurDiff R S (n+1)
    have e : d = g - LinearMap.lTensor S (amitsurDiff R S n) :=
      LinearMap.ext fun x => diff_succ R S n x
    have h0 : LinearMap.lTensor S d x = 0 := h
    rw [e, LinearMap.lTensor_sub] at h0
    have h1 : LinearMap.lTensor S g x -
      LinearMap.lTensor S (LinearMap.lTensor S (amitsurDiff R S n)) x = 0 := h0
    have h2 := congrArg (mu R S (tensorPow R S (n+1))) (sub_eq_zero.mp h1)
    exact (mu_nat R S (amitsurDiff R S n) x).symm.trans (h2.symm.trans (mu_one R S x))
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, (LinearMap.ext (diff_sq R S n) : amitsurDiff R S (n+1) ∘ₗ amitsurDiff R S n = 0), LinearMap.lTensor_zero]
    rfl

theorem ff_inj [Module.FaithfullyFlat R S] : Function.Injective (amitsurDiff R S 0) := by
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S]
  have e : amitsurDiff R S 0 = TensorProduct.mk R S (tensorPow R S 0) 1 :=
    LinearMap.ext fun x => diff_zero R S x
  intro x y h
  have := congrArg (mu R S (tensorPow R S 0)) h
  rw [e] at this
  exact (mu_one R S x).symm.trans (this.trans (mu_one R S y))

theorem ff_pow [Module.FaithfullyFlat R S] (n : ℕ) : Module.FaithfullyFlat R (tensorPow R S n) := by
  induction n with
  | zero => exact (inferInstance : Module.FaithfullyFlat R R)
  | succ n ih =>
    have : Module.FaithfullyFlat S (S ⊗[R] tensorPow R S n) := inferInstance
    exact Module.FaithfullyFlat.trans R S (S ⊗[R] tensorPow R S n)

theorem coface_eq_diff (x : tensorPow R S 0) : coface R S 0 0 x = amitsurDiff R S 0 x :=
  (coface_zero R S 0 x).trans (diff_zero R S x).symm

theorem unit_inj [Module.FaithfullyFlat R S] :
    Function.Injective (Units.map (coface R S 0 0).toRingHom.toMonoidHom) := by
  intro a b h
  ext
  apply ff_inj R S
  rw [← coface_eq_diff, ← coface_eq_diff]
  exact congrArg Units.val h

theorem ker_desc (u : (tensorPow R S 1)ˣ) (h : amitsurUnitsDiff R S 1 u = 1) :
    amitsurDiff R S 1 (u : tensorPow R S 1) = 0 := by
  rw [units_apply, Fin.prod_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, zpow_one, zpow_neg] at h
  have h2 := congrArg Units.val (mul_inv_eq_one.mp h)
  have h3 : coface R S 1 0 (u : tensorPow R S 1) = coface R S 1 1 (u : tensorPow R S 1) := h2
  unfold amitsurDiff
  rw [Fin.sum_univ_two]
  simp [h3]

theorem unit_exact [Module.FaithfullyFlat R S] :
    (Units.map (coface R S 0 0).toRingHom.toMonoidHom).range = (amitsurUnitsDiff R S 1).ker := by
  ext u
  constructor
  · rintro ⟨r, rfl⟩
    have := units_sq R S 0 r
    have e : amitsurUnitsDiff R S 0 r = Units.map (coface R S 0 0).toRingHom.toMonoidHom r := by
      rw [units_apply]
      simp
    rw [e] at this
    exact this
  · intro h
    rw [MonoidHom.mem_ker] at h
    obtain ⟨r, hr⟩ := (ff_exact R S 0 _).mp (ker_desc R S u h)
    obtain ⟨s, hs⟩ := (ff_exact R S 0 _).mp (ker_desc R S u⁻¹ (by rw [map_inv, h, inv_one]))
    rw [← coface_eq_diff] at hr hs
    have hrs : r * s = 1 := by
      apply ff_inj R S
      rw [← coface_eq_diff, ← coface_eq_diff, map_mul, hr, hs, map_one, Units.mul_inv]
    refine ⟨⟨r, s, hrs, (mul_comm s r).trans hrs⟩, ?_⟩
    ext
    exact hr

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_391927.main := by
  intro R S _ _ _
  refine ⟨fun n => LinearMap.ext (diff_sq R S n), units_sq R S, fun h => ?_, ?_⟩
  · exact ⟨ff_pow R S, ff_inj R S, ff_exact R S, unit_inj R S, unit_exact R S⟩
  · rintro ⟨e⟩
    exact ⟨retr_inj R S e, retr_exact R S e⟩
