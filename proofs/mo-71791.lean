import OMAStatements.S_mo_71791
import Mathlib

/-!
The upper triangular extension has diagonal entries 1 and T². Its dual
has a missing coefficient at degree minus one, filled only up to the uniformizer.
-/

open OMA.S_mo_71791 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_71791.main := by
  intro R _ _ hd
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  let g : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial R) :=
    ⟨!![1, C p * T 1; 0, T 2], !![1, -(C p * T (-1)); 0, T (-2)], by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp only [one_mul, mul_zero, zero_mul, add_zero, zero_add, mul_T_assoc,
        show (1 : ℤ) + -2 = -1 by decide, neg_add_cancel, ← T_add, add_neg_cancel,T_zero], by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp only [one_mul, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_T_assoc,
        show (-1 : ℤ) + 2 = 1 by decide, add_neg_cancel, ← T_add, neg_add_cancel,T_zero]⟩
  refine ⟨2,g,?_,?_,?_⟩
  · let f : H0 R g →ₗ[R] (Fin 2 → Fin 3 → R) :=
      { toFun := fun v i j => (v.val.2 i).val.coeff (-(j.val : ℤ))
        map_add' := by intros; funext i j; simp
        map_smul' := by intros; funext i j; simp }
    have hi : Function.Injective f := by
      intro u w huw
      apply sub_eq_zero.mp
      let v := u - w
      change v = 0
      have hv : f v = 0 := by
        funext i j
        have h := congrFun (congrFun huw i) j
        simp [f,v]
        exact sub_eq_zero.mpr h
      have h := LinearMap.mem_ker.mp v.property
      change (fun i => (v.val.1 i).val) - g.val.mulVec (fun i => (v.val.2 i).val) = 0 at h
      have he := sub_eq_zero.mp h
      have hz (i : Fin 2) (n : ℤ) (hn : -2 ≤ n) : (v.val.2 i).val.coeff n = 0 := by
        by_cases ht : 0 < n
        · exact (v.val.2 i).property n ht
        let j : Fin 3 := ⟨(-n).toNat, by omega⟩
        have hj : -(j.val : ℤ) = n := by dsimp [j]; omega
        simpa [f,hj] using congrFun (congrFun hv i) j
      have h1 : (v.val.2 1).val = 0 := by
        apply LaurentPolynomial.ext
        intro n
        by_cases hn : -2 ≤ n
        · simpa using hz 1 n hn
        have e := congrFun he 1
        simp [g, dotProduct, Fin.sum_univ_two, -T_mul] at e
        have a := (v.val.1 1).property (2+n) (by omega)
        rw [e] at a
        simpa only [T, AddMonoidAlgebra.coeff_single_mul_add, one_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using a
      have h2 : v.val.2 = 0 := by
        funext i
        apply Subtype.ext
        fin_cases i
        · apply LaurentPolynomial.ext
          intro n
          by_cases hn : -2 ≤ n
          · simpa using hz 0 n hn
          have e := congrFun he 0
          simp [g, dotProduct, Fin.sum_univ_two,h1] at e
          have a := (v.val.1 0).property n (by omega)
          rw [e] at a
          simpa using a
        · exact h1
      apply Subtype.ext
      refine Prod.ext ?_ h2
      funext i
      apply Subtype.ext
      have hi := congrFun he i
      fin_cases i <;> simpa [h2] using hi
    exact Module.Free.of_equiv (LinearEquiv.ofInjective f hi).symm
  · have split (k : ℤ) (hk : 0 ≤ k) (x : LaurentPolynomial R) :
        ∃ a : posSubmodule R, ∃ b : negSubmodule R, a.val - T k * b.val = x := by
      induction x using LaurentPolynomial.induction_on' with
      | add x y hx hy =>
        obtain ⟨a,b,rfl⟩ := hx
        obtain ⟨c,d,rfl⟩ := hy
        exact ⟨a+c,b+d,by simp only [Submodule.coe_add,mul_add]; abel⟩
      | C_mul_T n r =>
        by_cases hn : 0 ≤ n
        · exact ⟨⟨C r * T n,fun m hm => by
            rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne (by omega)]⟩,0,by simp⟩
        · refine ⟨0,⟨-(C r * T (n-k)), fun m hm => by
            rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne (by omega),neg_zero]⟩,?_⟩
          simp only [Submodule.coe_zero,mul_neg,zero_sub,neg_neg]
          rw [mul_left_comm, ← T_add, add_sub_cancel]
    have hs : Function.Surjective (cechMap R g) := by
      intro x
      obtain ⟨a,b,h⟩ := split 2 (by decide) (x 1)
      obtain ⟨c,d,l⟩ := split 0 le_rfl (x 0 + C p * T 1 * b.val)
      simp only [T_zero,one_mul] at l
      refine ⟨(![c,a],![d,b]),?_⟩
      funext i
      fin_cases i <;> simp [cechMap,g,dotProduct,Fin.sum_univ_two,-T_mul]
      · change c.val - (d.val + C p * T 1 * b.val) = x 0
        rw [← sub_sub,l,add_sub_cancel_right]
      · change a.val - T 2 * b.val = x 1
        exact h
    have : Subsingleton (H1 R g) := by
      unfold H1
      rw [LinearMap.range_eq_top.mpr hs]
      infer_instance
    infer_instance
  · intro hf
    let x : Fin 2 → LaurentPolynomial R := ![0,T (-1)]
    let q := (LinearMap.range (cechMap R (dualTransition g))).mkQ
    have hpx : p • q x = 0 := by
      rw [← map_smul]
      unfold q
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      let a : posSubmodule R := ⟨C 1, fun n hn => by rw [C_apply, if_neg (by omega)]⟩
      let b : negSubmodule R := ⟨C 1, fun n hn => by rw [C_apply, if_neg (by omega)]⟩
      refine ⟨(![a,0],![b,0]),?_⟩
      funext i
      fin_cases i <;> simp [cechMap,dualTransition,g,a,b,x,smul_eq_C_mul,Matrix.vecHead,Matrix.vecTail]
    have hx : q x = 0 := (smul_eq_zero.mp hpx).resolve_left hp.ne_zero
    unfold q at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨v,hv⟩ := hx
    have e := congrFun hv 1
    simp [cechMap,dualTransition,g,x,-T_mul, Matrix.vecHead,Matrix.vecTail] at e
    have a := (v.1 1).property (-1) (by decide)
    have b := (v.2 1).property 1 (by decide)
    have h := congrArg (fun y : LaurentPolynomial R => y.coeff (-1)) e
    rw [← single_eq_C_mul_T] at h
    norm_num [T,-single_eq_C_mul_T,a,b, Finsupp.single_apply] at h
    exact hp.not_isUnit (isUnit_of_dvd_one ⟨_,h.symm⟩)
