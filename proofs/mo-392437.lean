import OMAStatements.S_mo_392437
import Mathlib

open TensorProduct

private lemma alt_sum_fin : ∀ (m : ℕ) (K : Type) [Ring K],
    (∑ i : Fin (m + 2), ((-1 : K) ^ (i : ℕ))) = if Even m then 0 else 1 := by
  intro m K _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · rw [if_pos hm, if_neg (by simpa [Nat.even_add_one] using hm)]
      rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ, hm.neg_one_pow]
      simp
    · rw [if_neg hm, if_pos (by simpa [Nat.even_add_one] using hm)]
      have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ, hodd.neg_one_pow]
      simp

-- Helper: prove d (n+1) ∘ₗ d n = 0 from cosimplicial identities δ (n+1) j.succ ∘ δ n i = δ (n+1) i.castSucc ∘ δ n j (i ≤ j)
private lemma cosimp_d_sq {K : Type} [CommRing K] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (δ : ∀ n, Fin (n + 2) → C n →ₗ[K] C (n + 1))
    (hcos : ∀ n (i j : Fin (n + 2)), (i : ℕ) ≤ (j : ℕ) →
      δ (n + 1) j.succ ∘ₗ δ n i = δ (n + 1) i.castSucc ∘ₗ δ n j)
    (n : ℕ) :
    (∑ i : Fin (n + 3), ((-1 : K) ^ (i : ℕ)) • δ (n + 1) i) ∘ₗ
    (∑ i : Fin (n + 2), ((-1 : K) ^ (i : ℕ)) • δ n i) = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, map_sum, map_smul]
  -- Reindex outer-inner sum over Fin (n+2) × Fin (n+3) into pairs (i ≤ j) with (j.succ, i) and (i.castSucc, j)!
  have hreidx :
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
        ((-1 : K) ^ (j : ℕ) * (-1 : K) ^ (i : ℕ)) • δ (n + 1) j (δ n i x) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 ≤ p.2),
        (((-1 : K) ^ ((p.2.succ : Fin (n + 3)) : ℕ) * (-1 : K) ^ (p.1 : ℕ)) •
            δ (n + 1) p.2.succ (δ n p.1 x) +
         ((-1 : K) ^ ((p.1.castSucc : Fin (n + 3)) : ℕ) * (-1 : K) ^ (p.2 : ℕ)) •
            δ (n + 1) p.1.castSucc (δ n p.2 x)) := by
    let F : Fin (n + 3) → Fin (n + 2) → C (n + 2) := fun j i =>
      ((-1 : K) ^ (j : ℕ) * (-1 : K) ^ (i : ℕ)) • δ (n + 1) j (δ n i x)
    -- Split each (j, i) into j.val > i.val (written j = k.succ with i ≤ k) vs j.val ≤ i.val (written j = k.castSucc with k ≤ i)
    rw [Finset.sum_comm]
    -- Actually split Fin (n+3) × Fin (n+2) directly!
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ ×ˢ Finset.univ)
          (p := fun q : Fin (n + 3) × Fin (n + 2) => (q.2 : ℕ) < (q.1 : ℕ))]
    have hgt :
        ∑ q ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))).filter (fun q => (q.2 : ℕ) < (q.1 : ℕ)),
          F q.1 q.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 ≤ p.2),
          F p.2.succ p.1 := by
      refine Finset.sum_bij (fun q hq => (q.2, ⟨q.1.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq; omega⟩)) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hq ⊢; omega
      · intro q1 h1 q2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        ext
        · have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · exact congrArg (fun p => p.1.val) heq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
        refine ⟨(p.2.succ, p.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
        · ext <;> simp
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        congr 1; ext; simp only [Fin.val_succ]; omega
    have hle :
        ∑ q ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))).filter (fun q => ¬ (q.2 : ℕ) < (q.1 : ℕ)),
          F q.1 q.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 ≤ p.2),
          F p.1.castSucc p.2 := by
      refine Finset.sum_bij (fun q hq => (⟨q.1.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq; omega⟩, q.2)) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hq ⊢; omega
      · intro q1 h1 q2 h2 heq
        ext
        · exact congrArg (fun p => p.1.val) heq
        · exact congrArg (fun p => p.2.val) heq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
        refine ⟨(p.1.castSucc, p.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; omega
        · ext <;> simp
      · intro q hq
        congr 1
    rw [Finset.univ_product_univ, hgt, hle, ← Finset.sum_add_distrib]
  have h1 :
      (∑ x_1 : Fin (n + 2), (-1 : K) ^ (x_1 : ℕ) •
        ∑ x_2 : Fin (n + 3), (-1 : K) ^ (x_2 : ℕ) • δ (n + 1) x_2 (δ n x_1 x)) =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
        ((-1 : K) ^ (j : ℕ) * (-1 : K) ^ (i : ℕ)) • δ (n + 1) j (δ n i x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_comm]
  rw [h1, hreidx]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
  have hci := LinearMap.congr_fun (hcos n i j hp) x
  simp only [LinearMap.comp_apply] at hci
  rw [hci, ← add_smul]
  have hsign : (-1 : K) ^ (j.succ.val) * (-1 : K) ^ (i.val) +
      (-1 : K) ^ (i.castSucc.val) * (-1 : K) ^ (j.val) = 0 := by
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  rw [hsign, zero_smul]

private lemma cobar_cosimp
    {K A M N : Type} [Field K]
    [AddCommGroup A] [Module K A] [Coalgebra K A]
    [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    (ρM : M →ₗ[K] M ⊗[K] A) (ρN : N →ₗ[K] A ⊗[K] N)
    (hMc : (TensorProduct.assoc K M A A).toLinearMap ∘ₗ ρM.rTensor A ∘ₗ ρM =
      (Coalgebra.comul (R := K)).lTensor M ∘ₗ ρM)
    (hNc : (TensorProduct.assoc K A A N).symm.toLinearMap ∘ₗ ρN.lTensor A ∘ₗ ρN =
      (Coalgebra.comul (R := K)).rTensor N ∘ₗ ρN)
    (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Module K (T n)]
    (e0 : T 0 ≃ₗ[K] N)
    (eSucc : ∀ n, T (n + 1) ≃ₗ[K] A ⊗[K] T n)
    (innerD : ∀ n, Fin (n + 1) → T n →ₗ[K] T (n + 1))
    (δ : ∀ n, Fin (n + 2) → (M ⊗[K] T n) →ₗ[K] (M ⊗[K] T (n + 1)))
    (hI0 : innerD 0 0 =
      (eSucc 0).symm.toLinearMap ∘ₗ (e0.symm.toLinearMap.lTensor A) ∘ₗ ρN ∘ₗ e0.toLinearMap)
    (hIS0 : ∀ k, innerD (k + 1) 0 =
      (eSucc (k + 1)).symm.toLinearMap ∘ₗ
        ((eSucc k).symm.toLinearMap.lTensor A) ∘ₗ
        (TensorProduct.assoc K A A (T k)).toLinearMap ∘ₗ
        ((Coalgebra.comul (R := K) (A := A)).rTensor (T k)) ∘ₗ
        (eSucc k).toLinearMap)
    (hISS : ∀ k (j : Fin (k + 1)), innerD (k + 1) j.succ =
      (eSucc (k + 1)).symm.toLinearMap ∘ₗ
        ((innerD k j).lTensor A) ∘ₗ
        (eSucc k).toLinearMap)
    (hδ0 : ∀ n, δ n 0 =
      ((eSucc n).symm.toLinearMap.lTensor M) ∘ₗ
        (TensorProduct.assoc K M A (T n)).toLinearMap ∘ₗ
        (ρM.rTensor (T n)))
    (hδS : ∀ n (i : Fin (n + 1)), δ n i.succ = (innerD n i).lTensor M) :
    ∀ n (i j : Fin (n + 2)), (i : ℕ) ≤ (j : ℕ) →
      δ (n + 1) j.succ ∘ₗ δ n i = δ (n + 1) i.castSucc ∘ₗ δ n j := by
  have hInner : ∀ n (i j : Fin (n + 1)), (i : ℕ) ≤ (j : ℕ) →
      innerD (n + 1) j.succ ∘ₗ innerD n i = innerD (n + 1) i.castSucc ∘ₗ innerD n j := by
    intro n
    induction n with
    | zero =>
      intro i j _
      fin_cases i; fin_cases j
      change innerD 1 (Fin.succ 0) ∘ₗ innerD 0 0 = innerD 1 0 ∘ₗ innerD 0 0
      rw [hISS 0 0, hIS0 0, hI0]
      apply LinearMap.ext; intro t
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      apply congrArg (eSucc 1).symm
      have h := LinearMap.congr_fun hNc (e0 t)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
      have h2 := congrArg (TensorProduct.assoc K A A N).toLinearMap h
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h2
      have hL : ∀ z : A ⊗[K] N,
          (((eSucc 0).symm.toLinearMap ∘ₗ e0.symm.toLinearMap.lTensor A ∘ₗ ρN ∘ₗ e0.toLinearMap).lTensor A)
            ((e0.symm.toLinearMap.lTensor A) z) =
          ((eSucc 0).symm.toLinearMap.lTensor A)
            ((e0.symm.toLinearMap.lTensor A).lTensor A (ρN.lTensor A z)) := by
        intro z
        refine TensorProduct.induction_on z (by simp) ?_ (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
        intro a x; simp
      rw [hL (ρN (e0 t)), h2]
      refine TensorProduct.induction_on (ρN (e0 t)) (by simp) ?_ (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
      intro a x
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap]
      refine TensorProduct.induction_on (Coalgebra.comul (R := K) a) (by simp) ?_
        (fun u v hu hv => by simp [TensorProduct.add_tmul, map_add, hu, hv])
      intro a1 a2; simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
    | succ k ih =>
      intro i j hij
      refine Fin.cases ?_ ?_ i hij
      · intro _
        refine Fin.cases ?_ ?_ j
        · change innerD (k + 2) (Fin.succ 0) ∘ₗ innerD (k + 1) 0 =
            innerD (k + 2) 0 ∘ₗ innerD (k + 1) 0
          rw [hISS (k + 1) 0, hIS0 k, hIS0 (k + 1)]
          apply LinearMap.ext; intro t
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          apply congrArg (eSucc (k + 2)).symm
          have hco := Coalgebra.coassoc (R := K) (A := A)
          refine TensorProduct.induction_on (eSucc k t) (by simp) ?_
            (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
          intro a v
          simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
          have hca := LinearMap.congr_fun hco a
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hca
          have hL : ∀ x : A ⊗[K] A,
              (((eSucc (k + 1)).symm.toLinearMap ∘ₗ ((eSucc k).symm.toLinearMap.lTensor A) ∘ₗ
                (TensorProduct.assoc K A A (T k)).toLinearMap ∘ₗ
                (Coalgebra.comul (R := K)).rTensor (T k) ∘ₗ (eSucc k).toLinearMap).lTensor A)
                (((eSucc k).symm.toLinearMap.lTensor A)
                  ((TensorProduct.assoc K A A (T k)).toLinearMap (x ⊗ₜ[K] v))) =
              ((eSucc (k + 1)).symm.toLinearMap.lTensor A)
                (((eSucc k).symm.toLinearMap.lTensor A).lTensor A
                  ((TensorProduct.assoc K A A (T k)).toLinearMap.lTensor A
                    ((TensorProduct.assoc K A (A ⊗[K] A) (T k)).toLinearMap
                      ((Coalgebra.comul (R := K)).lTensor A x ⊗ₜ[K] v)))) := by
            intro x
            refine TensorProduct.induction_on x (by simp) ?_
              (fun p q hp hq => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hp hq ⊢; rw [hp, hq])
            intro a1 a2
            simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
              LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

          have hR : ∀ x : A ⊗[K] A,
              ((eSucc (k + 1)).symm.toLinearMap.lTensor A)
                ((TensorProduct.assoc K A A (T (k + 1))).toLinearMap
                  ((Coalgebra.comul (R := K)).rTensor (T (k + 1))
                    (((eSucc k).symm.toLinearMap.lTensor A)
                      ((TensorProduct.assoc K A A (T k)).toLinearMap (x ⊗ₜ[K] v))))) =
              ((eSucc (k + 1)).symm.toLinearMap.lTensor A)
                (((eSucc k).symm.toLinearMap.lTensor A).lTensor A
                  ((TensorProduct.assoc K A A (T k)).toLinearMap.lTensor A
                    ((TensorProduct.assoc K A (A ⊗[K] A) (T k)).toLinearMap
                      ((TensorProduct.assoc K A A A).toLinearMap
                        ((Coalgebra.comul (R := K)).rTensor A x) ⊗ₜ[K] v)))) := by
            intro x
            refine TensorProduct.induction_on x (by simp) ?_
              (fun p q hp hq => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hp hq ⊢; rw [hp, hq])
            intro a1 a2
            simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
              LinearEquiv.coe_toLinearMap]
            refine TensorProduct.induction_on (Coalgebra.comul (R := K) a1) (by simp) ?_
              (fun p q hp hq => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hp hq ⊢; rw [hp, hq])
            intro b1 b2; simp [TensorProduct.assoc_tmul]
          simp only [LinearEquiv.coe_toLinearMap] at hL hR hca ⊢
          rw [hL (Coalgebra.comul (R := K) a), hR (Coalgebra.comul (R := K) a), hca]
        · intro j'
          change innerD (k + 2) j'.succ.succ ∘ₗ innerD (k + 1) 0 =
            innerD (k + 2) 0 ∘ₗ innerD (k + 1) j'.succ
          rw [hISS (k + 1) j'.succ, hIS0 k, hIS0 (k + 1), hISS k j']
          apply LinearMap.ext; intro t
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          apply congrArg (eSucc (k + 2)).symm
          refine TensorProduct.induction_on (eSucc k t) (by simp) ?_
            (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
          intro a u
          simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
          refine TensorProduct.induction_on (Coalgebra.comul (R := K) a) (by simp) ?_
            (fun x y hx hy => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
          intro a1 a2; simp [TensorProduct.assoc_tmul, hISS k j']
      · intro i' hi'
        refine Fin.cases ?_ ?_ j hi'
        · intro h0; exfalso; exact Nat.not_succ_le_zero _ h0
        · intro j' hij'
          have hij'' : (i' : ℕ) ≤ (j' : ℕ) := Nat.le_of_succ_le_succ hij'
          change innerD (k + 2) j'.succ.succ ∘ₗ innerD (k + 1) i'.succ =
            innerD (k + 2) i'.castSucc.succ ∘ₗ innerD (k + 1) j'.succ
          apply LinearMap.ext; intro t
          have hL1 := LinearMap.congr_fun (hISS (k + 1) j'.succ) (innerD (k + 1) i'.succ t)
          have hL2 := LinearMap.congr_fun (hISS k i') t
          have hR1 := LinearMap.congr_fun (hISS (k + 1) i'.castSucc) (innerD (k + 1) j'.succ t)
          have hR2 := LinearMap.congr_fun (hISS k j') t
          have h := LinearMap.congr_fun (congrArg (LinearMap.lTensor A) (ih i' j' hij'')) (eSucc k t)
          simp only [LinearMap.lTensor_comp, LinearMap.comp_apply] at h
          simp only [LinearMap.comp_apply]
          rw [hL1, hL2, hR1, hR2]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          exact congrArg (eSucc (k + 2)).symm h
  intro n i j hij
  refine Fin.cases ?_ ?_ i hij
  · intro _
    refine Fin.cases ?_ ?_ j
    · change δ (n + 1) (Fin.succ 0) ∘ₗ δ n 0 = δ (n + 1) 0 ∘ₗ δ n 0
      rw [hδS (n + 1) 0, hIS0 n, hδ0 n, hδ0 (n + 1)]
      apply LinearMap.ext; intro z
      refine TensorProduct.induction_on z (by simp) ?_
        (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
      intro m t
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap]
      have hm := LinearMap.congr_fun hMc m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
      have hS1 : ∀ w : M ⊗[K] A,
          ((eSucc (n + 1)).symm.toLinearMap.lTensor M)
            ((TensorProduct.assoc K M A (T (n + 1))).toLinearMap
              (ρM.rTensor (T (n + 1))
                (((eSucc n).symm.toLinearMap.lTensor M)
                  ((TensorProduct.assoc K M A (T n)).toLinearMap (w ⊗ₜ[K] t))))) =
          ((eSucc (n + 1)).symm.toLinearMap.lTensor M)
            (((eSucc n).symm.toLinearMap.lTensor A).lTensor M
              (((TensorProduct.assoc K A A (T n)).toLinearMap.lTensor M)
                ((TensorProduct.assoc K M (A ⊗[K] A) (T n)).toLinearMap
                  (((TensorProduct.assoc K M A A).toLinearMap (ρM.rTensor A w)) ⊗ₜ[K] t)))) := by
        intro w
        refine TensorProduct.induction_on w (by simp) ?_
          (fun x y hx hy => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
        intro m1 a
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearEquiv.coe_toLinearMap]
        refine TensorProduct.induction_on (ρM m1) (by simp) ?_
          (fun x y hx hy => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
        intro m2 a2; simp [TensorProduct.assoc_tmul]
      have hS2 : ∀ w : M ⊗[K] A,
          (((eSucc (n + 1)).symm.toLinearMap ∘ₗ ((eSucc n).symm.toLinearMap.lTensor A) ∘ₗ
            (TensorProduct.assoc K A A (T n)).toLinearMap ∘ₗ
            (Coalgebra.comul (R := K)).rTensor (T n) ∘ₗ (eSucc n).toLinearMap).lTensor M)
            (((eSucc n).symm.toLinearMap.lTensor M)
              ((TensorProduct.assoc K M A (T n)).toLinearMap (w ⊗ₜ[K] t))) =
          ((eSucc (n + 1)).symm.toLinearMap.lTensor M)
            (((eSucc n).symm.toLinearMap.lTensor A).lTensor M
              (((TensorProduct.assoc K A A (T n)).toLinearMap.lTensor M)
                ((TensorProduct.assoc K M (A ⊗[K] A) (T n)).toLinearMap
                  ((((Coalgebra.comul (R := K)).lTensor M w)) ⊗ₜ[K] t)))) := by
        intro w
        refine TensorProduct.induction_on w (by simp) ?_
          (fun x y hx hy => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
        intro m1 a
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

      simp only [LinearEquiv.coe_toLinearMap] at hS1 hS2 hm ⊢
      rw [hS2 (ρM m), hS1 (ρM m), ← hm]
    · intro j'
      change δ (n + 1) j'.succ.succ ∘ₗ δ n 0 = δ (n + 1) 0 ∘ₗ δ n j'.succ
      rw [hδS (n + 1) j'.succ, hISS n j', hδ0 n, hδ0 (n + 1), hδS n j']
      apply LinearMap.ext; intro z
      refine TensorProduct.induction_on z (by simp) ?_
        (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
      intro m t
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap]
      refine TensorProduct.induction_on (ρM m) (by simp) ?_
        (fun x y hx hy => by simp only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
      intro m1 a; simp [TensorProduct.assoc_tmul]
  · intro i' hi'
    refine Fin.cases ?_ ?_ j hi'
    · intro h0; exfalso; exact Nat.not_succ_le_zero _ h0
    · intro j' hij'
      have hij'' : (i' : ℕ) ≤ (j' : ℕ) := Nat.le_of_succ_le_succ hij'
      change δ (n + 1) j'.succ.succ ∘ₗ δ n i'.succ =
        δ (n + 1) i'.castSucc.succ ∘ₗ δ n j'.succ
      rw [hδS (n + 1) j'.succ, hδS n i', hδS (n + 1) i'.castSucc, hδS n j',
          ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, hInner n i' j' hij'']

theorem OMA.solution : type_of% @OMA.S_mo_392437.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: General coalgebra cobar complex + trivial coalgebra
    intro K A M N _ _ _ _ _ _ _ _ ρM ρN hMc hMu hNc hNu T _ _ e0 eSucc innerD δ hI0 hIS0 hISS hδ0 hδS d
    have hcos := cobar_cosimp ρM ρN hMc hNc T e0 eSucc innerD δ hI0 hIS0 hISS hδ0 hδS
    have hdsq := cosimp_d_sq δ hcos
    refine ⟨hcos, hdsq, ?_, ?_⟩
    · intro x
      rw [LinearMap.mem_ker]
      change (∑ i : Fin 2, ((-1 : K) ^ (i : ℕ)) • δ 0 i) x = 0 ↔ δ 0 0 x = δ 0 1 x
      rw [Fin.sum_univ_two]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
    · -- Trivial coalgebra A ≃ₗ[K] K
      intro f hfcom hfε hρM hρN
      let s : ∀ n, T n →ₗ[K] T (n + 1) := fun n =>
        (eSucc n).symm.toLinearMap ∘ₗ (TensorProduct.mk K A (T n) (f 1))
      have hs_bij : ∀ n, Function.Bijective (s n) := by
        intro n
        have hmk : Function.Bijective (TensorProduct.mk K A (T n) (f 1)) := by
          let e : T n ≃ₗ[K] A ⊗[K] T n :=
            (TensorProduct.lid K (T n)).symm.trans (TensorProduct.congr f (LinearEquiv.refl K (T n)))
          have heq : (e : T n → A ⊗[K] T n) = TensorProduct.mk K A (T n) (f 1) := by
            funext t; simp [e]
          rw [← heq]; exact e.bijective
        exact (eSucc n).symm.bijective.comp hmk
      have hIs : ∀ n (i : Fin (n + 1)), innerD n i = s n := by
        intro n
        induction n with
        | zero =>
          intro i; fin_cases i; dsimp
          rw [hI0, hρN]
          apply LinearMap.ext; intro t
          simp [s]
        | succ k ih =>
          intro i
          refine Fin.cases ?_ ?_ i
          · rw [hIS0 k]
            apply LinearMap.ext; intro t
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            apply congrArg (eSucc (k + 1)).symm
            have heq : ∀ z : A ⊗[K] T k,
                ((eSucc k).symm.toLinearMap.lTensor A)
                  ((TensorProduct.assoc K A A (T k)).toLinearMap
                    ((Coalgebra.comul (R := K)).rTensor (T k) z)) = f 1 ⊗ₜ[K] (eSucc k).symm z := by
              intro z
              refine TensorProduct.induction_on z (by simp) ?_
                (fun x y hx hy => by simp only [map_add, TensorProduct.tmul_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
              intro a u
              obtain ⟨c, rfl⟩ := f.surjective a
              simp [hfcom c, TensorProduct.assoc_tmul]
              change f c ⊗ₜ[K] (eSucc k).symm (f 1 ⊗ₜ[K] u) =
                f 1 ⊗ₜ[K] (eSucc k).symm (f c ⊗ₜ[K] u)
              have hc : f c = c • f 1 := by rw [← map_smul]; simp
              rw [hc, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul]
            simpa [s] using heq (eSucc k t)
          · intro j
            rw [hISS k j, ih j]
            apply LinearMap.ext; intro t
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            apply congrArg (eSucc (k + 1)).symm
            have heq : ∀ z : A ⊗[K] T k,
                (s k).lTensor A z = f 1 ⊗ₜ[K] (eSucc k).symm z := by
              intro z
              refine TensorProduct.induction_on z (by simp) ?_
                (fun x y hx hy => by simp only [map_add, TensorProduct.tmul_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
              intro a u
              obtain ⟨c, rfl⟩ := f.surjective a
              have hc : f c = c • f 1 := by rw [← map_smul]; simp
              simp only [LinearMap.lTensor_tmul, s, LinearMap.comp_apply,
                LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
              rw [hc, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
                  map_smul, TensorProduct.tmul_smul]
            simpa [s] using heq (eSucc k t)
      have hδeq : ∀ n (i : Fin (n + 2)), δ n i = (s n).lTensor M := by
        intro n i
        refine Fin.cases ?_ ?_ i
        · rw [hδ0 n, hρM]
          apply LinearMap.ext; intro z
          refine TensorProduct.induction_on z (by simp) ?_
            (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
          intro m t
          simp [s, TensorProduct.assoc_tmul]
        · intro j; rw [hδS n j, hIs n j]
      have hd_eq : ∀ n, d n = (if Even n then (0 : K) else 1) • (s n).lTensor M := by
        intro n
        change (∑ i : Fin (n + 2), ((-1 : K) ^ (i : ℕ)) • δ n i) = _
        simp_rw [hδeq n]
        rw [← Finset.sum_smul, alt_sum_fin n K]
      have hsM_bij : ∀ n, Function.Bijective ((s n).lTensor M) := by
        intro n
        let e : T n ≃ₗ[K] T (n + 1) := LinearEquiv.ofBijective (s n) (hs_bij n)
        exact (TensorProduct.congr (LinearEquiv.refl K M) e).bijective
      constructor
      · simp [hd_eq 0]
      · intro n
        by_cases hn : Even n
        · have hodd : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
          rw [hd_eq (n + 1), hd_eq n, if_neg hodd, one_smul, if_pos hn, zero_smul,
              LinearMap.range_zero, LinearMap.ker_eq_bot.mpr (hsM_bij (n + 1)).1]
        · have heven : Even (n + 1) := by simpa [Nat.even_add_one] using hn
          rw [hd_eq (n + 1), hd_eq n, if_pos heven, zero_smul, if_neg hn, one_smul,
              LinearMap.ker_zero, LinearMap.range_eq_top.mpr (hsM_bij n).2]
  · -- Part 2: Non-simply-connected counterexamples (ZMod 2 over Q, ZMod 3 over ZMod 2)
    intro K G _ _ _ _ hcase
    have hcomul_ge : ∀ g : G,
        Coalgebra.comul (R := K) (Pi.single g (1 : K) : G → K) =
          (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (Pi.single g (1 : K) : G → K) := by
      intro g
      simp [Pi.comul_single]
    have hε_ge : ∀ g : G,
        Coalgebra.counit (R := K) (Pi.single g (1 : K) : G → K) = 1 := by
      intro g
      simp [Pi.counit_single]
    have hcomul_g : ∀ f : G → K,
        Coalgebra.comul (R := K) f =
          ∑ h : G, f h • ((Pi.single h (1 : K) : G → K) ⊗ₜ[K] (Pi.single h (1 : K) : G → K)) := by
      intro f
      have hf : f = ∑ h : G, f h • (Pi.single h (1 : K) : G → K) := by
        funext x; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hf]
      simp [map_sum, map_smul, hcomul_ge]
    have hmain : ∀ [instC : Coalgebra K (G → K)],
        (∀ f : G → K, @Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct f =
          ∑ h : G, f h • (Pi.single h (1 : K) ⊗ₜ[K] Pi.single h (1 : K))) →
        (∀ g : G, @Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct (Pi.single g (1 : K) : G → K) =
          (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (Pi.single g (1 : K) : G → K)) →
        (∀ g : G, @Coalgebra.counit K (G → K) _ _ _ instC.toCoalgebraStruct (Pi.single g (1 : K) : G → K) = 1) →
        ∀ (ρM : (G → K) →ₗ[K] (G → K) ⊗[K] (G → K)) (ρN : K →ₗ[K] (G → K) ⊗[K] K)
          (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Module K (T n)]
          (e0 : T 0 ≃ₗ[K] K) (eSucc : ∀ n, T (n + 1) ≃ₗ[K] (G → K) ⊗[K] T n)
          (innerD : ∀ n, Fin (n + 1) → T n →ₗ[K] T (n + 1))
          (δ : ∀ n, Fin (n + 2) → (G → K) ⊗[K] T n →ₗ[K] (G → K) ⊗[K] T (n + 1)),
          ρM = @Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct →
          ρN 1 = (Pi.single 0 (1 : K) : G → K) ⊗ₜ[K] (1 : K) →
          innerD 0 0 = (eSucc 0).symm.toLinearMap ∘ₗ e0.symm.toLinearMap.lTensor (G → K) ∘ₗ ρN ∘ₗ e0.toLinearMap →
          (∀ k, innerD (k + 1) 0 = (eSucc (k + 1)).symm.toLinearMap ∘ₗ ((eSucc k).symm.toLinearMap.lTensor (G → K)) ∘ₗ
            (TensorProduct.assoc K (G → K) (G → K) (T k)).toLinearMap ∘ₗ
            (@Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct).rTensor (T k) ∘ₗ (eSucc k).toLinearMap) →
          (∀ k (j : Fin (k + 1)), innerD (k + 1) j.succ = (eSucc (k + 1)).symm.toLinearMap ∘ₗ (innerD k j).lTensor (G → K) ∘ₗ (eSucc k).toLinearMap) →
          (∀ n, δ n 0 = ((eSucc n).symm.toLinearMap.lTensor (G → K)) ∘ₗ
            (TensorProduct.assoc K (G → K) (G → K) (T n)).toLinearMap ∘ₗ ρM.rTensor (T n)) →
          (∀ n (i : Fin (n + 1)), δ n i.succ = (innerD n i).lTensor (G → K)) →
          let d : ∀ n, (G → K) ⊗[K] T n →ₗ[K] (G → K) ⊗[K] T (n + 1) :=
            fun n => ∑ i : Fin (n + 2), ((-1 : K) ^ (i : ℕ)) • δ n i
          (∀ n, d (n + 1) ∘ₗ d n = 0) ∧
          Module.finrank K (LinearMap.ker (d 0)) = 1 ∧
          (∀ n, LinearMap.ker (d (n + 1)) = LinearMap.range (d n)) ∧
          Module.finrank K (G → K) ≠ Module.finrank K (LinearMap.ker (d 0)) := by
      intro instC hcomul_all hcomul_e hε_e ρM ρN T _ _ e0 eSucc innerD δ hρM hρN1 hI0 hIS0 hISS hδ0 hδS d
      have hρN : ρN = TensorProduct.mk K (G → K) K (Pi.single 0 (1 : K) : G → K) := by
        apply LinearMap.ext; intro c
        have hc : c = c • (1 : K) := by simp
        rw [hc, map_smul, map_smul, hρN1]; simp
      have hMc : (TensorProduct.assoc K (G → K) (G → K) (G → K)).toLinearMap ∘ₗ
          ρM.rTensor (G → K) ∘ₗ ρM =
          (@Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct).lTensor (G → K) ∘ₗ ρM := by
        rw [hρM]; exact @Coalgebra.coassoc K (G → K) _ _ _ instC
      have hNc : (TensorProduct.assoc K (G → K) (G → K) K).symm.toLinearMap ∘ₗ
          ρN.lTensor (G → K) ∘ₗ ρN =
          (@Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct).rTensor K ∘ₗ ρN := by
        apply LinearMap.ext; intro c
        have hc : c = c • (1 : K) := by simp
        rw [hc, map_smul, map_smul]
        congr 1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hρN, TensorProduct.mk_apply,
          LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, hcomul_e 0, TensorProduct.assoc_symm_tmul]
      have hcos := cobar_cosimp ρM ρN hMc hNc T e0 eSucc innerD δ hI0 hIS0 hISS hδ0 hδS
      have hdsq := cosimp_d_sq δ hcos
      -- Compute ker (d 0) = span {e_0 ⊗ e0.symm 1}, finrank = 1!
      have hker0 : Module.finrank K (LinearMap.ker (d 0)) = 1 := by
        let φ : K →ₗ[K] (G → K) ⊗[K] T 0 :=
          { toFun := fun c => c • ((Pi.single 0 (1 : K) : G → K) ⊗ₜ[K] e0.symm 1)
            map_add' := fun c1 c2 => add_smul c1 c2 ((Pi.single 0 (1 : K) : G → K) ⊗ₜ[K] e0.symm 1)
            map_smul' := fun c1 c2 => by simp [mul_smul] }
        have hmem : ∀ c : K, φ c ∈ LinearMap.ker (d 0) := by
          intro c
          rw [LinearMap.mem_ker]
          change (∑ i : Fin 2, ((-1 : K) ^ (i : ℕ)) • δ 0 i) (φ c) = 0
          rw [Fin.sum_univ_two]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, Fin.val_zero, Fin.val_one,
            pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
          change δ 0 0 (φ c) = δ 0 (Fin.succ 0) (φ c)
          rw [hδ0 0, hδS 0 0, hI0, hρM]
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hcomul_e 0, hρN,
            TensorProduct.mk_apply, TensorProduct.assoc_tmul]
        let eEquiv : (G → K) ⊗[K] T 0 ≃ₗ[K] (G → K) :=
          (TensorProduct.congr (LinearEquiv.refl K (G → K)) e0).trans
            (TensorProduct.rid K (G → K))
        have hsub : ∀ x ∈ LinearMap.ker (d 0), ∃ c : K, x = φ c := by
          intro x hx
          have heq0 : δ 0 0 x = δ 0 (Fin.succ 0) x := by
            rw [LinearMap.mem_ker] at hx
            change (∑ i : Fin 2, ((-1 : K) ^ (i : ℕ)) • δ 0 i) x = 0 at hx
            rw [Fin.sum_univ_two] at hx
            simp only [LinearMap.add_apply, LinearMap.smul_apply, Fin.val_zero, Fin.val_one,
              pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hx
            exact hx
          let f : G → K := eEquiv x
          have hxf : x = f ⊗ₜ[K] e0.symm 1 := by
            apply eEquiv.injective
            simp [f, eEquiv]
          have hf0 : ∀ g : G, g ≠ 0 → f g = 0 := by
            intro g hg
            let evalInner : ((G → K) ⊗[K] T 0) →ₗ[K] K :=
              TensorProduct.lift
                ({ toFun := fun w =>
                    ({ toFun := fun y => w g * e0 y
                       map_add' := fun y1 y2 => by rw [map_add, mul_add]
                       map_smul' := fun c y => by
                         change w g * e0 (c • y) = c * (w g * e0 y)
                         rw [map_smul, smul_eq_mul, mul_left_comm] } : T 0 →ₗ[K] K)
                   map_add' := fun w1 w2 => by apply LinearMap.ext; intro y; exact add_mul (w1 g) (w2 g) (e0 y)
                   map_smul' := fun c w => by apply LinearMap.ext; intro y; exact mul_assoc c (w g) (e0 y) } :
                   (G → K) →ₗ[K] (T 0 →ₗ[K] K))
            let evalGG : ((G → K) ⊗[K] T 1) →ₗ[K] K :=
              TensorProduct.lift
                ({ toFun := fun u =>
                    ({ toFun := fun v => u g * evalInner (eSucc 0 v)
                       map_add' := fun v1 v2 => by dsimp; rw [map_add, map_add, mul_add]
                       map_smul' := fun c v => by
                         change u g * evalInner (eSucc 0 (c • v)) = c * (u g * evalInner (eSucc 0 v))
                         rw [map_smul, map_smul, smul_eq_mul, mul_left_comm] } : T 1 →ₗ[K] K)
                   map_add' := fun u1 u2 => by apply LinearMap.ext; intro v; exact add_mul (u1 g) (u2 g) (evalInner (eSucc 0 v))
                   map_smul' := fun c u => by apply LinearMap.ext; intro v; exact mul_assoc c (u g) (evalInner (eSucc 0 v)) } :
                   (G → K) →ₗ[K] (T 1 →ₗ[K] K))
            have hval := congrArg evalGG heq0
            rw [hxf, hδ0 0, hδS 0 0, hI0, hρM] at hval
            simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
              LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hρN] at hval
            have hL : evalGG (((eSucc 0).symm.toLinearMap.lTensor (G → K))
                ((TensorProduct.assoc K (G → K) (G → K) (T 0))
                  ((@Coalgebra.comul K (G → K) _ _ _ instC.toCoalgebraStruct f) ⊗ₜ[K] e0.symm 1))) = f g := by
              rw [hcomul_all f]
              simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul', TensorProduct.assoc_tmul,
                evalGG, evalInner, Pi.single_apply, hg]
            rw [hL] at hval
            simpa [evalGG, evalInner, Pi.single_apply, hg.symm] using hval
          refine ⟨f 0, ?_⟩
          rw [hxf]
          have hfeq : f = f 0 • (Pi.single 0 (1 : K) : G → K) := by
            ext g
            by_cases hg : g = 0
            · subst hg; simp
            · simp [hf0 g hg, Pi.single_apply, hg]
          rw [hfeq, ← TensorProduct.smul_tmul']
          simp [φ]
        let eKer : K ≃ₗ[K] LinearMap.ker (d 0) :=
          { toFun := fun c => ⟨φ c, hmem c⟩
            invFun := fun x => eEquiv x.val 0
            left_inv := fun c => by simp [φ, eEquiv]
            right_inv := fun ⟨x, hx⟩ => by
              obtain ⟨c, rfl⟩ := hsub x hx
              ext; simp [φ, eEquiv]
            map_add' := fun c1 c2 => by ext; simp [map_add]
            map_smul' := fun c1 c2 => by apply Subtype.ext; change φ (c1 • c2) = c1 • φ c2; exact map_smul φ c1 c2 }
        rw [← LinearEquiv.finrank_eq eKer, Module.finrank_self]
      -- Contracting homotopy h n : C (n+1) → C n sending e_g ⊗ (e_h ⊗ t) ↦ δ_{g,h} (e_g ⊗ t)!
      let diag : ((G → K) ⊗[K] (G → K)) →ₗ[K] (G → K) :=
        TensorProduct.lift
          { toFun := fun u =>
              { toFun := fun v => u * v
                map_add' := fun v1 v2 => mul_add u v1 v2
                map_smul' := fun c v => mul_smul_comm c u v }
            map_add' := fun u1 u2 => by ext v; simp [add_mul]
            map_smul' := fun c u => by ext v; simp [smul_mul_assoc] }
      let h : ∀ n, ((G → K) ⊗[K] T (n + 1)) →ₗ[K] ((G → K) ⊗[K] T n) := fun n =>
        diag.rTensor (T n) ∘ₗ
          (TensorProduct.assoc K (G → K) (G → K) (T n)).symm.toLinearMap ∘ₗ
          ((eSucc n).toLinearMap.lTensor (G → K))
      have hh_tmul : ∀ n (g k : G) (t : T n),
          h n (Pi.single g (1 : K) ⊗ₜ[K] (eSucc n).symm (Pi.single k (1 : K) ⊗ₜ[K] t)) =
            if g = k then Pi.single g (1 : K) ⊗ₜ[K] t else 0 := by
        intro n g k t
        simp only [h, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          diag, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hgk : g = k
        · subst hgk
          rw [if_pos rfl]
          have : (Pi.single g (1 : K) : G → K) * Pi.single g (1 : K) = Pi.single g 1 := by
            ext x; simp [Pi.single_apply]
          rw [this]
        · rw [if_neg hgk]
          have : (Pi.single g (1 : K) : G → K) * Pi.single k (1 : K) = 0 := by
            ext x; simp only [Pi.mul_apply, Pi.zero_apply, Pi.single_apply]
            split_ifs with h1 h2
            · exact False.elim (hgk (h1.symm.trans h2))
            · ring
            · ring
            · ring
          rw [this, TensorProduct.zero_tmul]
      have hcontr : ∀ n, h (n + 1) ∘ₗ d (n + 1) + d n ∘ₗ h n = LinearMap.id := by
        intro n
        apply LinearMap.ext; intro z
        refine TensorProduct.induction_on z (by simp) ?_
          (fun x y hx hy => by simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy])
        intro u w
        have hu : u = ∑ g : G, u g • (Pi.single g (1 : K) : G → K) := by
          ext x; simp [Finset.sum_apply, Pi.single_apply]
        rw [hu, TensorProduct.sum_tmul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← TensorProduct.smul_tmul', map_smul, map_smul]
        congr 1
        let v := eSucc n w
        have hv : w = (eSucc n).symm v := ((eSucc n).symm_apply_apply w).symm
        rw [hv]
        refine TensorProduct.induction_on v (by simp) ?_
          (fun x y hx hy => by simp [map_add, TensorProduct.tmul_add, hx, hy])
        intro y t
        have hy : y = ∑ k : G, y k • (Pi.single k (1 : K) : G → K) := by
          ext x; simp [Finset.sum_apply, Pi.single_apply]
        rw [hy, TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
        congr 1
        -- Now evaluate (h (n+1) ∘ d (n+1) + d n ∘ h n) on e_g ⊗ eSucc.symm (e_k ⊗ t)!
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
        change h (n + 1) ((∑ i : Fin (n + 3), ((-1 : K) ^ (i : ℕ)) • δ (n + 1) i)
            ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) +
          (∑ j : Fin (n + 2), ((-1 : K) ^ (j : ℕ)) • δ n j)
            (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) = _
        rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
        have hsum1 :
            (∑ i : Fin (n + 3), ((-1 : K) ^ (i : ℕ)) • δ (n + 1) i
              ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) =
            δ (n + 1) 0 ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)) +
            (-(δ (n + 1) (Fin.succ 0) ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) +
              ∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 2)) •
                δ (n + 1) j.succ.succ ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hneg : ∀ y : (G → K) ⊗[K] T (n + 2), (-1 : K) • y = -y := fun y => neg_one_smul K y
          have hadd2 : ∀ m : ℕ, m + 1 + 1 = m + 2 := fun _ => rfl
          simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one, one_smul, hneg, hadd2]
        have hsum2 :
            (∑ j : Fin (n + 2), ((-1 : K) ^ (j : ℕ)) • δ n j
              (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)))) =
            δ n 0 (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) +
            ∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 1)) •
              δ n j.succ (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) := by
          rw [Fin.sum_univ_succ]
          simp [pow_zero, one_smul]
        rw [show (∑ x : Fin (n + 3), h (n + 1) (((-1 : K) ^ (x : ℕ) • δ (n + 1) x)
              ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)))) =
            h (n + 1) (∑ i : Fin (n + 3), ((-1 : K) ^ (i : ℕ)) • δ (n + 1) i
              ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) by
              simp [map_sum, LinearMap.smul_apply]]
        simp only [LinearMap.smul_apply] at hsum1 hsum2 ⊢
        rw [hsum1, hsum2]
        simp only [map_add, map_neg, map_sum, map_smul]
        have h0 : h (n + 1) (δ (n + 1) 0 ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) =
            (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) := by
          rw [hδ0 (n + 1), hρM]
          simp [hcomul_e g, TensorProduct.assoc_tmul, hh_tmul]
        have h1 : h (n + 1) (δ (n + 1) (Fin.succ 0) ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) =
            if g = k then (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) else 0 := by
          rw [hδS (n + 1) 0, hIS0 n]
          simp [hcomul_e k, TensorProduct.assoc_tmul, hh_tmul]
        have h0' : δ n 0 (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))) =
            if g = k then (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) else 0 := by
          rw [hh_tmul n g k t]
          split_ifs with hgk
          · subst hgk; rw [hδ0 n, hρM]; simp [hcomul_e g, TensorProduct.assoc_tmul]
          · simp
        have htail :
            (∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 2)) •
              h (n + 1) (δ (n + 1) j.succ.succ ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)))) +
            (∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 1)) •
              δ n j.succ (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)))) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hδS (n + 1) j.succ, hISS n j, hδS n j, hh_tmul n g k t]
          simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply]
          rw [hh_tmul (n + 1) g k (innerD n j t)]
          split_ifs with hgk
          · simp only [LinearMap.lTensor_tmul, ← add_smul]
            have hsign : (-1 : K) ^ (j.val + 2) + (-1 : K) ^ (j.val + 1) = 0 := by
              rw [show j.val + 2 = (j.val + 1) + 1 by omega, pow_succ]; ring
            rw [hsign, zero_smul]
          · simp
        rw [h0, h1, h0']
        have hre :
            (Pi.single g (1 : K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) +
              (-(if g = k then (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) else 0) +
                ∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 2)) •
                  h (n + 1) (δ (n + 1) j.succ.succ ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))))) +
            ((if g = k then (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) else 0) +
              ∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 1)) •
                δ n j.succ (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)))) =
            (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t) +
              ((∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 2)) •
                  h (n + 1) (δ (n + 1) j.succ.succ ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t)))) +
               (∑ j : Fin (n + 1), ((-1 : K) ^ (j.val + 1)) •
                  δ n j.succ (h n ((Pi.single g (1 : K) : G → K) ⊗ₜ[K] (eSucc n).symm ((Pi.single k (1 : K) : G → K) ⊗ₜ[K] t))))) := by abel
        exact (by simpa using hre.trans (by rw [htail, add_zero]))
      have hexact : ∀ n, LinearMap.ker (d (n + 1)) = LinearMap.range (d n) := by
        intro n
        apply le_antisymm
        · intro x hx
          rw [LinearMap.mem_ker] at hx
          have := LinearMap.congr_fun (hcontr n) x
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx,
            map_zero, zero_add] at this
          exact ⟨h n x, this⟩
        · rintro _ ⟨y, rfl⟩
          rw [LinearMap.mem_ker]
          exact LinearMap.congr_fun (hdsq n) y
      have hne : Module.finrank K (G → K) ≠ Module.finrank K (LinearMap.ker (d 0)) := by
        rw [hker0, Module.finrank_pi]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ZMod.card]
      exact ⟨hdsq, hker0, hexact, hne⟩
    exact ⟨inferInstance, hcomul_ge, hε_ge, @hmain inferInstance hcomul_g hcomul_ge hε_ge⟩
