import OMAStatements.S_mo_392437
import Mathlib

namespace OMA_H_S
open TensorProduct

theorem dd {K : Type} [Field K] (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (δ : ∀ n, Fin (n + 2) → C n →ₗ[K] C (n+1))
    (h : ∀ n (i j : Fin (n + 2)), (i : ℕ) ≤ (j : ℕ) →
        δ (n + 1) j.succ ∘ₗ δ n i = δ (n + 1) i.castSucc ∘ₗ δ n j) (n : ℕ) :
    (∑ i : Fin (n+1+2), ((-1 : K) ^ (i : ℕ)) • δ (n+1) i) ∘ₗ (∑ i : Fin (n+2), ((-1 : K) ^ (i : ℕ)) • δ n i) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.zero_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => if hp : (p.2 : ℕ) < (p.1 : ℕ) then
      (⟨p.2, by omega⟩, ⟨(p.1 : ℕ) - 1, by omega⟩) else (⟨(p.2 : ℕ) + 1, by omega⟩, ⟨p.1, by omega⟩))
    ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨a, i⟩ _
    dsimp only
    split_ifs with hp
    · have e := LinearMap.congr_fun (h n i ⟨(a:ℕ)-1, by omega⟩ (by simp; omega)) x
      have ha : (⟨(a:ℕ)-1, by omega⟩ : Fin (n+2)).succ = a := by
        ext; simp; omega
      rw [ha] at e
      simp only [LinearMap.comp_apply] at e
      have hc : (⟨(i:ℕ), by omega⟩ : Fin (n+1+2)) = i.castSucc := rfl
      rw [hc, e]
      have hs : ((-1:K))^(a:ℕ) = (-1)^((a:ℕ)-1) * (-1) := by
        rw [← pow_succ]; congr 1; omega
      simp only [Fin.val_castSucc]
      rw [hs, ← add_smul]
      convert zero_smul K _ using 2
      ring
    · have e := LinearMap.congr_fun (h n ⟨(a:ℕ), by omega⟩ i (by simp; omega)) x
      simp only [LinearMap.comp_apply] at e
      have hs : (⟨(i:ℕ)+1, by omega⟩ : Fin (n+1+2)) = i.succ := rfl
      have hc : (⟨(a:ℕ), by omega⟩ : Fin (n+2)).castSucc = a := by ext; simp
      rw [hc] at e
      rw [hs, e]
      simp only [Fin.val_succ]
      rw [← add_smul]
      convert zero_smul K _ using 2
      ring
  · rintro ⟨a, i⟩ _ _
    dsimp only
    split_ifs with hp <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega
  · rintro ⟨a, i⟩ _
    dsimp only
    by_cases hp : (i:ℕ) < (a:ℕ)
    · have : ¬ ((a:ℕ)-1 < (i:ℕ)) := by omega
      simp only [hp, this, dif_pos, dif_neg, not_false_eq_true, Prod.ext_iff, Fin.ext_iff]
      constructor <;> first | trivial | omega
    · have : (a:ℕ) < (i:ℕ)+1 := by omega
      simp only [hp, this, dif_pos, dif_neg, not_false_eq_true, Prod.ext_iff, Fin.ext_iff]
      constructor <;> first | trivial | omega

theorem cosimp {K A M N : Type} [Field K]
    [AddCommGroup A] [Module K A] [Coalgebra K A]
    [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    (ρM : M →ₗ[K] M ⊗[K] A) (ρN : N →ₗ[K] A ⊗[K] N)
    (hM : (TensorProduct.assoc K M A A).toLinearMap ∘ₗ ρM.rTensor A ∘ₗ ρM =
        (Coalgebra.comul (R := K)).lTensor M ∘ₗ ρM)
    (hN : (TensorProduct.assoc K A A N).symm.toLinearMap ∘ₗ ρN.lTensor A ∘ₗ ρN =
        (Coalgebra.comul (R := K)).rTensor N ∘ₗ ρN)
    (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Module K (T n)]
    (e0 : T 0 ≃ₗ[K] N)
    (f : ∀ n, T (n + 1) ≃ₗ[K] A ⊗[K] T n)
    (innerD : ∀ n, Fin (n + 1) → T n →ₗ[K] T (n + 1))
    (δ : ∀ n, Fin (n + 2) → (M ⊗[K] T n) →ₗ[K] (M ⊗[K] T (n + 1)))
    (h00 : innerD 0 0 = (f 0).symm.toLinearMap ∘ₗ (e0.symm.toLinearMap.lTensor A) ∘ₗ ρN ∘ₗ e0.toLinearMap)
    (hk0 : ∀ k, innerD (k + 1) 0 =
        (f (k + 1)).symm.toLinearMap ∘ₗ
          ((f k).symm.toLinearMap.lTensor A) ∘ₗ
          (TensorProduct.assoc K A A (T k)).toLinearMap ∘ₗ
          ((Coalgebra.comul (R := K) (A := A)).rTensor (T k)) ∘ₗ
          (f k).toLinearMap)
    (hks : ∀ k (j : Fin (k + 1)), innerD (k + 1) j.succ =
        (f (k + 1)).symm.toLinearMap ∘ₗ ((innerD k j).lTensor A) ∘ₗ (f k).toLinearMap)
    (d0 : ∀ n, δ n 0 = ((f n).symm.toLinearMap.lTensor M) ∘ₗ
          (TensorProduct.assoc K M A (T n)).toLinearMap ∘ₗ (ρM.rTensor (T n)))
    (ds : ∀ n (i : Fin (n + 1)), δ n i.succ = (innerD n i).lTensor M) :
    ∀ n (i j : Fin (n + 2)), (i : ℕ) ≤ (j : ℕ) →
        δ (n + 1) j.succ ∘ₗ δ n i = δ (n + 1) i.castSucc ∘ₗ δ n j := by
  have inner : ∀ n (i j : Fin (n+1)), (i : ℕ) ≤ (j : ℕ) →
      innerD (n+1) j.succ ∘ₗ innerD n i = innerD (n+1) i.castSucc ∘ₗ innerD n j := by
    intro n
    induction n with
    | zero =>
      intro i j _
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Fin.castSucc_zero, hks 0 0, hk0 0, h00]
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      congr 1
      have key : ∀ u : A ⊗[K] N,
          LinearMap.lTensor A ((f 0).symm.toLinearMap ∘ₗ e0.symm.toLinearMap.lTensor A ∘ₗ ρN ∘ₗ e0.toLinearMap)
            (e0.symm.toLinearMap.lTensor A u)
          = LinearMap.lTensor A ((f 0).symm.toLinearMap ∘ₗ e0.symm.toLinearMap.lTensor A)
            (ρN.lTensor A u) := by
        intro u
        induction u with
        | zero => simp
        | tmul a b => simp
        | add a b ha hb => simp only [map_add, ha, hb]
      have key2 : ∀ u : A ⊗[K] N,
          LinearMap.lTensor A (f 0).symm.toLinearMap (TensorProduct.assoc K A A (T 0)
            (LinearMap.rTensor (T 0) (Coalgebra.comul (R := K)) (e0.symm.toLinearMap.lTensor A u)))
          = LinearMap.lTensor A ((f 0).symm.toLinearMap ∘ₗ e0.symm.toLinearMap.lTensor A)
            (TensorProduct.assoc K A A N (LinearMap.rTensor N (Coalgebra.comul (R := K)) u)) := by
        intro u
        induction u with
        | zero => simp
        | tmul a b =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
          generalize Coalgebra.comul (R := K) a = w
          induction w with
          | zero => simp
          | tmul c d => simp
          | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
        | add a b ha hb => simp only [map_add, ha, hb]
      have hc := LinearMap.congr_fun hN (e0 x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
      rw [key, key2, ← hc, LinearEquiv.apply_symm_apply]
    | succ k ih =>
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, hks (k+1) 0, hk0 (k+1), hk0 k]
          apply LinearMap.ext; intro x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          congr 1
          generalize f k x = t
          induction t with
          | zero => simp
          | tmul a y =>
            simp only [LinearMap.rTensor_tmul]
            have h1 : ∀ u : A ⊗[K] A,
                LinearMap.lTensor A ((f (k+1)).symm.toLinearMap ∘ₗ
                  (f k).symm.toLinearMap.lTensor A ∘ₗ
                  (TensorProduct.assoc K A A (T k)).toLinearMap ∘ₗ
                  (Coalgebra.comul (R := K)).rTensor (T k) ∘ₗ (f k).toLinearMap)
                  ((f k).symm.toLinearMap.lTensor A (TensorProduct.assoc K A A (T k) (u ⊗ₜ y)))
                = LinearMap.lTensor A ((f (k+1)).symm.toLinearMap ∘ₗ
                    LinearMap.lTensor A ((f k).symm.toLinearMap ∘ₗ (TensorProduct.mk K A (T k)).flip y))
                    ((Coalgebra.comul (R := K)).lTensor A u) := by
              intro u
              induction u with
              | zero => simp
              | tmul b c =>
                simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
                  LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul]
                congr 2
                generalize Coalgebra.comul (R := K) c = w
                induction w with
                | zero => simp
                | tmul c d => simp
                | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
              | add b c hb hc => simp only [add_tmul, map_add, hb, hc]
            have h2 : ∀ u : A ⊗[K] A,
                LinearMap.lTensor A (f (k+1)).symm.toLinearMap (TensorProduct.assoc K A A (T (k+1))
                  ((Coalgebra.comul (R := K)).rTensor (T (k+1))
                    ((f k).symm.toLinearMap.lTensor A (TensorProduct.assoc K A A (T k) (u ⊗ₜ y)))))
                = LinearMap.lTensor A ((f (k+1)).symm.toLinearMap ∘ₗ
                    LinearMap.lTensor A ((f k).symm.toLinearMap ∘ₗ (TensorProduct.mk K A (T k)).flip y))
                    (TensorProduct.assoc K A A A ((Coalgebra.comul (R := K)).rTensor A u)) := by
              intro u
              induction u with
              | zero => simp
              | tmul b c =>
                simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
                  LinearEquiv.coe_coe]
                generalize Coalgebra.comul (R := K) b = w
                induction w with
                | zero => simp
                | tmul c d => simp
                | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
              | add b c hb hc => simp only [add_tmul, map_add, hb, hc]
            rw [h1, h2, Coalgebra.coassoc_apply]
          | add a b ha hb => simp only [map_add, ha, hb]
        | succ j =>
          rw [Fin.castSucc_zero, hks (k+1) j.succ, hk0 (k+1), hk0 k, hks k j]
          apply LinearMap.ext; intro x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          congr 1
          generalize f k x = t
          induction t with
          | zero => simp
          | tmul a y =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
              LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
            generalize Coalgebra.comul (R := K) a = w
            induction w with
            | zero => simp
            | tmul c d => simp [hks k j]
            | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
          | add a b ha hb => simp only [map_add, ha, hb]
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          have hij' : (i:ℕ) ≤ (j:ℕ) := by simpa using hij
          rw [Fin.castSucc_succ, hks (k+1) j.succ, hks (k+1) i.castSucc]
          apply LinearMap.ext; intro x
          have e : ∀ (l : Fin (k+1)) (y : T (k+1)),
              f (k+1) (innerD (k+1) l.succ y) = LinearMap.lTensor A (innerD k l) (f k y) := by
            intro l y
            rw [hks]; simp
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [e i, e j, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ih i j hij',
            LinearMap.lTensor_comp, LinearMap.comp_apply]
  intro n i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, ds (n+1) 0, d0 (n+1), d0 n, hk0 n]
      apply TensorProduct.ext'
      intro m y
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
      have h1 : ∀ u : M ⊗[K] A,
          LinearMap.lTensor M ((f (n+1)).symm.toLinearMap ∘ₗ
            (f n).symm.toLinearMap.lTensor A ∘ₗ
            (TensorProduct.assoc K A A (T n)).toLinearMap ∘ₗ
            (Coalgebra.comul (R := K)).rTensor (T n) ∘ₗ (f n).toLinearMap)
            ((f n).symm.toLinearMap.lTensor M (TensorProduct.assoc K M A (T n) (u ⊗ₜ y)))
          = LinearMap.lTensor M ((f (n+1)).symm.toLinearMap ∘ₗ
              LinearMap.lTensor A ((f n).symm.toLinearMap ∘ₗ (TensorProduct.mk K A (T n)).flip y))
              ((Coalgebra.comul (R := K)).lTensor M u) := by
        intro u
        induction u with
        | zero => simp
        | tmul b c =>
          simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul]
          congr 2
          generalize Coalgebra.comul (R := K) c = w
          induction w with
          | zero => simp
          | tmul c d => simp
          | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
        | add b c hb hc => simp only [add_tmul, map_add, hb, hc]
      have h2 : ∀ u : M ⊗[K] A,
          LinearMap.lTensor M (f (n+1)).symm.toLinearMap (TensorProduct.assoc K M A (T (n+1))
            (ρM.rTensor (T (n+1))
              ((f n).symm.toLinearMap.lTensor M (TensorProduct.assoc K M A (T n) (u ⊗ₜ y)))))
          = LinearMap.lTensor M ((f (n+1)).symm.toLinearMap ∘ₗ
              LinearMap.lTensor A ((f n).symm.toLinearMap ∘ₗ (TensorProduct.mk K A (T n)).flip y))
              (TensorProduct.assoc K M A A (ρM.rTensor A u)) := by
        intro u
        induction u with
        | zero => simp
        | tmul b c =>
          simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
            LinearEquiv.coe_coe]
          generalize ρM b = w
          induction w with
          | zero => simp
          | tmul c d => simp
          | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
        | add b c hb hc => simp only [add_tmul, map_add, hb, hc]
      have hc := LinearMap.congr_fun hM m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
      rw [h1, h2, hc]
    | succ j =>
      rw [Fin.castSucc_zero, ds (n+1) j.succ, d0 (n+1), d0 n, ds n j, hks n j]
      apply TensorProduct.ext'
      intro m y
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
      generalize ρM m = w
      induction w with
      | zero => simp
      | tmul c d => simp
      | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      have hij' : (i:ℕ) ≤ (j:ℕ) := by simpa using hij
      rw [Fin.castSucc_succ, ds (n+1) j.succ, ds n i, ds (n+1) i.castSucc, ds n j,
        ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, inner n i j hij']

end OMA_H_S

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_392437.main := by
  constructor
  · intro K A M N _ _ _ _ _ _ _ _ ρM ρN hM _ hN _ T _ _ e0 f innerD δ h00 hk0 hks d0 ds d
    have cs := OMA_H_S.cosimp ρM ρN hM hN T e0 f innerD δ h00 hk0 hks d0 ds
    refine ⟨cs, fun n => OMA_H_S.dd (fun n => M ⊗[K] T n) δ cs n, ?_, ?_⟩
    · intro x
      have : d 0 x = δ 0 0 x - δ 0 1 x := by
        simp [d, Fin.sum_univ_two, sub_eq_add_neg]
      rw [LinearMap.mem_ker, this, sub_eq_zero]
    · intro φ hc _ hρM hρN
      let s : ∀ n, T n →ₗ[K] T (n+1) := fun n =>
        (f n).symm.toLinearMap ∘ₗ TensorProduct.mk K A (T n) (φ 1)
      have hφ : ∀ a : A, a = (φ.symm a) • φ 1 := by
        intro a
        rw [← map_smul, smul_eq_mul, mul_one, φ.apply_symm_apply]
      have hcom : ∀ a : A, Coalgebra.comul (R := K) a = a ⊗ₜ[K] φ 1 := by
        intro a
        have := hc (φ.symm a)
        rwa [φ.apply_symm_apply] at this
      have swap : ∀ (X : Type) [AddCommGroup X] [Module K X] (a : A) (x : X),
          φ 1 ⊗ₜ[K] ((φ.symm a) • x) = a ⊗ₜ[K] x := by
        intro X _ _ a x
        rw [← TensorProduct.smul_tmul, ← hφ]
      have sw : ∀ n (a : A) (y : T n), s (n+1) ((f n).symm (a ⊗ₜ y))
          = (f (n+1)).symm (a ⊗ₜ s n y) := by
        intro n a y
        have : (f n).symm (a ⊗ₜ y) = (φ.symm a) • s n y := by
          simp only [s, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
          rw [← map_smul, TensorProduct.smul_tmul', ← hφ]
        rw [this]
        show (f (n+1)).symm (φ 1 ⊗ₜ ((φ.symm a) • s n y)) = _
        rw [swap]
      have hin : ∀ n (i : Fin (n+1)), innerD n i = s n := by
        intro n
        induction n with
        | zero =>
          intro i
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          rw [h00, hρN]
          apply LinearMap.ext; intro x
          simp [s]
        | succ k ih =>
          intro i
          apply LinearMap.ext; intro x
          obtain ⟨t, rfl⟩ := (f k).symm.surjective x
          cases i using Fin.cases with
          | zero =>
            rw [hk0]
            induction t with
            | zero => simp
            | tmul a y =>
              rw [sw]
              simp [hcom a, s]
            | add a b ha hb => simp only [map_add, ha, hb]
          | succ j =>
            rw [hks, ih j]
            induction t with
            | zero => simp
            | tmul a y =>
              rw [sw]
              simp
            | add a b ha hb => simp only [map_add, ha, hb]
      have hδ : ∀ n (i : Fin (n+2)), δ n i = (s n).lTensor M := by
        intro n i
        cases i using Fin.cases with
        | zero =>
          rw [d0, hρM]
          apply TensorProduct.ext'
          intro m y
          simp [s]
        | succ j => rw [ds, hin]
      have hd : ∀ n, d n = (if Even n then (0:K) else 1) • (s n).lTensor M := by
        intro n
        simp only [d, hδ]
        rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
        congr 1
        simp [Nat.even_add]
      refine ⟨?_, ?_⟩
      · rw [hd 0]; simp
      · intro n
        have inj : Function.Injective ((s (n+1)).lTensor M) := by
          let r : T (n+1+1) →ₗ[K] T (n+1) := (TensorProduct.lid K (T (n+1))).toLinearMap ∘ₗ
            (φ.symm.toLinearMap.rTensor (T (n+1))) ∘ₗ (f (n+1)).toLinearMap
          have : r ∘ₗ s (n+1) = LinearMap.id := by
            apply LinearMap.ext; intro y
            simp [r, s]
          apply Function.LeftInverse.injective (g := r.lTensor M)
          intro z
          rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this, LinearMap.lTensor_id,
            LinearMap.id_apply]
        have surj : Function.Surjective ((s n).lTensor M) := by
          apply LinearMap.lTensor_surjective
          intro z
          obtain ⟨t, rfl⟩ := (f n).symm.surjective z
          induction t with
          | zero => exact ⟨0, by simp⟩
          | tmul a y =>
            refine ⟨(φ.symm a) • y, ?_⟩
            show (f n).symm (φ 1 ⊗ₜ ((φ.symm a) • y)) = _
            rw [swap]
          | add a b ha hb =>
            obtain ⟨u, hu⟩ := ha
            obtain ⟨v, hv⟩ := hb
            exact ⟨u + v, by simp [hu, hv]⟩
        rw [hd n, hd (n+1)]
        by_cases he : Even n
        · have : ¬ Even (n+1) := by simp [Nat.even_add_one, he]
          rw [if_pos he, if_neg this, one_smul, zero_smul, LinearMap.range_zero,
            LinearMap.ker_eq_bot.mpr inj]
        · have : Even (n+1) := by simp [Nat.even_add_one, he]
          rw [if_neg he, if_pos this, one_smul, zero_smul, LinearMap.ker_zero,
            LinearMap.range_eq_top.mpr surj]
  · intro K G _ _ _ _ hKG
    have hcard : Fintype.card G ≠ 1 := by
      rcases hKG with ⟨_, hG⟩ | ⟨_, hG⟩
      · subst hG
        have e : Fintype.card (ZMod 2) ≠ 1 := by rw [ZMod.card]; omega
        convert e
      · subst hG
        have e : Fintype.card (ZMod 3) ≠ 1 := by rw [ZMod.card]; omega
        convert e
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · intro g
      simp
    · intro g
      simp
    intro ρM ρN T _ _ e0 f innerD δ hρM hρN h00 hk0 hks d0 ds d
    have hM : (TensorProduct.assoc K (G → K) (G → K) (G → K)).toLinearMap ∘ₗ ρM.rTensor (G → K) ∘ₗ ρM =
        (Coalgebra.comul (R := K)).lTensor (G → K) ∘ₗ ρM := by
      rw [hρM]
      exact Coalgebra.coassoc
    have hρN' : ρN = TensorProduct.mk K (G → K) K (Pi.single 0 1) := by
      apply LinearMap.ext_ring
      simpa using hρN
    have hN : (TensorProduct.assoc K (G → K) (G → K) K).symm.toLinearMap ∘ₗ ρN.lTensor (G → K) ∘ₗ ρN =
        (Coalgebra.comul (R := K)).rTensor K ∘ₗ ρN := by
      apply LinearMap.ext_ring
      simp [hρN']
    have cs := OMA_H_S.cosimp ρM ρN hM hN T e0 f innerD δ h00 hk0 hks d0 ds
    have dd : ∀ n, d (n + 1) ∘ₗ d n = 0 := fun n =>
      OMA_H_S.dd (fun n => (G → K) ⊗[K] T n) δ cs n
    let ε : (G → K) →ₗ[K] K := Coalgebra.counit
    let h : ∀ n, (G → K) ⊗[K] T (n+1) →ₗ[K] (G → K) ⊗[K] T n := fun n =>
      (TensorProduct.lid K ((G → K) ⊗[K] T n)).toLinearMap ∘ₗ TensorProduct.map ε (f n).toLinearMap
    have ht : ∀ n (m : G → K) (t : T (n+1)), h n (m ⊗ₜ t) = ε m • f n t := by
      intro n m t; simp [h]
    have h0 : ∀ n x, h n (δ n 0 x) = x := by
      intro n x
      have : h n ∘ₗ δ n 0 = LinearMap.id := by
        rw [d0, hρM]
        apply TensorProduct.ext'
        intro m y
        have key : ∀ u : (G → K) ⊗[K] (G → K),
            h n ((f n).symm.toLinearMap.lTensor (G → K) (TensorProduct.assoc K (G → K) (G → K) (T n) (u ⊗ₜ y)))
            = (TensorProduct.lid K (G → K) (ε.rTensor (G → K) u)) ⊗ₜ y := by
          intro u
          induction u with
          | zero => simp
          | tmul a b => simp [ht, TensorProduct.smul_tmul']
          | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearMap.id_apply]
        rw [key]
        simp [ε, Coalgebra.rTensor_counit_comul]
      exact LinearMap.congr_fun this x
    have hs : ∀ n (i : Fin (n+2)) x, h (n+1) (δ (n+1) i.succ x) = δ n i (h n x) := by
      intro n i x
      have : h (n+1) ∘ₗ δ (n+1) i.succ = δ n i ∘ₗ h n := by
        apply TensorProduct.ext'
        intro m t
        obtain ⟨u, rfl⟩ := (f n).symm.surjective t
        rw [ds]
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, ht, map_smul,
          LinearEquiv.apply_symm_apply]
        congr 1
        cases i using Fin.cases with
        | zero =>
          rw [hk0, d0, hρM]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        | succ j =>
          rw [hks, ds]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun this x
    have ex : ∀ n, LinearMap.ker (d (n + 1)) = LinearMap.range (d n) := by
      intro n
      apply le_antisymm
      · intro x hx
        have e1 : h (n+1) (d (n+1) x) = x - d n (h n x) := by
          have a : d (n+1) x = δ (n+1) 0 x - ∑ i : Fin (n+2), ((-1:K))^(i:ℕ) • δ (n+1) i.succ x := by
            simp only [d, LinearMap.sum_apply, LinearMap.smul_apply]
            rw [Fin.sum_univ_succ]
            simp [pow_succ, sub_eq_add_neg]
          rw [a, map_sub, h0, map_sum]
          simp only [map_smul, hs, d, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [LinearMap.mem_ker.mp hx, map_zero] at e1
        exact ⟨h n x, (sub_eq_zero.mp e1.symm).symm⟩
      · rintro x ⟨y, rfl⟩
        exact LinearMap.congr_fun (dd n) y
    let z : (G → K) ⊗[K] T 0 := (Pi.single 0 1) ⊗ₜ e0.symm 1
    have hin : ∀ t : T 0, innerD 0 0 t = (f 0).symm ((Pi.single 0 1) ⊗ₜ t) := by
      intro t
      have : t = e0 t • e0.symm 1 := by
        rw [← map_smul, smul_eq_mul, mul_one, e0.symm_apply_apply]
      rw [h00, hρN']
      simp
    have d0x : ∀ x, d 0 x = δ 0 0 x - δ 0 1 x := by
      intro x; simp [d, Fin.sum_univ_two, sub_eq_add_neg]
    have d1 : δ 0 1 = (innerD 0 0).lTensor (G → K) := ds 0 0
    have ker0 : LinearMap.ker (d 0) = Submodule.span K {z} := by
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker, d0x, sub_eq_zero] at hx
        have e1 := congrArg (h 0) hx
        rw [h0] at e1
        have : ∀ w, h 0 (δ 0 1 w) ∈ Submodule.span K {z} := by
          intro w
          induction w with
          | zero => simp
          | tmul m t =>
            rw [d1, LinearMap.lTensor_tmul, ht, hin, LinearEquiv.apply_symm_apply]
            apply Submodule.smul_mem
            have : t = e0 t • e0.symm 1 := by
              rw [← map_smul, smul_eq_mul, mul_one, e0.symm_apply_apply]
            rw [this, TensorProduct.tmul_smul]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          | add a b ha hb =>
            simp only [map_add]
            exact Submodule.add_mem _ ha hb
        rw [e1]
        exact this x
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, d0x, sub_eq_zero, d0, d1, hρM]
        simp [z, hin]
    have zne : z ≠ 0 := by
      intro hz
      have := congrArg (fun w => e0 (TensorProduct.lid K (T 0) (ε.rTensor (T 0) w))) hz
      simp [z, ε] at this
    have fr : Module.finrank K (LinearMap.ker (d 0)) = 1 := by
      rw [ker0, finrank_span_singleton zne]
    refine ⟨dd, fr, ex, ?_⟩
    rw [fr, Module.finrank_fintype_fun_eq_card]
    exact hcard
