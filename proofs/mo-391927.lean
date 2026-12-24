import OMAStatements.S_mo_391927
import Mathlib

/-!
# Proof of Exactness of the Amitsur Complex (`mo-391927`)

We establish the cosimplicial identities for `coface`, derive both the additive and
multiplicative (`G_m` Čech) cochain complex properties from a single alternating-product
lemma in any commutative group, build the explicit contracting homotopy `mulFirst` on
the base-changed complex `S ⊗[R] tensorPow R S •`, and reflect exactness back to `R`
via `Module.FaithfullyFlat.lTensor_exact_iff_exact` and
`Module.FaithfullyFlat.lTensor_injective_iff_injective`. The retraction case follows by
the analogous homotopy `s ⊗ₜ x ↦ ρ s • x`.
-/

namespace OMA_mo_391927_proof

universe u

open scoped TensorProduct BigOperators
open OMA.S_mo_391927

private lemma tensorPow_induction_on (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) {motive : tensorPow R S (n + 1) → Prop}
    (x : tensorPow R S (n + 1))
    (zero : motive 0)
    (tmul : ∀ (s : S) (t : tensorPow R S n), motive (s ⊗ₜ[R] t))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive x :=
  TensorProduct.induction_on x zero tmul add

private lemma coface_succ_apply (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (j : Fin (n + 1)) (s : S) (t : tensorPow R S n) :
    coface R S (n + 1) j.succ (s ⊗ₜ[R] t) = s ⊗ₜ[R] coface R S n j t := rfl

private lemma coface_zero_apply (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (x : tensorPow R S n) :
    coface R S n 0 x = (1 : S) ⊗ₜ[R] x := by
  cases n <;> rfl

/-- Cosimplicial coface identity: for `i ≤ j` in `Fin (n + 1)`,
`coface (n + 1) j.succ ∘ coface n i = coface (n + 1) i.castSucc ∘ coface n j`. -/
private lemma coface_comp (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
      (coface R S (n + 1) j.succ).comp (coface R S n i) =
        (coface R S (n + 1) i.castSucc).comp (coface R S n j)
  | 0, i, j, _ => by
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    apply AlgHom.ext; intro r; rfl
  | n + 1, i, j, hij => by
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      apply AlgHom.ext; intro x
      change coface R S (n + 2) j.succ (coface R S (n + 1) 0 x) =
        coface R S (n + 2) 0 (coface R S (n + 1) j x)
      rw [coface_zero_apply, coface_succ_apply, coface_zero_apply]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        exact absurd h (by simp)
      · intro h
        have hij' : i' ≤ j' := by simpa using h
        have ih := coface_comp R S n i' j' hij'
        apply AlgHom.ext; intro z
        refine tensorPow_induction_on R S n
          (motive := fun z =>
            coface R S (n + 2) j'.succ.succ (coface R S (n + 1) i'.succ z) =
              coface R S (n + 2) i'.succ.castSucc (coface R S (n + 1) j'.succ z))
          z ?_ ?_ ?_
        · rw [map_zero, map_zero, map_zero, map_zero]
        · intro s x
          have hx : coface R S (n + 1) j'.succ (coface R S n i' x) =
              coface R S (n + 1) i'.castSucc (coface R S n j' x) :=
            congrArg (fun f : tensorPow R S n →ₐ[R] tensorPow R S (n + 2) => f x) ih
          change coface R S (n + 2) j'.succ.succ (coface R S (n + 1) i'.succ (s ⊗ₜ[R] x)) =
            coface R S (n + 2) i'.castSucc.succ (coface R S (n + 1) j'.succ (s ⊗ₜ[R] x))
          rw [coface_succ_apply, coface_succ_apply, coface_succ_apply, coface_succ_apply, hx]
        · intro z₁ z₂ ih₁ ih₂
          rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

/-- In any commutative group, the alternating product of a cosimplicial double family
`f : Fin (n + 2) → Fin (n + 1) → G` equals `1`. -/
private lemma alternating_prod_eq_one {G : Type*} [CommGroup G]
    (n : ℕ) (f : Fin (n + 2) → Fin (n + 1) → G)
    (hf : ∀ (i j : Fin (n + 1)), i ≤ j → f j.succ i = f i.castSucc j) :
    (∏ j : Fin (n + 2), ∏ i : Fin (n + 1),
      (f j i) ^ ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ)))) = 1 := by
  rw [← Fintype.prod_prod_type']
  let p : Fin (n + 2) × Fin (n + 1) → Prop := fun x => (x.1 : ℕ) ≤ (x.2 : ℕ)
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have hbij :
      (∏ x ∈ Finset.univ.filter (fun x : Fin (n + 2) × Fin (n + 1) => ¬ p x),
        (f x.1 x.2) ^ ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)))) =
      (∏ x ∈ Finset.univ.filter p,
        (f x.1 x.2) ^ (-((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))))) := by
    symm
    refine Finset.prod_bij
      (fun x hx =>
        let h : (x.1 : ℕ) ≤ (x.2 : ℕ) := (Finset.mem_filter.mp hx).2
        (x.2.succ, ⟨x.1.val, Nat.lt_of_le_of_lt h x.2.isLt⟩))
      ?_ ?_ ?_ ?_
    · intro x hx
      have h : (x.1 : ℕ) ≤ (x.2 : ℕ) := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, Fin.val_succ, not_le]
      omega
    · intro x₁ _ x₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only at h1 h2
      have h2v : (x₁.1 : ℕ) = (x₂.1 : ℕ) := by simpa using congrArg Fin.val h2
      exact Prod.ext (Fin.ext h2v) (Fin.succ_injective _ h1)
    · intro y hy
      have hlt : (y.2 : ℕ) < (y.1 : ℕ) := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
      let x : Fin (n + 2) × Fin (n + 1) :=
        (⟨y.2.val, by omega⟩, ⟨y.1.val - 1, by omega⟩)
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, x]; omega
      · apply Prod.ext
        · apply Fin.ext; simp [x]; omega
        · apply Fin.ext; simp [x]
    · intro x hx
      have h : (x.1 : ℕ) ≤ (x.2 : ℕ) := (Finset.mem_filter.mp hx).2
      let i : Fin (n + 1) := ⟨x.1.val, Nat.lt_of_le_of_lt h x.2.isLt⟩
      have hci : i.castSucc = x.1 := Fin.ext rfl
      have hfeq : f x.2.succ i = f x.1 x.2 := by
        simpa [hci] using hf i x.2 h
      have hexp : -((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) =
          (-1 : ℤ) ^ ((x.2.succ : ℕ) + (i : ℕ)) := by
        simp only [Fin.val_succ, i]
        have : (x.2 : ℕ) + 1 + (x.1 : ℕ) = ((x.1 : ℕ) + (x.2 : ℕ)) + 1 := by omega
        rw [this, pow_succ]
        ring
      change (f x.1 x.2) ^ (-((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)))) =
        (f x.2.succ i) ^ ((-1 : ℤ) ^ ((x.2.succ : ℕ) + (i : ℕ)))
      rw [hfeq, hexp]
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ => ?_
  rw [← zpow_add, add_neg_cancel, zpow_zero]

private lemma toAdd_finset_prod {A : Type*} [AddCommGroup A] {m : ℕ}
    (s : Finset (Fin m)) (g : Fin m → Multiplicative A) :
    Multiplicative.toAdd (∏ i ∈ s, g i) = ∑ i ∈ s, Multiplicative.toAdd (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, toAdd_mul, ih]

private lemma finset_prod_zpow' {G : Type*} [CommGroup G] {m : ℕ}
    (s : Finset (Fin m)) (g : Fin m → G) (k : ℤ) :
    (∏ i ∈ s, g i) ^ k = ∏ i ∈ s, (g i) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

private lemma amitsurDiff_comp_eq_zero (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) : (amitsurDiff R S (n + 1)).comp (amitsurDiff R S n) = 0 := by
  ext x
  have h := alternating_prod_eq_one (G := Multiplicative (tensorPow R S (n + 2))) n
    (fun j i => Multiplicative.ofAdd (coface R S (n + 1) j (coface R S n i x)))
    (fun i j hij => by
      simp only [← AlgHom.comp_apply, coface_comp R S n i j hij])
  have hadd : (∑ j : Fin (n + 2), ∑ i : Fin (n + 1),
      ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) • coface R S (n + 1) j (coface R S n i x)) = 0 := by
    have hm := congrArg Multiplicative.toAdd h
    rw [toAdd_finset_prod] at hm
    have hm2 : (∑ j : Fin (n + 2), ∑ i : Fin (n + 1),
        ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) • coface R S (n + 1) j (coface R S n i x)) =
      (∑ j : Fin (n + 2), Multiplicative.toAdd (∏ i : Fin (n + 1),
        (Multiplicative.ofAdd (coface R S (n + 1) j (coface R S n i x))) ^
          ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toAdd_finset_prod]
      rfl
    exact hm2.trans hm
  calc (amitsurDiff R S (n + 1) (amitsurDiff R S n x))
      = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          coface R S (n + 1) j (∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • coface R S n i x) := by
        simp only [amitsurDiff, LinearMap.sum_apply, LinearMap.smul_apply,
          AlgHom.toLinearMap_apply]
    _ = ∑ j : Fin (n + 2), ∑ i : Fin (n + 1),
          ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) • coface R S (n + 1) j (coface R S n i x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, smul_smul, ← pow_add]
    _ = 0 := hadd

private lemma amitsurUnitsDiff_comp_eq_one (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (u : (tensorPow R S n)ˣ) :
    amitsurUnitsDiff R S (n + 1) (amitsurUnitsDiff R S n u) = 1 := by
  have h := alternating_prod_eq_one (G := (tensorPow R S (n + 2))ˣ) n
    (fun j i =>
      Units.map (coface R S (n + 1) j).toRingHom.toMonoidHom
        (Units.map (coface R S n i).toRingHom.toMonoidHom u))
    (fun i j hij => by
      apply Units.ext
      exact congrArg (fun f : tensorPow R S n →ₐ[R] tensorPow R S (n + 2) => f u.val)
        (coface_comp R S n i j hij))
  calc amitsurUnitsDiff R S (n + 1) (amitsurUnitsDiff R S n u)
      = ∏ j : Fin (n + 2),
          (Units.map (coface R S (n + 1) j).toRingHom.toMonoidHom
            (∏ i : Fin (n + 1),
              (Units.map (coface R S n i).toRingHom.toMonoidHom u) ^ ((-1 : ℤ) ^ (i : ℕ)))) ^
            ((-1 : ℤ) ^ (j : ℕ)) := rfl
    _ = ∏ j : Fin (n + 2), ∏ i : Fin (n + 1),
          (Units.map (coface R S (n + 1) j).toRingHom.toMonoidHom
            (Units.map (coface R S n i).toRingHom.toMonoidHom u)) ^
            ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_prod, finset_prod_zpow']
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow, ← zpow_mul, ← pow_add]; congr 2; exact Nat.add_comm _ _
    _ = 1 := h

/-- Multiplication of the first two tensor factors:
`S ⊗[R] (S ⊗[R] T) →ₗ[R] S ⊗[R] T`, `s₀ ⊗ₜ (s₁ ⊗ₜ t) ↦ (s₀ * s₁) ⊗ₜ t`. -/
private noncomputable def mulFirst (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) : tensorPow R S (n + 2) →ₗ[R] tensorPow R S (n + 1) :=
  TensorProduct.lift <|
    LinearMap.mk₂ R
      (fun (s₀ : S) (y : tensorPow R S (n + 1)) =>
        TensorProduct.lift
          (LinearMap.mk₂ R
            (fun (s₁ : S) (t : tensorPow R S n) => (s₀ * s₁) ⊗ₜ[R] t)
            (fun s₁ s₂ t => by rw [mul_add, TensorProduct.add_tmul])
            (fun r s₁ t => by
              rw [mul_smul_comm]
              exact TensorProduct.smul_tmul' r (s₀ * s₁) t)
            (fun s₁ t₁ t₂ => TensorProduct.tmul_add _ _ _)
            (fun r s₁ t => TensorProduct.tmul_smul r (s₀ * s₁) t))
          y)
      (fun s₀ s₀' y => by
        refine TensorProduct.induction_on y ?_ ?_ ?_
        · simp only [map_zero]; exact (add_zero _).symm
        · intro s₁ t
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_mul, TensorProduct.add_tmul]
          rfl
        · intro y₁ y₂ ih₁ ih₂
          simp only [map_add, ih₁, ih₂]; abel)
      (fun r s₀ y => by
        refine TensorProduct.induction_on y ?_ ?_ ?_
        · rw [map_zero, map_zero]; exact (smul_zero r : r • (0 : S ⊗[R] tensorPow R S n) = 0).symm
        · intro s₁ t
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, smul_mul_assoc]
          exact (TensorProduct.smul_tmul' r (s₀ * s₁) t).symm
        · intro y₁ y₂ ih₁ ih₂
          rw [map_add, map_add, ih₁, ih₂]
          exact (smul_add r _ _).symm)
      (fun s₀ y₁ y₂ => map_add _ y₁ y₂)
      (fun r s₀ y => map_smul _ r y)

private lemma mulFirst_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (s₀ s₁ : S) (t : tensorPow R S n) :
    mulFirst R S n (s₀ ⊗ₜ[R] (s₁ ⊗ₜ[R] t)) = (s₀ * s₁) ⊗ₜ[R] t := rfl

private lemma mulFirst_comp_lTensor_diff_zero (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (mulFirst R S 0).comp (LinearMap.lTensor S (amitsurDiff R S 0)) = LinearMap.id := by
  apply TensorProduct.ext'
  intro s r
  change mulFirst R S 0 (s ⊗ₜ[R] (amitsurDiff R S 0 r)) = s ⊗ₜ[R] r
  have h0 : amitsurDiff R S 0 r = (1 : S) ⊗ₜ[R] r := by
    change (∑ i : Fin 1, ((-1 : ℤ) ^ (i : ℕ)) • (coface R S 0 i).toLinearMap) r = (1 : S) ⊗ₜ[R] r
    rw [LinearMap.sum_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, AlgHom.toLinearMap_apply]
    exact coface_zero_apply R S 0 r
  rw [h0, mulFirst_tmul, mul_one]

/-- Left-tensored linear map viewed directly on `tensorPow R S (m + 1) →ₗ[R] tensorPow R S (k + 1)`. -/
private noncomputable def lTensorPow (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {m k : ℕ} (f : tensorPow R S m →ₗ[R] tensorPow R S k) :
    tensorPow R S (m + 1) →ₗ[R] tensorPow R S (k + 1) :=
  LinearMap.lTensor S f

private lemma lTensorPow_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {m k : ℕ} (f : tensorPow R S m →ₗ[R] tensorPow R S k) (s : S) (t : tensorPow R S m) :
    lTensorPow R S f (s ⊗ₜ[R] t) = s ⊗ₜ[R] f t := rfl

private lemma mulFirst_lTensor_coface_zero (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (x : tensorPow R S (n + 2)) :
    mulFirst R S (n + 1) (lTensorPow R S (coface R S (n + 1) 0).toLinearMap x) = x := by
  refine tensorPow_induction_on R S (n + 1)
    (motive := fun x =>
      mulFirst R S (n + 1) (lTensorPow R S (coface R S (n + 1) 0).toLinearMap x) = x)
    x ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro s₀ t
    rw [lTensorPow_tmul, AlgHom.toLinearMap_apply, coface_zero_apply,
      mulFirst_tmul, mul_one]
  · intro x₁ x₂ ih₁ ih₂
    rw [map_add, map_add, ih₁, ih₂]

private lemma mulFirst_lTensor_coface_succ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (j : Fin (n + 1)) (x : tensorPow R S (n + 2)) :
    mulFirst R S (n + 1) (lTensorPow R S (coface R S (n + 1) j.succ).toLinearMap x) =
      lTensorPow R S (coface R S n j).toLinearMap (mulFirst R S n x) := by
  have heq :
      (mulFirst R S (n + 1)).comp (lTensorPow R S (coface R S (n + 1) j.succ).toLinearMap) =
        (lTensorPow R S (coface R S n j).toLinearMap).comp (mulFirst R S n) := by
    apply TensorProduct.ext'
    intro s₀ y
    have hlin : ∀ (s : S) (z : tensorPow R S (n + 1)),
        ((mulFirst R S (n + 1)).comp (lTensorPow R S (coface R S (n + 1) j.succ).toLinearMap))
          (s ⊗ₜ[R] z) =
        ((lTensorPow R S (coface R S n j).toLinearMap).comp (mulFirst R S n)) (s ⊗ₜ[R] z) := by
      intro s
      have hg :
          (((mulFirst R S (n + 1)).comp
              (lTensorPow R S (coface R S (n + 1) j.succ).toLinearMap)).comp
            (TensorProduct.mk R S (tensorPow R S (n + 1)) s)) =
          (((lTensorPow R S (coface R S n j).toLinearMap).comp (mulFirst R S n)).comp
            (TensorProduct.mk R S (tensorPow R S (n + 1)) s)) := by
        apply TensorProduct.ext'
        intro s₁ t
        rfl
      intro z
      exact congrArg (fun φ : tensorPow R S (n + 1) →ₗ[R] tensorPow R S (n + 2) => φ z) hg
    exact hlin s₀ y
  exact congrArg (fun φ : tensorPow R S (n + 2) →ₗ[R] tensorPow R S (n + 2) => φ x) heq

private lemma lTensorPow_amitsurDiff_expand (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (m : ℕ) (z : tensorPow R S (m + 1)) :
    lTensorPow R S (amitsurDiff R S m) z =
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        lTensorPow R S (coface R S m i).toLinearMap z := by
  refine tensorPow_induction_on R S m
    (motive := fun z =>
      lTensorPow R S (amitsurDiff R S m) z =
        ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i : ℕ)) •
          lTensorPow R S (coface R S m i).toLinearMap z)
    z ?_ ?_ ?_
  · rw [map_zero]
    exact (Finset.sum_eq_zero fun i _ => by rw [map_zero, smul_zero]).symm
  · intro s t
    rw [lTensorPow_tmul]
    simp only [amitsurDiff, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lTensorPow_tmul, AlgHom.toLinearMap_apply]
    exact TensorProduct.tmul_smul ((-1 : ℤ) ^ (i : ℕ)) s (coface R S m i t)
  · intro z₁ z₂ ih₁ ih₂
    rw [map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, smul_add]

private lemma mulFirst_homotopy_apply (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (x : tensorPow R S (n + 2)) :
    mulFirst R S (n + 1) (lTensorPow R S (amitsurDiff R S (n + 1)) x) +
      lTensorPow R S (amitsurDiff R S n) (mulFirst R S n x) = x := by
  rw [lTensorPow_amitsurDiff_expand R S (n + 1) x,
      lTensorPow_amitsurDiff_expand R S n (mulFirst R S n x),
      map_sum, Fin.sum_univ_succ]
  have h0 :
      mulFirst R S (n + 1)
        (((-1 : ℤ) ^ ((0 : Fin (n + 2)) : ℕ)) •
          lTensorPow R S (coface R S (n + 1) 0).toLinearMap x) = x := by
    rw [Fin.val_zero, pow_zero, one_smul, mulFirst_lTensor_coface_zero]
  have htail :
      (∑ j : Fin (n + 1),
        mulFirst R S (n + 1)
          (((-1 : ℤ) ^ (j.succ : ℕ)) •
            lTensorPow R S (coface R S (n + 1) j.succ).toLinearMap x)) =
      -(∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j : ℕ)) •
          lTensorPow R S (coface R S n j).toLinearMap (mulFirst R S n x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, mulFirst_lTensor_coface_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [h0, htail]
  abel

private lemma lTensor_amitsurDiff_zero_injective (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    Function.Injective (LinearMap.lTensor S (amitsurDiff R S 0)) := by
  refine Function.LeftInverse.injective (g := mulFirst R S 0) ?_
  intro x
  exact congrArg (fun f : tensorPow R S 1 →ₗ[R] tensorPow R S 1 => f x)
    (mulFirst_comp_lTensor_diff_zero R S)

private lemma lTensor_amitsurDiff_exact (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) :
    Function.Exact (LinearMap.lTensor S (amitsurDiff R S n))
      (LinearMap.lTensor S (amitsurDiff R S (n + 1))) := by
  intro x
  constructor
  · intro hx
    have hh := mulFirst_homotopy_apply R S n x
    have hx' : lTensorPow R S (amitsurDiff R S (n + 1)) x = 0 := hx
    rw [hx', map_zero, zero_add] at hh
    exact ⟨mulFirst R S n x, hh⟩
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, amitsurDiff_comp_eq_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Tensor product of two faithfully flat `R`-modules is faithfully flat over `R`. -/
private lemma faithfullyFlat_tensorProduct (R : Type u) [CommRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.FaithfullyFlat R M] [Module.FaithfullyFlat R N] :
    Module.FaithfullyFlat R (M ⊗[R] N) := by
  rw [Module.FaithfullyFlat.iff_exact_iff_lTensor_exact]
  intro A _ _ B _ _ C _ _ f g
  let e : ∀ (P : Type u) [AddCommGroup P] [Module R P],
      (M ⊗[R] N) ⊗[R] P ≃ₗ[R] M ⊗[R] (N ⊗[R] P) :=
    fun P _ _ => TensorProduct.assoc R M N P
  have hcomp_f :
      (e B).toLinearMap.comp (LinearMap.lTensor (M ⊗[R] N) f) =
        (LinearMap.lTensor M (LinearMap.lTensor N f)).comp (e A).toLinearMap := by
    apply TensorProduct.ext'
    intro mn a
    induction mn using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [e]
    | add x y ihx ihy => simp only [TensorProduct.add_tmul, map_add, ihx, ihy]
  have hcomp_g :
      (e C).toLinearMap.comp (LinearMap.lTensor (M ⊗[R] N) g) =
        (LinearMap.lTensor M (LinearMap.lTensor N g)).comp (e B).toLinearMap := by
    apply TensorProduct.ext'
    intro mn b
    induction mn using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [e]
    | add x y ihx ihy => simp only [TensorProduct.add_tmul, map_add, ihx, ihy]
  have hequiv :
      Function.Exact (LinearMap.lTensor (M ⊗[R] N) f) (LinearMap.lTensor (M ⊗[R] N) g) ↔
        Function.Exact (LinearMap.lTensor M (LinearMap.lTensor N f))
          (LinearMap.lTensor M (LinearMap.lTensor N g)) := by
    constructor
    · intro h z
      have hz := h ((e B).symm z)
      have h1 : (LinearMap.lTensor M (LinearMap.lTensor N g)) z = 0 ↔
          (LinearMap.lTensor (M ⊗[R] N) g) ((e B).symm z) = 0 := by
        have := congrArg (fun φ : (M ⊗[R] N) ⊗[R] B →ₗ[R] M ⊗[R] (N ⊗[R] C) => φ ((e B).symm z))
          hcomp_g
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
        rw [← this]
        exact (e C).map_eq_zero_iff
      rw [h1, hz]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨e A a, ?_⟩
        have := congrArg (fun φ : (M ⊗[R] N) ⊗[R] A →ₗ[R] M ⊗[R] (N ⊗[R] B) => φ a) hcomp_f
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
        rw [← this, ha, LinearEquiv.apply_symm_apply]
      · rintro ⟨a, ha⟩
        refine ⟨(e A).symm a, ?_⟩
        apply (e B).injective
        have := congrArg (fun φ : (M ⊗[R] N) ⊗[R] A →ₗ[R] M ⊗[R] (N ⊗[R] B) => φ ((e A).symm a))
          hcomp_f
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
        rw [this, ha, LinearEquiv.apply_symm_apply]
    · intro h y
      have hy := h (e B y)
      have h1 : (LinearMap.lTensor (M ⊗[R] N) g) y = 0 ↔
          (LinearMap.lTensor M (LinearMap.lTensor N g)) (e B y) = 0 := by
        have := congrArg (fun φ : (M ⊗[R] N) ⊗[R] B →ₗ[R] M ⊗[R] (N ⊗[R] C) => φ y) hcomp_g
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
        rw [← this]
        exact (e C).map_eq_zero_iff.symm
      rw [h1, hy]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨(e A).symm a, ?_⟩
        apply (e B).injective
        have := congrArg (fun φ : (M ⊗[R] N) ⊗[R] A →ₗ[R] M ⊗[R] (N ⊗[R] B) => φ ((e A).symm a))
          hcomp_f
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
        rw [this, ha]
      · rintro ⟨a, ha⟩
        refine ⟨e A a, ?_⟩
        have := congrArg (fun φ : (M ⊗[R] N) ⊗[R] A →ₗ[R] M ⊗[R] (N ⊗[R] B) => φ a) hcomp_f
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
        rw [← this, ha]
  rw [hequiv, Module.FaithfullyFlat.lTensor_exact_iff_exact R M,
    Module.FaithfullyFlat.lTensor_exact_iff_exact R N]

private lemma faithfullyFlat_tensorPow (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] : ∀ n : ℕ, Module.FaithfullyFlat R (tensorPow R S n)
  | 0 => Module.FaithfullyFlat.self R
  | n + 1 =>
    letI : Module.FaithfullyFlat R (tensorPow R S n) := faithfullyFlat_tensorPow R S n
    faithfullyFlat_tensorProduct R S (tensorPow R S n)

/-- Retraction homotopy `s ⊗ₜ x ↦ ρ s • x` when `ρ : S →ₐ[R] R`. -/
private noncomputable def retractPow (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →ₐ[R] R) (n : ℕ) : tensorPow R S (n + 1) →ₗ[R] tensorPow R S n :=
  TensorProduct.lift <|
    LinearMap.mk₂ R
      (fun (s : S) (x : tensorPow R S n) => ρ s • x)
      (fun s₁ s₂ x => by rw [map_add, add_smul])
      (fun r s x => by rw [map_smul, smul_eq_mul, mul_smul])
      (fun s x₁ x₂ => smul_add _ _ _)
      (fun r s x => smul_comm (ρ s) r x)

private lemma retractPow_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →ₐ[R] R) (n : ℕ) (s : S) (x : tensorPow R S n) :
    retractPow R S ρ n (s ⊗ₜ[R] x) = ρ s • x := rfl

private lemma retractPow_coface_zero (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →ₐ[R] R) (n : ℕ) (x : tensorPow R S n) :
    retractPow R S ρ n (coface R S n 0 x) = x := by
  rw [coface_zero_apply, retractPow_tmul, map_one, one_smul]

private lemma retractPow_coface_succ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →ₐ[R] R) (n : ℕ) (j : Fin (n + 1)) (x : tensorPow R S (n + 1)) :
    retractPow R S ρ (n + 1) (coface R S (n + 1) j.succ x) =
      coface R S n j (retractPow R S ρ n x) := by
  refine tensorPow_induction_on R S n
    (motive := fun x =>
      retractPow R S ρ (n + 1) (coface R S (n + 1) j.succ x) =
        coface R S n j (retractPow R S ρ n x))
    x ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero, map_zero]
  · intro s y
    rw [coface_succ_apply, retractPow_tmul, retractPow_tmul, map_smul]
  · intro x₁ x₂ ih₁ ih₂
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

private lemma retractPow_homotopy_apply (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →ₐ[R] R) (n : ℕ) (x : tensorPow R S (n + 1)) :
    retractPow R S ρ (n + 1) (amitsurDiff R S (n + 1) x) +
      amitsurDiff R S n (retractPow R S ρ n x) = x := by
  have happ : ∀ (m : ℕ) (z : tensorPow R S m),
      amitsurDiff R S m z = ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i : ℕ)) • coface R S m i z := by
    intro m z
    simp only [amitsurDiff, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  rw [happ (n + 1) x, happ n (retractPow R S ρ n x), map_sum, Fin.sum_univ_succ]
  have h0 :
      retractPow R S ρ (n + 1)
        (((-1 : ℤ) ^ ((0 : Fin (n + 2)) : ℕ)) • coface R S (n + 1) 0 x) = x := by
    rw [Fin.val_zero, pow_zero, one_smul, retractPow_coface_zero]
  have htail :
      (∑ j : Fin (n + 1),
        retractPow R S ρ (n + 1)
          (((-1 : ℤ) ^ (j.succ : ℕ)) • coface R S (n + 1) j.succ x)) =
      -(∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j : ℕ)) • coface R S n j (retractPow R S ρ n x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, retractPow_coface_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [h0, htail]
  abel

end OMA_mo_391927_proof

theorem OMA.solution : type_of% @OMA.S_mo_391927.main := by
  intro R S _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA_mo_391927_proof.amitsurDiff_comp_eq_zero R S
  · exact OMA_mo_391927_proof.amitsurUnitsDiff_comp_eq_one R S
  · intro hff
    let _ : Module.FaithfullyFlat R S := hff
    have hpow := OMA_mo_391927_proof.faithfullyFlat_tensorPow R S
    have hinj0 : Function.Injective (OMA.S_mo_391927.amitsurDiff R S 0) :=
      (Module.FaithfullyFlat.lTensor_injective_iff_injective R S
        (OMA.S_mo_391927.amitsurDiff R S 0)).mp
        (OMA_mo_391927_proof.lTensor_amitsurDiff_zero_injective R S)
    have hexact : ∀ n : ℕ, Function.Exact (OMA.S_mo_391927.amitsurDiff R S n)
        (OMA.S_mo_391927.amitsurDiff R S (n + 1)) := fun n =>
      (Module.FaithfullyFlat.lTensor_exact_iff_exact R S
        (OMA.S_mo_391927.amitsurDiff R S n)
        (OMA.S_mo_391927.amitsurDiff R S (n + 1))).mp
        (OMA_mo_391927_proof.lTensor_amitsurDiff_exact R S n)
    have hdiff0 : ∀ r : OMA.S_mo_391927.tensorPow R S 0,
        OMA.S_mo_391927.amitsurDiff R S 0 r = OMA.S_mo_391927.coface R S 0 0 r := by
      intro r
      simp [OMA.S_mo_391927.amitsurDiff]
    have hdiff1 : ∀ x : OMA.S_mo_391927.tensorPow R S 1,
        OMA.S_mo_391927.amitsurDiff R S 1 x =
          OMA.S_mo_391927.coface R S 1 0 x - OMA.S_mo_391927.coface R S 1 1 x := by
      intro x
      simp [OMA.S_mo_391927.amitsurDiff, Fin.sum_univ_two, sub_eq_add_neg]
    have hu_inj :
        Function.Injective (Units.map (OMA.S_mo_391927.coface R S 0 0).toRingHom.toMonoidHom) := by
      intro u v huv
      apply Units.ext
      apply hinj0
      rw [hdiff0, hdiff0]
      exact congrArg Units.val huv
    have hu_exact :
        (Units.map (OMA.S_mo_391927.coface R S 0 0).toRingHom.toMonoidHom).range =
          (OMA.S_mo_391927.amitsurUnitsDiff R S 1).ker := by
      ext u
      simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
      constructor
      · rintro ⟨r, rfl⟩
        have h0 : OMA.S_mo_391927.amitsurUnitsDiff R S 0 r =
            Units.map (OMA.S_mo_391927.coface R S 0 0).toRingHom.toMonoidHom r := by
          simp [OMA.S_mo_391927.amitsurUnitsDiff]
        rw [← h0]
        exact OMA_mo_391927_proof.amitsurUnitsDiff_comp_eq_one R S 0 r
      · intro hu
        have hprod :
            Units.map (OMA.S_mo_391927.coface R S 1 0).toRingHom.toMonoidHom u *
              (Units.map (OMA.S_mo_391927.coface R S 1 1).toRingHom.toMonoidHom u)⁻¹ = 1 := by
          simpa [OMA.S_mo_391927.amitsurUnitsDiff, Fin.prod_univ_two] using hu
        have heq_u :
            Units.map (OMA.S_mo_391927.coface R S 1 0).toRingHom.toMonoidHom u =
              Units.map (OMA.S_mo_391927.coface R S 1 1).toRingHom.toMonoidHom u :=
          mul_inv_eq_one.mp hprod
        have hd1 : OMA.S_mo_391927.amitsurDiff R S 1 u.val = 0 := by
          rw [hdiff1, sub_eq_zero]
          exact congrArg Units.val heq_u
        have hd1_inv : OMA.S_mo_391927.amitsurDiff R S 1 (u⁻¹).val = 0 := by
          rw [hdiff1, sub_eq_zero]
          exact congrArg (fun z => (z⁻¹).val) heq_u
        obtain ⟨r, hr⟩ := (hexact 0 u.val).mp hd1
        obtain ⟨s, hs⟩ := (hexact 0 (u⁻¹).val).mp hd1_inv
        rw [hdiff0] at hr hs
        have hrs : r * s = 1 := by
          apply hinj0
          rw [hdiff0, hdiff0, map_mul, hr, hs, map_one]
          exact u.mul_inv
        have hsr : s * r = 1 := by rw [mul_comm, hrs]
        refine ⟨⟨r, s, hrs, hsr⟩, ?_⟩
        apply Units.ext
        exact hr
    exact ⟨hpow, hinj0, hexact, hu_inj, hu_exact⟩
  · rintro ⟨ρ⟩
    refine ⟨?_, ?_⟩
    · refine Function.LeftInverse.injective (g := OMA_mo_391927_proof.retractPow R S ρ 0) ?_
      intro r
      have h0 : OMA.S_mo_391927.amitsurDiff R S 0 r = OMA.S_mo_391927.coface R S 0 0 r := by
        simp [OMA.S_mo_391927.amitsurDiff]
      rw [h0]
      exact OMA_mo_391927_proof.retractPow_coface_zero R S ρ 0 r
    · intro n x
      constructor
      · intro hx
        have hh := OMA_mo_391927_proof.retractPow_homotopy_apply R S ρ n x
        rw [hx, map_zero, zero_add] at hh
        exact ⟨OMA_mo_391927_proof.retractPow R S ρ n x, hh⟩
      · rintro ⟨y, rfl⟩
        exact congrArg (fun f : OMA.S_mo_391927.tensorPow R S n →ₗ[R]
            OMA.S_mo_391927.tensorPow R S (n + 2) => f y)
          (OMA_mo_391927_proof.amitsurDiff_comp_eq_zero R S n)
