import Mathlib

/-!
Source: https://mathoverflow.net/questions/311436
Credit: @kent234535
-/

namespace OMA.S_mo_311436

structure DGA (k : Type) [CommRing k] where
  R : Type
  instRing : Ring R
  instAlg : Algebra k R
  proj : ℕ → R →ₗ[k] R
  proj_idem : ∀ (m n : ℕ) (x : R), proj m (proj n x) = if m = n then proj n x else 0
  degBound : R → ℕ
  proj_eq_zero_of_le : ∀ (x : R) (n : ℕ), degBound x ≤ n → proj n x = 0
  sum_proj : ∀ x : R, ∑ n ∈ Finset.range (degBound x), proj n x = x
  proj_one : ∀ n : ℕ, proj n (1 : R) = if n = 0 then 1 else 0
  proj_mul : ∀ (m n r : ℕ) (a b : R),
    proj r (proj m a * proj n b) = if r = m + n then proj m a * proj n b else 0
  d : R →ₗ[k] R
  d_proj_zero : ∀ a : R, d (proj 0 a) = 0
  d_proj_succ : ∀ (n r : ℕ) (a : R),
    proj r (d (proj (n + 1) a)) = if r = n then d (proj (n + 1) a) else 0
  d_d : ∀ x : R, d (d x) = 0
  d_mul : ∀ (m n : ℕ) (a b : R),
    d (proj m a * proj n b) =
      d (proj m a) * proj n b + ((-1 : k) ^ m) • (proj m a * d (proj n b))

instance instDGARing (k : Type) [CommRing k] (A : DGA k) : Ring A.R := A.instRing
instance instDGAAlg (k : Type) [CommRing k] (A : DGA k) : Algebra k A.R := A.instAlg

private def sum_proj_ge {k : Type} [CommRing k] (A : DGA k) (x : A.R) (N : ℕ)
    (hN : A.degBound x ≤ N) :
    ∑ n ∈ Finset.range N, A.proj n x = x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN
  rw [hd, Finset.sum_range_add, A.sum_proj x]
  have hzero : ∑ i ∈ Finset.range d, A.proj (A.degBound x + i) x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact A.proj_eq_zero_of_le x (A.degBound x + i) (Nat.le_add_right _ _)
  rw [hzero, add_zero]

private def sum_proj_func_eq {k : Type} [CommRing k] {M : Type} [AddCommMonoid M]
    (A : DGA k) (x : A.R) (f : ℕ → A.R → M) (hf0 : ∀ n, f n 0 = 0)
    (N₁ N₂ : ℕ) (h₁ : A.degBound x ≤ N₁) (h₂ : A.degBound x ≤ N₂) :
    ∑ n ∈ Finset.range N₁, f n (A.proj n x) = ∑ n ∈ Finset.range N₂, f n (A.proj n x) := by
  have hgen : ∀ N, A.degBound x ≤ N →
      ∑ n ∈ Finset.range N, f n (A.proj n x) =
        ∑ n ∈ Finset.range (A.degBound x), f n (A.proj n x) := by
    intro N hN
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN
    rw [hd, Finset.sum_range_add]
    have hz : ∑ i ∈ Finset.range d, f (A.degBound x + i) (A.proj (A.degBound x + i) x) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [A.proj_eq_zero_of_le x _ (Nat.le_add_right _ _), hf0]
    rw [hz, add_zero]
  rw [hgen N₁ h₁, hgen N₂ h₂]

private def mulElem {k : Type} [CommRing k] (A B : DGA k)
    (a₁ : A.R) (b₁ : B.R) (a₂ : A.R) (b₂ : B.R) : TensorProduct k A.R B.R :=
  ∑ i ∈ Finset.range (B.degBound b₁), ∑ j ∈ Finset.range (A.degBound a₂),
    ((-1 : k) ^ (i * j)) • ((a₁ * A.proj j a₂) ⊗ₜ[k] (B.proj i b₁ * b₂))

private def mulElem_range_eq {k : Type} [CommRing k] (A B : DGA k)
    (a₁ : A.R) (b₁ : B.R) (a₂ : A.R) (b₂ : B.R)
    (N₁ N₂ : ℕ) (h₁ : B.degBound b₁ ≤ N₁) (h₂ : A.degBound a₂ ≤ N₂) :
    mulElem A B a₁ b₁ a₂ b₂ =
      ∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂,
        ((-1 : k) ^ (i * j)) • ((a₁ * A.proj j a₂) ⊗ₜ[k] (B.proj i b₁ * b₂)) := by
  have step1 : mulElem A B a₁ b₁ a₂ b₂ =
      ∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range (A.degBound a₂),
        ((-1 : k) ^ (i * j)) • ((a₁ * A.proj j a₂) ⊗ₜ[k] (B.proj i b₁ * b₂)) :=
    sum_proj_func_eq B b₁
      (fun i bi => ∑ j ∈ Finset.range (A.degBound a₂),
        ((-1 : k) ^ (i * j)) • ((a₁ * A.proj j a₂) ⊗ₜ[k] (bi * b₂)))
      (fun i => by simp) (B.degBound b₁) N₁ le_rfl h₁
  rw [step1]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_proj_func_eq A a₂
    (fun j aj => ((-1 : k) ^ (i * j)) • ((a₁ * aj) ⊗ₜ[k] (B.proj i b₁ * b₂)))
    (fun j => by simp) (A.degBound a₂) N₂ le_rfl h₂

private def mulBilinL {k : Type} [CommRing k] (A B : DGA k) (a₁ : A.R) (b₁ : B.R) :
    TensorProduct k A.R B.R →ₗ[k] TensorProduct k A.R B.R :=
  TensorProduct.lift
    { toFun := fun a₂ =>
        { toFun := fun b₂ => mulElem A B a₁ b₁ a₂ b₂
          map_add' := fun b₂ b₂' => by
            simp only [mulElem, mul_add, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib]
          map_smul' := fun c b₂ => by
            simp only [mulElem, RingHom.id_apply, Algebra.mul_smul_comm, TensorProduct.tmul_smul,
              smul_comm c, Finset.smul_sum] }
      map_add' := fun a₂ a₂' => by
        ext b₂
        change mulElem A B a₁ b₁ (a₂ + a₂') b₂ = mulElem A B a₁ b₁ a₂ b₂ + mulElem A B a₁ b₁ a₂' b₂
        let N := max (A.degBound a₂) (max (A.degBound a₂') (A.degBound (a₂ + a₂')))
        rw [mulElem_range_eq A B a₁ b₁ (a₂ + a₂') b₂ (B.degBound b₁) N le_rfl (le_trans (le_max_right _ _) (le_max_right _ _)),
          mulElem_range_eq A B a₁ b₁ a₂ b₂ (B.degBound b₁) N le_rfl (le_max_left _ _),
          mulElem_range_eq A B a₁ b₁ a₂' b₂ (B.degBound b₁) N le_rfl (le_trans (le_max_left _ _) (le_max_right _ _)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, mul_add, TensorProduct.add_tmul, smul_add]
      map_smul' := fun c a₂ => by
        ext b₂
        change mulElem A B a₁ b₁ (c • a₂) b₂ = c • mulElem A B a₁ b₁ a₂ b₂
        let N := max (A.degBound a₂) (A.degBound (c • a₂))
        rw [mulElem_range_eq A B a₁ b₁ (c • a₂) b₂ (B.degBound b₁) N le_rfl (le_max_right _ _),
          mulElem_range_eq A B a₁ b₁ a₂ b₂ (B.degBound b₁) N le_rfl (le_max_left _ _),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Algebra.mul_smul_comm]
        simp only [TensorProduct.smul_tmul', smul_comm c] }

noncomputable def mulMap {k : Type} [CommRing k] (A B : DGA k) :
    TensorProduct k A.R B.R →ₗ[k] TensorProduct k A.R B.R →ₗ[k] TensorProduct k A.R B.R :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun b₁ => mulBilinL A B a₁ b₁
          map_add' := fun b₁ b₁' => by
            ext a₂ b₂
            change mulElem A B a₁ (b₁ + b₁') a₂ b₂ = mulElem A B a₁ b₁ a₂ b₂ + mulElem A B a₁ b₁' a₂ b₂
            let N := max (B.degBound b₁) (max (B.degBound b₁') (B.degBound (b₁ + b₁')))
            rw [mulElem_range_eq A B a₁ (b₁ + b₁') a₂ b₂ N (A.degBound a₂) (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl,
              mulElem_range_eq A B a₁ b₁ a₂ b₂ N (A.degBound a₂) (le_max_left _ _) le_rfl,
              mulElem_range_eq A B a₁ b₁' a₂ b₂ N (A.degBound a₂) (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_add, add_mul, TensorProduct.tmul_add, smul_add]
          map_smul' := fun c b₁ => by
            ext a₂ b₂
            change mulElem A B a₁ (c • b₁) a₂ b₂ = c • mulElem A B a₁ b₁ a₂ b₂
            let N := max (B.degBound b₁) (B.degBound (c • b₁))
            rw [mulElem_range_eq A B a₁ (c • b₁) a₂ b₂ N (A.degBound a₂) (le_max_right _ _) le_rfl,
              mulElem_range_eq A B a₁ b₁ a₂ b₂ N (A.degBound a₂) (le_max_left _ _) le_rfl,
              Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, Algebra.smul_mul_assoc]
            simp only [TensorProduct.tmul_smul, smul_comm c] }
      map_add' := fun a₁ a₁' => by
        ext b₁ a₂ b₂
        change mulElem A B (a₁ + a₁') b₁ a₂ b₂ = mulElem A B a₁ b₁ a₂ b₂ + mulElem A B a₁' b₁ a₂ b₂
        simp only [mulElem, add_mul, TensorProduct.add_tmul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a₁ => by
        ext b₁ a₂ b₂
        change mulElem A B (c • a₁) b₁ a₂ b₂ = c • mulElem A B a₁ b₁ a₂ b₂
        simp only [mulElem, Algebra.smul_mul_assoc, TensorProduct.smul_tmul', smul_comm c,
          Finset.smul_sum] }

def mulMap_homog {k : Type} [CommRing k] (A B : DGA k) (m₁ n₁ m₂ n₂ : ℕ)
    (a₁ : A.R) (b₁ : B.R) (a₂ : A.R) (b₂ : B.R) :
    mulMap A B (A.proj m₁ a₁ ⊗ₜ[k] B.proj n₁ b₁) (A.proj m₂ a₂ ⊗ₜ[k] B.proj n₂ b₂) =
      ((-1 : k) ^ (n₁ * m₂)) • ((A.proj m₁ a₁ * A.proj m₂ a₂) ⊗ₜ[k] (B.proj n₁ b₁ * B.proj n₂ b₂)) := by
  change mulElem A B (A.proj m₁ a₁) (B.proj n₁ b₁) (A.proj m₂ a₂) (B.proj n₂ b₂) = _
  let N₁ := max (B.degBound (B.proj n₁ b₁)) (n₁ + 1)
  let N₂ := max (A.degBound (A.proj m₂ a₂)) (m₂ + 1)
  rw [mulElem_range_eq A B _ _ _ _ N₁ N₂ (le_max_left _ _) (le_max_left _ _)]
  rw [Finset.sum_eq_single n₁]
  · rw [Finset.sum_eq_single m₂]
    · simp [A.proj_idem, B.proj_idem]
    · intro j _ hj; simp [A.proj_idem, hj]
    · intro hm; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m₂) (le_max_right _ _))) hm
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [B.proj_idem, hi]
  · intro hn; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n₁) (le_max_right _ _))) hn

private def tMul_assoc {k : Type} [CommRing k] (A B : DGA k)
    (x y z : TensorProduct k A.R B.R) :
    mulMap A B (mulMap A B x y) z = mulMap A B x (mulMap A B y z) := by
  refine TensorProduct.induction_on x (by simp) (fun a₁ b₁ => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂])
  refine TensorProduct.induction_on y (by simp) (fun a₂ b₂ => ?_) (fun y₁ y₂ h₁ h₂ => by
    simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂])
  refine TensorProduct.induction_on z (by simp) (fun a₃ b₃ => ?_) (fun z₁ z₂ h₁ h₂ => by
    simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂])
  conv_lhs =>
    rw [← A.sum_proj a₁, ← B.sum_proj b₁, ← A.sum_proj a₂, ← B.sum_proj b₂,
      ← A.sum_proj a₃, ← B.sum_proj b₃]
  conv_rhs =>
    rw [← A.sum_proj a₁, ← B.sum_proj b₁, ← A.sum_proj a₂, ← B.sum_proj b₂,
      ← A.sum_proj a₃, ← B.sum_proj b₃]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, LinearMap.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun m₃ _ =>
    Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun m₂ _ =>
    Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
  rw [mulMap_homog, map_smul, LinearMap.smul_apply]
  have h12 : A.proj m₁ a₁ * A.proj m₂ a₂ = A.proj (m₁ + m₂) (A.proj m₁ a₁ * A.proj m₂ a₂) :=
    by simpa using (A.proj_mul m₁ m₂ (m₁ + m₂) a₁ a₂).symm
  have hb12 : B.proj n₁ b₁ * B.proj n₂ b₂ = B.proj (n₁ + n₂) (B.proj n₁ b₁ * B.proj n₂ b₂) :=
    by simpa using (B.proj_mul n₁ n₂ (n₁ + n₂) b₁ b₂).symm
  conv_lhs => rw [h12, hb12, mulMap_homog]
  rw [mulMap_homog (A := A) (B := B) m₂ n₂ m₃ n₃, map_smul]
  have h23 : A.proj m₂ a₂ * A.proj m₃ a₃ = A.proj (m₂ + m₃) (A.proj m₂ a₂ * A.proj m₃ a₃) :=
    by simpa using (A.proj_mul m₂ m₃ (m₂ + m₃) a₂ a₃).symm
  have hb23 : B.proj n₂ b₂ * B.proj n₃ b₃ = B.proj (n₂ + n₃) (B.proj n₂ b₂ * B.proj n₃ b₃) :=
    by simpa using (B.proj_mul n₂ n₃ (n₂ + n₃) b₂ b₃).symm
  conv_rhs => rw [h23, hb23, mulMap_homog]
  rw [← h12, ← hb12, ← h23, ← hb23, mul_assoc, mul_assoc]
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  ring

private def tOne_mul {k : Type} [CommRing k] (A B : DGA k) (x : TensorProduct k A.R B.R) :
    mulMap A B ((1 : A.R) ⊗ₜ[k] (1 : B.R)) x = x := by
  refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
    rw [map_add, hx, hy])
  have ha1 : (1 : A.R) = A.proj 0 1 := by simpa using (A.proj_one 0).symm
  have hb1 : (1 : B.R) = B.proj 0 1 := by simpa using (B.proj_one 0).symm
  conv_lhs => rw [← A.sum_proj a, ← B.sum_proj b]
  simp only [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum]
  conv_rhs => rw [← A.sum_proj a, ← B.sum_proj b, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  conv_lhs => rw [ha1, hb1, mulMap_homog]
  rw [← ha1, ← hb1, one_mul, one_mul, zero_mul, pow_zero, one_smul]

private def tMul_one {k : Type} [CommRing k] (A B : DGA k) (x : TensorProduct k A.R B.R) :
    mulMap A B x ((1 : A.R) ⊗ₜ[k] (1 : B.R)) = x := by
  refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
    rw [map_add, LinearMap.add_apply, hx, hy])
  have ha1 : (1 : A.R) = A.proj 0 1 := by simpa using (A.proj_one 0).symm
  have hb1 : (1 : B.R) = B.proj 0 1 := by simpa using (B.proj_one 0).symm
  conv_lhs => rw [← A.sum_proj a, ← B.sum_proj b]
  simp only [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  conv_rhs => rw [← A.sum_proj a, ← B.sum_proj b, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  conv_lhs => rw [ha1, hb1, mulMap_homog]
  rw [← ha1, ← hb1, mul_one, mul_one, mul_zero, pow_zero, one_smul]

structure GradedTensor (k : Type) [CommRing k] (A B : DGA k) where
  val : TensorProduct k A.R B.R

private def gtExt {k : Type} [CommRing k] {A B : DGA k} {x y : GradedTensor k A B}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance tRing {k : Type} [CommRing k] (A B : DGA k) : Ring (GradedTensor k A B) :=
  let g : AddCommGroup (TensorProduct k A.R B.R) := inferInstance
  { add := fun x y => ⟨x.val + y.val⟩
    add_assoc := fun x y z => gtExt (add_assoc x.val y.val z.val)
    zero := ⟨0⟩
    zero_add := fun x => gtExt (zero_add x.val)
    add_zero := fun x => gtExt (add_zero x.val)
    nsmul := fun n x => ⟨g.nsmul n x.val⟩
    nsmul_zero := fun x => gtExt (g.nsmul_zero x.val)
    nsmul_succ := fun n x => gtExt (g.nsmul_succ n x.val)
    neg := fun x => ⟨-x.val⟩
    sub := fun x y => ⟨x.val - y.val⟩
    sub_eq_add_neg := fun x y => gtExt (sub_eq_add_neg x.val y.val)
    zsmul := fun z x => ⟨g.zsmul z x.val⟩
    zsmul_zero' := fun x => gtExt (g.zsmul_zero' x.val)
    zsmul_succ' := fun n x => gtExt (g.zsmul_succ' n x.val)
    zsmul_neg' := fun n x => gtExt (g.zsmul_neg' n x.val)
    neg_add_cancel := fun x => gtExt (neg_add_cancel x.val)
    add_comm := fun x y => gtExt (add_comm x.val y.val)
    mul := fun x y => ⟨mulMap A B x.val y.val⟩
    one := ⟨(1 : A.R) ⊗ₜ[k] (1 : B.R)⟩
    mul_assoc := fun x y z => gtExt (tMul_assoc A B x.val y.val z.val)
    one_mul := fun x => gtExt (tOne_mul A B x.val)
    mul_one := fun x => gtExt (tMul_one A B x.val)
    left_distrib := fun x y z => gtExt (by change mulMap A B x.val (y.val + z.val) = _; rw [map_add]; rfl)
    right_distrib := fun x y z => gtExt (by change mulMap A B (x.val + y.val) z.val = _; rw [map_add, LinearMap.add_apply]; rfl)
    zero_mul := fun x => gtExt (by change mulMap A B 0 x.val = 0; rw [map_zero, LinearMap.zero_apply])
    mul_zero := fun x => gtExt (by change mulMap A B x.val 0 = 0; rw [map_zero])
    npow := @npowRec _ ⟨⟨(1 : A.R) ⊗ₜ[k] (1 : B.R)⟩⟩ ⟨fun x y => ⟨mulMap A B x.val y.val⟩⟩
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    natCast := fun n => ⟨(n : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R))⟩
    natCast_zero := gtExt (by simp; rfl)
    natCast_succ := fun n => gtExt (by
      show ((n + 1 : ℕ) : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R)) =
        (n : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R)) + ((1 : A.R) ⊗ₜ[k] (1 : B.R))
      push_cast; rw [add_smul, one_smul])
    intCast := fun z => ⟨(z : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R))⟩
    intCast_ofNat := fun n => gtExt (by
      change ((n : ℤ) : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R)) = (n : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R))
      simp)
    intCast_negSucc := fun n => gtExt (by
      show (Int.cast (Int.negSucc n) : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R)) =
        -(((n + 1 : ℕ) : k) • ((1 : A.R) ⊗ₜ[k] (1 : B.R)))
      rw [Int.cast_negSucc, neg_smul]) }

private noncomputable instance tAlg {k : Type} [CommRing k] (A B : DGA k) : Algebra k (GradedTensor k A B) :=
  letI : Module k (GradedTensor k A B) :=
    { smul := fun c x => ⟨c • x.val⟩
      one_smul := fun x => gtExt (one_smul k x.val)
      mul_smul := fun c₁ c₂ x => gtExt (mul_smul c₁ c₂ x.val)
      smul_zero := fun c => gtExt (smul_zero c)
      smul_add := fun c x y => gtExt (smul_add c x.val y.val)
      add_smul := fun c₁ c₂ x => gtExt (add_smul c₁ c₂ x.val)
      zero_smul := fun x => gtExt (zero_smul k x.val) }
  { algebraMap :=
      { toFun := fun c => ⟨c • ((1 : A.R) ⊗ₜ[k] (1 : B.R))⟩
        map_one' := gtExt (one_smul k _)
        map_mul' := fun c₁ c₂ => gtExt (by
          change (c₁ * c₂) • ((1 : A.R) ⊗ₜ[k] (1 : B.R)) =
            mulMap A B (c₁ • ((1 : A.R) ⊗ₜ[k] (1 : B.R))) (c₂ • ((1 : A.R) ⊗ₜ[k] (1 : B.R)))
          simp only [map_smul, LinearMap.smul_apply, tOne_mul, smul_smul, mul_comm c₂ c₁])
        map_zero' := gtExt (zero_smul k _)
        map_add' := fun c₁ c₂ => gtExt (add_smul c₁ c₂ _) }
    smul := fun c x => ⟨c • x.val⟩
    commutes' := fun c x => gtExt (by
      change mulMap A B (c • ((1 : A.R) ⊗ₜ[k] (1 : B.R))) x.val =
        mulMap A B x.val (c • ((1 : A.R) ⊗ₜ[k] (1 : B.R)))
      simp only [map_smul, LinearMap.smul_apply, tOne_mul, tMul_one])
    smul_def' := fun c x => gtExt (by
      change c • x.val = mulMap A B (c • ((1 : A.R) ⊗ₜ[k] (1 : B.R))) x.val
      simp only [map_smul, LinearMap.smul_apply, tOne_mul]) }

def tProj {k : Type} [CommRing k] (A B : DGA k) (n : ℕ) :
    TensorProduct k A.R B.R →ₗ[k] TensorProduct k A.R B.R :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => ∑ i ∈ Finset.range (n + 1), A.proj i a ⊗ₜ[k] B.proj (n - i) b
          map_add' := fun b₁ b₂ => by
            simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
          map_smul' := fun c b => by
            simp only [map_smul, RingHom.id_apply, TensorProduct.tmul_smul, Finset.smul_sum] }
      map_add' := fun a₁ a₂ => by
        ext b
        change (∑ i ∈ Finset.range (n + 1), A.proj i (a₁ + a₂) ⊗ₜ[k] B.proj (n - i) b) =
          (∑ i ∈ Finset.range (n + 1), A.proj i a₁ ⊗ₜ[k] B.proj (n - i) b) +
            ∑ i ∈ Finset.range (n + 1), A.proj i a₂ ⊗ₜ[k] B.proj (n - i) b
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext b
        change (∑ i ∈ Finset.range (n + 1), A.proj i (c • a) ⊗ₜ[k] B.proj (n - i) b) =
          c • ∑ i ∈ Finset.range (n + 1), A.proj i a ⊗ₜ[k] B.proj (n - i) b
        simp only [map_smul, TensorProduct.smul_tmul', Finset.smul_sum] }

def tProj_tmul_homog {k : Type} [CommRing k] (A B : DGA k) (m n r : ℕ)
    (a : A.R) (b : B.R) :
    tProj A B r (A.proj m a ⊗ₜ[k] B.proj n b) =
      if r = m + n then A.proj m a ⊗ₜ[k] B.proj n b else 0 := by
  simp only [tProj, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r = m + n
  · subst hr
    rw [if_pos rfl, Finset.sum_eq_single m]
    · simp [A.proj_idem, B.proj_idem]
    · intro i _ hi; simp [A.proj_idem, hi]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [A.proj_idem, B.proj_idem]
    by_cases him : i = m
    · subst him
      have hsub : r - i ≠ n := by
        have : i < r + 1 := Finset.mem_range.mp hi
        omega
      simp [hsub]
    · simp [him]

private def tExistsBound {k : Type} [CommRing k] (A B : DGA k) (x : TensorProduct k A.R B.R) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → tProj A B n x = 0) ∧ ∑ n ∈ Finset.range N, tProj A B n x = x := by
  refine TensorProduct.induction_on x ⟨0, fun _ _ => by simp, by simp⟩ ?_ ?_
  · intro a b
    refine ⟨A.degBound a + B.degBound b, ?_, ?_⟩
    · intro n hn
      simp only [tProj, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : A.degBound a ≤ i
      · rw [A.proj_eq_zero_of_le a i hi, TensorProduct.zero_tmul]
      · have hj : B.degBound b ≤ n - i := by omega
        rw [B.proj_eq_zero_of_le b (n - i) hj, TensorProduct.tmul_zero]
    · conv_lhs =>
        arg 2
        ext n
        rw [← A.sum_proj a, ← B.sum_proj b, TensorProduct.sum_tmul]
      conv_rhs => rw [← A.sum_proj a, ← B.sum_proj b, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i + j < A.degBound a + B.degBound b := by
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        omega
      simp only [tProj_tmul_homog]
      rw [Finset.sum_eq_single (i + j)]
      · simp
      · intro n _ hn; simp [hn]
      · intro h; exact absurd (Finset.mem_range.mpr hij) h
  · intro x y ⟨N₁, h₁a, h₁b⟩ ⟨N₂, h₂a, h₂b⟩
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro n hn
      rw [map_add, h₁a n (le_trans (le_max_left _ _) hn),
        h₂a n (le_trans (le_max_right _ _) hn), add_zero]
    · simp only [map_add, Finset.sum_add_distrib]
      have s1 : ∑ n ∈ Finset.range (max N₁ N₂), tProj A B n x = x := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left N₁ N₂)
        rw [hd, Finset.sum_range_add, h₁b]
        have hz : ∑ i ∈ Finset.range d, tProj A B (N₁ + i) x = 0 :=
          Finset.sum_eq_zero fun i _ => h₁a _ (Nat.le_add_right _ _)
        rw [hz, add_zero]
      have s2 : ∑ n ∈ Finset.range (max N₁ N₂), tProj A B n y = y := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right N₁ N₂)
        rw [hd, Finset.sum_range_add, h₂b]
        have hz : ∑ i ∈ Finset.range d, tProj A B (N₂ + i) y = 0 :=
          Finset.sum_eq_zero fun i _ => h₂a _ (Nat.le_add_right _ _)
        rw [hz, add_zero]
      rw [s1, s2]

private def tD_elem {k : Type} [CommRing k] (A B : DGA k) (a : A.R) (b : B.R) :
    TensorProduct k A.R B.R :=
  A.d a ⊗ₜ[k] b + ∑ i ∈ Finset.range (A.degBound a), ((-1 : k) ^ i) • (A.proj i a ⊗ₜ[k] B.d b)

private def tD_elem_range_eq {k : Type} [CommRing k] (A B : DGA k) (a : A.R) (b : B.R)
    (N : ℕ) (hN : A.degBound a ≤ N) :
    tD_elem A B a b =
      A.d a ⊗ₜ[k] b + ∑ i ∈ Finset.range N, ((-1 : k) ^ i) • (A.proj i a ⊗ₜ[k] B.d b) := by
  dsimp only [tD_elem]
  congr 1
  exact sum_proj_func_eq A a (fun i ai => ((-1 : k) ^ i) • (ai ⊗ₜ[k] B.d b))
    (fun i => by simp) (A.degBound a) N le_rfl hN

private def tD {k : Type} [CommRing k] (A B : DGA k) :
    TensorProduct k A.R B.R →ₗ[k] TensorProduct k A.R B.R :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => tD_elem A B a b
          map_add' := fun b₁ b₂ => by
            simp only [tD_elem, map_add, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib]
            abel
          map_smul' := fun c b => by
            simp only [tD_elem, map_smul, RingHom.id_apply, TensorProduct.tmul_smul, smul_add,
              smul_comm c, Finset.smul_sum] }
      map_add' := fun a₁ a₂ => by
        ext b
        change tD_elem A B (a₁ + a₂) b = tD_elem A B a₁ b + tD_elem A B a₂ b
        let N := max (A.degBound a₁) (max (A.degBound a₂) (A.degBound (a₁ + a₂)))
        rw [tD_elem_range_eq A B (a₁ + a₂) b N (le_trans (le_max_right _ _) (le_max_right _ _)),
          tD_elem_range_eq A B a₁ b N (le_max_left _ _),
          tD_elem_range_eq A B a₂ b N (le_trans (le_max_left _ _) (le_max_right _ _))]
        simp only [map_add, TensorProduct.add_tmul, smul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c a => by
        ext b
        change tD_elem A B (c • a) b = c • tD_elem A B a b
        let N := max (A.degBound a) (A.degBound (c • a))
        rw [tD_elem_range_eq A B (c • a) b N (le_max_right _ _),
          tD_elem_range_eq A B a b N (le_max_left _ _)]
        simp only [map_smul, TensorProduct.smul_tmul', smul_add, smul_comm c, Finset.smul_sum] }

private def tD_homog {k : Type} [CommRing k] (A B : DGA k) (m n : ℕ) (a : A.R) (b : B.R) :
    tD A B (A.proj m a ⊗ₜ[k] B.proj n b) =
      A.d (A.proj m a) ⊗ₜ[k] B.proj n b +
        ((-1 : k) ^ m) • (A.proj m a ⊗ₜ[k] B.d (B.proj n b)) := by
  change tD_elem A B (A.proj m a) (B.proj n b) = _
  let N := max (A.degBound (A.proj m a)) (m + 1)
  rw [tD_elem_range_eq A B _ _ N (le_max_left _ _)]
  congr 1
  rw [Finset.sum_eq_single m]
  · simp [A.proj_idem]
  · intro i _ hi; simp [A.proj_idem, hi]
  · intro hm; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _))) hm

private def tProj_tmul {k : Type} [CommRing k] (A B : DGA k) (n : ℕ) (a : A.R) (b : B.R) :
    tProj A B n (a ⊗ₜ[k] b) = ∑ i ∈ Finset.range (n + 1), A.proj i a ⊗ₜ[k] B.proj (n - i) b := by
  simp only [tProj, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]

private noncomputable def gtProj {k : Type} [CommRing k] (A B : DGA k) (n : ℕ) :
    GradedTensor k A B →ₗ[k] GradedTensor k A B where
  toFun x := ⟨tProj A B n x.val⟩
  map_add' x y := gtExt (map_add (tProj A B n) x.val y.val)
  map_smul' c x := gtExt (map_smul (tProj A B n) c x.val)

private noncomputable def gtD {k : Type} [CommRing k] (A B : DGA k) :
    GradedTensor k A B →ₗ[k] GradedTensor k A B where
  toFun x := ⟨tD A B x.val⟩
  map_add' x y := gtExt (map_add (tD A B) x.val y.val)
  map_smul' c x := gtExt (map_smul (tD A B) c x.val)

noncomputable def tensor {k : Type} [CommRing k] (A B : DGA k) : DGA k where
  R := GradedTensor k A B
  instRing := tRing A B
  instAlg := tAlg A B
  proj := gtProj A B
  proj_idem m n x := by
    rcases x with ⟨x⟩
    refine gtExt ?_
    split_ifs with hmn
    · subst hmn
      change tProj A B m (tProj A B m x) = tProj A B m x
      refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
        rw [map_add, map_add, hx, hy])
      conv_lhs => rw [← A.sum_proj a, ← B.sum_proj b]
      conv_rhs => rw [← A.sum_proj a, ← B.sum_proj b]
      simp only [TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [tProj_tmul_homog]
      by_cases hn : m = i + j
      · subst hn; rw [if_pos rfl, tProj_tmul_homog, if_pos rfl]
      · rw [if_neg hn, map_zero]
    · change tProj A B m (tProj A B n x) = 0
      refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
        rw [map_add, map_add, hx, hy, add_zero])
      conv_lhs => rw [← A.sum_proj a, ← B.sum_proj b]
      simp only [TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [tProj_tmul_homog]
      by_cases hn : n = i + j
      · subst hn; rw [if_pos rfl, tProj_tmul_homog, if_neg hmn]
      · rw [if_neg hn, map_zero]
  degBound x := Classical.choose (tExistsBound A B x.val)
  proj_eq_zero_of_le x n hn := gtExt ((Classical.choose_spec (tExistsBound A B x.val)).1 n hn)
  sum_proj x := gtExt (by
    have hadd : ∀ (s : Finset ℕ) (f : ℕ → GradedTensor k A B), (∑ n ∈ s, f n).val = ∑ n ∈ s, (f n).val := by
      intro s f; induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((f a).val + ·) ih
    change (∑ n ∈ Finset.range (Classical.choose (tExistsBound A B x.val)), gtProj A B n x).val = x.val
    rw [hadd]
    exact (Classical.choose_spec (tExistsBound A B x.val)).2)
  proj_one n := gtExt (by
    have ha1 : (1 : A.R) = A.proj 0 1 := by simpa using (A.proj_one 0).symm
    have hb1 : (1 : B.R) = B.proj 0 1 := by simpa using (B.proj_one 0).symm
    split_ifs with hn
    · subst hn
      change tProj A B 0 ((1 : A.R) ⊗ₜ[k] (1 : B.R)) = (1 : A.R) ⊗ₜ[k] (1 : B.R)
      conv_lhs => rw [ha1, hb1, tProj_tmul_homog]
      simp [← ha1, ← hb1]
    · change tProj A B n ((1 : A.R) ⊗ₜ[k] (1 : B.R)) = 0
      conv_lhs => rw [ha1, hb1, tProj_tmul_homog]
      simp [hn])
  proj_mul m n r x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    refine gtExt ?_
    split_ifs with hrmn
    · change tProj A B r (mulMap A B (tProj A B m x) (tProj A B n y)) =
        mulMap A B (tProj A B m x) (tProj A B n y)
      refine TensorProduct.induction_on x (by simp) (fun a₁ b₁ => ?_) (fun x₁ x₂ h₁ h₂ => by
        simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂])
      refine TensorProduct.induction_on y (by simp) (fun a₂ b₂ => ?_) (fun y₁ y₂ h₁ h₂ => by
        simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂])
      simp only [tProj_tmul, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
      rw [mulMap_homog, map_smul]
      have ha : A.proj i a₁ * A.proj j a₂ = A.proj (i + j) (A.proj i a₁ * A.proj j a₂) :=
        by simpa using (A.proj_mul i j (i + j) a₁ a₂).symm
      have hb : B.proj (m - i) b₁ * B.proj (n - j) b₂ =
          B.proj ((m - i) + (n - j)) (B.proj (m - i) b₁ * B.proj (n - j) b₂) :=
        by simpa using (B.proj_mul (m - i) (n - j) ((m - i) + (n - j)) b₁ b₂).symm
      conv_lhs => rw [ha, hb, tProj_tmul_homog]
      have hdeg : r = (i + j) + ((m - i) + (n - j)) := by
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        omega
      rw [if_pos hdeg, ← ha, ← hb]
    · change tProj A B r (mulMap A B (tProj A B m x) (tProj A B n y)) = 0
      refine TensorProduct.induction_on x (by simp) (fun a₁ b₁ => ?_) (fun x₁ x₂ h₁ h₂ => by
        simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂, add_zero])
      refine TensorProduct.induction_on y (by simp) (fun a₂ b₂ => ?_) (fun y₁ y₂ h₁ h₂ => by
        simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂, add_zero])
      simp only [tProj_tmul, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
      rw [mulMap_homog, map_smul]
      have ha : A.proj i a₁ * A.proj j a₂ = A.proj (i + j) (A.proj i a₁ * A.proj j a₂) :=
        by simpa using (A.proj_mul i j (i + j) a₁ a₂).symm
      have hb : B.proj (m - i) b₁ * B.proj (n - j) b₂ =
          B.proj ((m - i) + (n - j)) (B.proj (m - i) b₁ * B.proj (n - j) b₂) :=
        by simpa using (B.proj_mul (m - i) (n - j) ((m - i) + (n - j)) b₁ b₂).symm
      conv_lhs => rw [ha, hb, tProj_tmul_homog]
      have hne : r ≠ (i + j) + ((m - i) + (n - j)) := by
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        omega
      rw [if_neg hne, smul_zero]
  d := gtD A B
  d_proj_zero x := by
    rcases x with ⟨x⟩
    refine gtExt ?_
    change tD A B (tProj A B 0 x) = 0
    refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
      rw [map_add, map_add, hx, hy, add_zero])
    simp only [tProj_tmul, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    rw [tD_homog, A.d_proj_zero, B.d_proj_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, smul_zero, add_zero]
  d_proj_succ n r x := by
    rcases x with ⟨x⟩
    refine gtExt ?_
    split_ifs with hrn
    · subst hrn
      change tProj A B r (tD A B (tProj A B (r + 1) x)) = tD A B (tProj A B (r + 1) x)
      refine TensorProduct.induction_on x (by simp) (fun a b => ?_)
        (fun x y hx hy => by simp only [map_add] at hx hy ⊢; rw [hx, hy])
      rw [tProj_tmul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [tD_homog, map_add, map_smul]
      rcases i with _ | i'
      · simp only [Nat.sub_zero, pow_zero, one_smul]
        rw [A.d_proj_zero, TensorProduct.zero_tmul, map_zero, zero_add]
        have hb : B.d (B.proj (r + 1) b) = B.proj r (B.d (B.proj (r + 1) b)) :=
          by simpa using (B.d_proj_succ r r b).symm
        conv_lhs => rw [hb, tProj_tmul_homog]
        simp [← hb]
      · have hi' : i' < r + 1 := by have := Finset.mem_range.mp hi; omega
        have ha : A.d (A.proj (i' + 1) a) = A.proj i' (A.d (A.proj (i' + 1) a)) :=
          by simpa using (A.d_proj_succ i' i' a).symm
        have h1 : tProj A B r (A.d (A.proj (i' + 1) a) ⊗ₜ[k] B.proj (r + 1 - (i' + 1)) b) =
            A.d (A.proj (i' + 1) a) ⊗ₜ[k] B.proj (r + 1 - (i' + 1)) b := by
          conv_lhs => rw [ha, tProj_tmul_homog]
          have hsum : r = i' + (r + 1 - (i' + 1)) := by omega
          rw [if_pos hsum, ← ha]
        rw [h1]
        rcases hsub : r + 1 - (i' + 1) with _ | j'
        · rw [B.d_proj_zero, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
        · have hb : B.d (B.proj (j' + 1) b) = B.proj j' (B.d (B.proj (j' + 1) b)) :=
            by simpa using (B.d_proj_succ j' j' b).symm
          have h2 : tProj A B r (A.proj (i' + 1) a ⊗ₜ[k] B.d (B.proj (j' + 1) b)) =
              A.proj (i' + 1) a ⊗ₜ[k] B.d (B.proj (j' + 1) b) := by
            conv_lhs => rw [hb, tProj_tmul_homog]
            have hsum : r = (i' + 1) + j' := by omega
            rw [if_pos hsum, ← hb]
          rw [h2]
    · change tProj A B r (tD A B (tProj A B (n + 1) x)) = 0
      refine TensorProduct.induction_on x (by simp) (fun a b => ?_)
        (fun x y hx hy => by simp only [map_add] at hx hy ⊢; rw [hx, hy, add_zero])
      rw [tProj_tmul, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [tD_homog, map_add, map_smul]
      have h1 : tProj A B r (A.d (A.proj i a) ⊗ₜ[k] B.proj (n + 1 - i) b) = 0 := by
        rcases i with _ | i'
        · rw [A.d_proj_zero, TensorProduct.zero_tmul, map_zero]
        · have ha : A.d (A.proj (i' + 1) a) = A.proj i' (A.d (A.proj (i' + 1) a)) :=
            by simpa using (A.d_proj_succ i' i' a).symm
          conv_lhs => rw [ha, tProj_tmul_homog]
          have hne : r ≠ i' + (n + 1 - (i' + 1)) := by
            have := Finset.mem_range.mp hi; omega
          rw [if_neg hne]
      have h2 : tProj A B r (A.proj i a ⊗ₜ[k] B.d (B.proj (n + 1 - i) b)) = 0 := by
        rcases hsub : n + 1 - i with _ | j'
        · rw [B.d_proj_zero, TensorProduct.tmul_zero, map_zero]
        · have hb : B.d (B.proj (j' + 1) b) = B.proj j' (B.d (B.proj (j' + 1) b)) :=
            by simpa using (B.d_proj_succ j' j' b).symm
          conv_lhs => rw [hb, tProj_tmul_homog]
          have hne : r ≠ i + j' := by
            have := Finset.mem_range.mp hi; omega
          rw [if_neg hne]
      rw [h1, h2, smul_zero, add_zero]
  d_d x := by
    rcases x with ⟨x⟩
    refine gtExt ?_
    change tD A B (tD A B x) = 0
    refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
      rw [map_add, map_add, hx, hy, add_zero])
    conv_lhs => rw [← A.sum_proj a, ← B.sum_proj b, TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    rw [tD_homog, map_add, map_smul]
    have ht1 : tD A B (A.d (A.proj m a) ⊗ₜ[k] B.proj n b) =
        ((-1 : k) ^ (m - 1)) • (A.d (A.proj m a) ⊗ₜ[k] B.d (B.proj n b)) := by
      rcases m with _ | m'
      · simp [A.d_proj_zero]
      · have ha : A.d (A.proj (m' + 1) a) = A.proj m' (A.d (A.proj (m' + 1) a)) :=
          by simpa using (A.d_proj_succ m' m' a).symm
        conv_lhs => rw [ha, tD_homog]
        rw [← ha, A.d_d, TensorProduct.zero_tmul, zero_add]
        simp
    have ht2 : tD A B (A.proj m a ⊗ₜ[k] B.d (B.proj n b)) =
        A.d (A.proj m a) ⊗ₜ[k] B.d (B.proj n b) := by
      rcases n with _ | n'
      · simp [B.d_proj_zero]
      · have hb : B.d (B.proj (n' + 1) b) = B.proj n' (B.d (B.proj (n' + 1) b)) :=
          by simpa using (B.d_proj_succ n' n' b).symm
        conv_lhs => rw [hb, tD_homog]
        rw [← hb, B.d_d, TensorProduct.tmul_zero, smul_zero, add_zero]
    rw [ht1, ht2]
    rcases m with _ | m'
    · simp [A.d_proj_zero]
    · simp only [Nat.add_sub_cancel, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]
  d_mul m n x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    refine gtExt ?_
    change tD A B (mulMap A B (tProj A B m x) (tProj A B n y)) =
      mulMap A B (tD A B (tProj A B m x)) (tProj A B n y) +
        ((-1 : k) ^ m) • mulMap A B (tProj A B m x) (tD A B (tProj A B n y))
    refine TensorProduct.induction_on x (by simp) (fun a₁ b₁ => ?_) (fun x₁ x₂ h₁ h₂ => by
      simp only [map_add, LinearMap.add_apply, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]; abel)
    refine TensorProduct.induction_on y (by simp) (fun a₂ b₂ => ?_) (fun y₁ y₂ h₁ h₂ => by
      simp only [map_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]; abel)
    rw [tProj_tmul, tProj_tmul]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mulMap_homog, map_smul]
    have ha12 : A.proj i a₁ * A.proj j a₂ = A.proj (i + j) (A.proj i a₁ * A.proj j a₂) :=
      by simpa using (A.proj_mul i j (i + j) a₁ a₂).symm
    have hb12 : B.proj (m - i) b₁ * B.proj (n - j) b₂ =
        B.proj ((m - i) + (n - j)) (B.proj (m - i) b₁ * B.proj (n - j) b₂) :=
      by simpa using (B.proj_mul (m - i) (n - j) ((m - i) + (n - j)) b₁ b₂).symm
    conv_lhs => rw [ha12, hb12, tD_homog, ← ha12, ← hb12]
    rw [A.d_mul i j, B.d_mul (m - i) (n - j)]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add, smul_smul]
    have hdA : ∀ (r : ℕ) (a : A.R),
        A.d (A.proj r a) = A.proj (r - 1) (A.d (A.proj r a)) := by
      intro r a
      rcases r with _ | r'
      · simp [A.d_proj_zero]
      · exact by simpa using (A.d_proj_succ r' r' a).symm
    have hdB : ∀ (r : ℕ) (b : B.R),
        B.d (B.proj r b) = B.proj (r - 1) (B.d (B.proj r b)) := by
      intro r b
      rcases r with _ | r'
      · simp [B.d_proj_zero]
      · exact by simpa using (B.d_proj_succ r' r' b).symm
    rw [tD_homog, tD_homog, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul]
    conv_rhs =>
      rw [hdA i a₁, mulMap_homog, ← hdA i a₁]
      rw [hdB (m - i) b₁, mulMap_homog, ← hdB (m - i) b₁]
      rw [hdA j a₂, mulMap_homog, ← hdA j a₂]
      rw [hdB (n - j) b₂, mulMap_homog, ← hdB (n - j) b₂]
    simp only [← TensorProduct.smul_tmul', smul_smul, smul_add]
    have hs2 : ((-1 : k) ^ ((m - i) * j) * (-1 : k) ^ i) •
          ((A.proj i a₁ * A.d (A.proj j a₂)) ⊗ₜ[k] (B.proj (m - i) b₁ * B.proj (n - j) b₂)) =
        ((-1 : k) ^ m * (-1 : k) ^ ((m - i) * (j - 1))) •
          ((A.proj i a₁ * A.d (A.proj j a₂)) ⊗ₜ[k] (B.proj (m - i) b₁ * B.proj (n - j) b₂)) := by
      rcases j with _ | j'
      · simp [A.d_proj_zero]
      · congr 1
        rw [Nat.add_sub_cancel, ← pow_add, ← pow_add]
        congr 1
        zify [him]
        ring
    have hs3 : ((-1 : k) ^ ((m - i) * j) * (-1 : k) ^ (i + j)) •
          ((A.proj i a₁ * A.proj j a₂) ⊗ₜ[k] (B.d (B.proj (m - i) b₁) * B.proj (n - j) b₂)) =
        ((-1 : k) ^ i * (-1 : k) ^ (((m - i) - 1) * j)) •
          ((A.proj i a₁ * A.proj j a₂) ⊗ₜ[k] (B.d (B.proj (m - i) b₁) * B.proj (n - j) b₂)) := by
      rcases hsub : m - i with _ | k'
      · simp [B.d_proj_zero]
      · congr 1
        rw [Nat.add_sub_cancel, ← pow_add, ← pow_add]
        have hpow : (-1 : k) ^ (k' * j + i + 2 * j) = (-1 : k) ^ (i + k' * j) := by
          rw [show k' * j + i + 2 * j = (i + k' * j) + 2 * j by ring, pow_add, pow_mul]
          simp
        rw [show (k' + 1) * j + (i + j) = k' * j + i + 2 * j by ring, hpow]
    have hs4 : ((-1 : k) ^ ((m - i) * j) * ((-1 : k) ^ (i + j) * (-1 : k) ^ (m - i))) =
        ((-1 : k) ^ m * ((-1 : k) ^ j * (-1 : k) ^ ((m - i) * j))) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hs2, hs3, hs4]
    abel

structure DGAHom {k : Type} [CommRing k] (A B : DGA k) where
  toAlgHom : A.R →ₐ[k] B.R
  proj_map : ∀ (n : ℕ) (x : A.R), toAlgHom (A.proj n x) = B.proj n (toAlgHom x)
  d_map : ∀ x : A.R, toAlgHom (A.d x) = B.d (toAlgHom x)

def DGAHom.id {k : Type} [CommRing k] (A : DGA k) : DGAHom A A where
  toAlgHom := AlgHom.id k A.R
  proj_map _ _ := rfl
  d_map _ := rfl

def DGAHom.comp {k : Type} [CommRing k] {A B C : DGA k}
    (g : DGAHom B C) (f : DGAHom A B) : DGAHom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  proj_map n x := by simp only [AlgHom.comp_apply, f.proj_map, g.proj_map]
  d_map x := by simp only [AlgHom.comp_apply, f.d_map, g.d_map]

noncomputable def tensorHom {k : Type} [CommRing k] {A₁ A₂ B₁ B₂ : DGA k}
    (f : DGAHom A₁ A₂) (g : DGAHom B₁ B₂) : DGAHom (tensor A₁ B₁) (tensor A₂ B₂) where
  toAlgHom :=
    { toFun := fun x => ⟨TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x.val⟩
      map_one' := gtExt (by
        change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
            ((1 : A₁.R) ⊗ₜ[k] (1 : B₁.R)) = (1 : A₂.R) ⊗ₜ[k] (1 : B₂.R)
        simp)
      map_mul' := fun ⟨x⟩ ⟨y⟩ => gtExt (by
        change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (mulMap A₁ B₁ x y) =
          mulMap A₂ B₂ (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x)
            (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap y)
        refine TensorProduct.induction_on x (by simp) (fun a₁ b₁ => ?_) (fun x₁ x₂ h₁ h₂ => by
          simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂])
        refine TensorProduct.induction_on y (by simp) (fun a₂ b₂ => ?_) (fun y₁ y₂ h₁ h₂ => by
          simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂])
        conv_lhs => rw [← A₁.sum_proj a₁, ← B₁.sum_proj b₁, ← A₁.sum_proj a₂, ← B₁.sum_proj b₂]
        conv_rhs => rw [← A₁.sum_proj a₁, ← B₁.sum_proj b₁, ← A₁.sum_proj a₂, ← B₁.sum_proj b₂]
        simp only [TensorProduct.sum_tmul]
        simp only [TensorProduct.tmul_sum, map_sum, LinearMap.coe_sum,
          Finset.sum_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
        refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun m₂ _ =>
          Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
        rw [mulMap_homog, map_smul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, map_mul, map_mul, f.proj_map, f.proj_map,
          g.proj_map, g.proj_map, mulMap_homog])
      map_zero' := gtExt (by
        change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
            (0 : TensorProduct k A₁.R B₁.R) = 0
        simp)
      map_add' := fun ⟨x⟩ ⟨y⟩ => gtExt (by
        change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (x + y) =
          TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x +
            TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap y
        simp)
      commutes' := fun c => gtExt (by
        change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
            (c • ((1 : A₁.R) ⊗ₜ[k] (1 : B₁.R))) = c • ((1 : A₂.R) ⊗ₜ[k] (1 : B₂.R))
        simp) }
  proj_map n x := by
    rcases x with ⟨x⟩
    refine gtExt ?_
    change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (tProj A₁ B₁ n x) =
      tProj A₂ B₂ n (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x)
    refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x₁ x₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    simp only [tProj, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, f.proj_map, g.proj_map]
  d_map x := by
    rcases x with ⟨x⟩
    refine gtExt ?_
    change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (tD A₁ B₁ x) =
      tD A₂ B₂ (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x)
    refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x₁ x₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    conv_lhs => rw [← A₁.sum_proj a, ← B₁.sum_proj b]
    conv_rhs => rw [← A₁.sum_proj a, ← B₁.sum_proj b]
    simp only [map_sum]
    simp only [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [tD_homog, map_add, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      f.d_map, g.d_map, f.proj_map, g.proj_map, tD_homog]

def IsQuasiIso {k : Type} [CommRing k] {A B : DGA k} (f : DGAHom A B) : Prop :=
  (∀ (n : ℕ) (b : B.R), B.proj n b = b → B.d b = 0 →
    ∃ (a : A.R) (b' : B.R), A.proj n a = a ∧ A.d a = 0 ∧
      B.proj (n + 1) b' = b' ∧ f.toAlgHom a + B.d b' = b) ∧
  (∀ (n : ℕ) (a : A.R) (b' : B.R), A.proj n a = a → A.d a = 0 →
    B.proj (n + 1) b' = b' → f.toAlgHom a = B.d b' →
    ∃ a' : A.R, A.proj (n + 1) a' = a' ∧ a = A.d a')

def IsFibration {k : Type} [CommRing k] {A B : DGA k} (f : DGAHom A B) : Prop :=
  ∀ (n : ℕ) (b : B.R), B.proj (n + 1) b = b →
    ∃ a : A.R, A.proj (n + 1) a = a ∧ f.toAlgHom a = b

def IsCofibration {k : Type} [CommRing k] {A B : DGA k} (i : DGAHom A B) : Prop :=
  ∀ {R T : DGA k} (p : DGAHom R T), IsQuasiIso p → IsFibration p →
    ∀ (u : DGAHom A R) (v : DGAHom B T),
      DGAHom.comp p u = DGAHom.comp v i →
      ∃ h : DGAHom B R, DGAHom.comp h i = u ∧ DGAHom.comp p h = v

def IsPushout {k : Type} [CommRing k] {A B C P : DGA k}
    (f : DGAHom A B) (g : DGAHom A C) (inl : DGAHom B P) (inr : DGAHom C P) : Prop :=
  DGAHom.comp inl f = DGAHom.comp inr g ∧
  ∀ {Q : DGA k} (u : DGAHom B Q) (v : DGAHom C Q),
    DGAHom.comp u f = DGAHom.comp v g →
    ∃! h : DGAHom P Q, DGAHom.comp h inl = u ∧ DGAHom.comp h inr = v

def PushoutProductAxiom (k : Type) [CommRing k] : Prop :=
  ∀ {A B C D : DGA k} (i : DGAHom A B) (j : DGAHom C D),
    IsCofibration i → IsCofibration j →
    ∀ (P : DGA k) (inl : DGAHom (tensor B C) P) (inr : DGAHom (tensor A D) P),
      IsPushout (tensorHom i (DGAHom.id C)) (tensorHom (DGAHom.id A) j) inl inr →
      ∀ m : DGAHom P (tensor B D),
        DGAHom.comp m inl = tensorHom (DGAHom.id B) j →
        DGAHom.comp m inr = tensorHom i (DGAHom.id D) →
        IsCofibration m

theorem main : ∀ (k : Type) [Field k], PushoutProductAxiom k := by
  sorry

end OMA.S_mo_311436
