import OMAStatements.S_mo_306904
import Mathlib

namespace OMA306904

open Equiv OMA.S_mo_306904

theorem inv_zpow {α β : Type*} (σ : Perm α) (f : α → β) (hf : ∀ i, f (σ i) = f i) (k : ℤ) :
    ∀ x : α, f ((σ ^ k) x) = f x := by
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ k ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, hf]
  | pred k ih =>
    intro x
    rw [zpow_sub_one, Perm.mul_apply, ih]
    have := hf (σ⁻¹ x)
    simpa using this.symm

/-- functions invariant under a permutation are the functions on its cycle quotient -/
def invEquiv {α : Type*} (σ : Perm α) (β : Type*) :
    {f : α → β // ∀ i, f (σ i) = f i} ≃ (Quotient (Perm.SameCycle.setoid σ) → β) where
  toFun f := Quotient.lift f.1 (by
    intro x y h
    obtain ⟨k, rfl⟩ := h
    exact (inv_zpow σ f.1 f.2 k x).symm)
  invFun g := ⟨fun i => g (Quotient.mk _ i), fun i => congrArg g (Quotient.sound
    (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ i)))⟩
  left_inv f := by ext; rfl
  right_inv g := by ext c; induction c using Quotient.inductionOn; rfl

theorem two_pow_cycles {m : ℕ} (σ : Perm (Fin m)) :
    Nat.card {f : Fin m → Bool // ∀ i, f (σ i) = f i} = 2 ^ Nat.card (Cycles σ) := by
  rw [Nat.card_congr (invEquiv σ Bool), Nat.card_fun]
  simp

/-- p = 0 : the new point is a fixed point -/
def stepZero {m : ℕ} (e : Perm (Fin m)) (β : Type*) :
    {f : Fin (m + 1) → β // ∀ i, f (Perm.decomposeFin.symm (0, e) i) = f i} ≃
      β × {g : Fin m → β // ∀ i, g (e i) = g i} where
  toFun f := (f.1 0, ⟨fun i => f.1 i.succ, fun i => by
    have := f.2 i.succ
    rw [Perm.decomposeFin_symm_apply_succ] at this
    simpa using this⟩)
  invFun x := ⟨Fin.cons x.1 x.2.1, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Perm.decomposeFin_symm_apply_zero]
    · rw [Perm.decomposeFin_symm_apply_succ]
      simpa using x.2.2 j⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv x := by
    obtain ⟨b, g, hg⟩ := x
    simp

/-- p ≠ 0 : the new point is inserted into an existing cycle -/
def stepSucc {m : ℕ} (e : Perm (Fin m)) (q : Fin m) (β : Type*) :
    {f : Fin (m + 1) → β // ∀ i, f (Perm.decomposeFin.symm (q.succ, e) i) = f i} ≃
      {g : Fin m → β // ∀ i, g (e i) = g i} where
  toFun f := ⟨fun i => f.1 i.succ, fun i => by
    have h0 := f.2 0
    rw [Perm.decomposeFin_symm_apply_zero] at h0
    have := f.2 i.succ
    rw [Perm.decomposeFin_symm_apply_succ] at this
    show f.1 (e i).succ = f.1 i.succ
    by_cases h : e i = q
    · rw [h, swap_apply_right] at this
      rw [h, h0, this]
    · rwa [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h' => h (Fin.succ_injective _ h'))]
        at this⟩
  invFun g := ⟨Fin.cons (g.1 q) g.1, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Perm.decomposeFin_symm_apply_zero]; simp
    · rw [Perm.decomposeFin_symm_apply_succ]
      by_cases h : e j = q
      · rw [h, swap_apply_right]
        have := g.2 j
        rw [h] at this
        simpa using this
      · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h' => h (Fin.succ_injective _ h'))]
        simpa using g.2 j⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have h0 := f.2 0
    rw [Perm.decomposeFin_symm_apply_zero] at h0
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · simp
  right_inv g := by
    apply Subtype.ext
    funext i
    simp

theorem cycles_zero {m : ℕ} (e : Perm (Fin m)) :
    Nat.card (Cycles (Perm.decomposeFin.symm (0, e))) = Nat.card (Cycles e) + 1 := by
  have h1 := two_pow_cycles (Perm.decomposeFin.symm ((0 : Fin (m + 1)), e))
  rw [Nat.card_congr (stepZero e Bool), Nat.card_prod, two_pow_cycles e] at h1
  have h2 : 2 ^ (Nat.card (Cycles e) + 1) =
      2 ^ Nat.card (Cycles (Perm.decomposeFin.symm ((0 : Fin (m + 1)), e))) := by
    rw [← h1, pow_succ]; simp [mul_comm]
  exact (Nat.pow_right_injective (le_refl 2) h2).symm

theorem cycles_succ {m : ℕ} (e : Perm (Fin m)) (q : Fin m) :
    Nat.card (Cycles (Perm.decomposeFin.symm (q.succ, e))) = Nat.card (Cycles e) := by
  have h1 := two_pow_cycles (Perm.decomposeFin.symm (q.succ, e))
  rw [Nat.card_congr (stepSucc e q Bool), two_pow_cycles e] at h1
  exact (Nat.pow_right_injective (le_refl 2) h1).symm

theorem sum_pow_cycles (z : ℝ) : ∀ m : ℕ,
    ∑ σ : Perm (Fin m), z ^ Nat.card (Cycles σ) = ∏ i : Fin m, (z + (i.val : ℝ)) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [← Equiv.sum_comp (Perm.decomposeFin (n := m)).symm, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.prod_univ_castSucc]
    simp only [cycles_zero, cycles_succ, pow_succ, Fin.val_castSucc, Fin.val_last]
    rw [← Finset.sum_mul, ih]
    simp
    ring

theorem card_mergedParts {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  unfold mergedParts
  rw [Multiset.card_map]
  exact (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _)).symm

theorem sum_mergedParts {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i, a i := by
  classical
  unfold mergedParts
  rw [Finset.sum_map_val, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem pos_mergedParts {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    ∀ x ∈ mergedParts a σ, 0 < x := by
  classical
  unfold mergedParts
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  induction c using Quotient.inductionOn with
  | _ j =>
    exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, by simp [ha j]⟩

/-- the partition whose parts are the merged parts -/
noncomputable def partOf {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    Nat.Partition (∑ i, a i) :=
  ⟨mergedParts a σ, fun {i} hi => pos_mergedParts a ha σ i hi, sum_mergedParts a σ⟩

end OMA306904

open Equiv OMA.S_mo_306904 OMA306904

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z hz
  classical
  have key : ∀ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card =
      (∑ σ : Perm (Fin m), if b = partOf a ha σ then z ^ Nat.card (Cycles σ) else 0) /
        (labelingFactor a : ℝ) := by
    intro b
    have hc : coefficient a b.parts = ((-1 : ℝ) ^ (m - b.parts.card) *
        ∑ σ : Perm (Fin m), if b = partOf a ha σ then (1 : ℝ) else 0) /
          (labelingFactor a : ℝ) := by
      unfold coefficient
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : mergedParts a σ = b.parts
      · have hb : b = partOf a ha σ := Nat.Partition.ext h.symm
        rw [if_pos h, if_pos hb, mul_one, ← h, card_mergedParts]
      · have hb : ¬ b = partOf a ha σ := fun hb => h (by rw [hb]; rfl)
        rw [if_neg h, if_neg hb, mul_zero]
    have hnn : (0 : ℝ) ≤ ∑ σ : Perm (Fin m), if b = partOf a ha σ then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num
    rw [hc, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn,
      abs_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [one_mul, h]
      congr 1
      exact card_mergedParts a σ
    · rw [zero_mul]
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  rw [← sum_pow_cycles]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp
