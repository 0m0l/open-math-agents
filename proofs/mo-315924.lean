import OMAStatements.S_mo_315924
import Mathlib

open OMA.S_mo_315924

namespace OMAMo315924Proof

/-! ### Part 0: Combinatorial sign lemmas -/

private lemma invCount_union_left {r : ℕ} {S T W : Finset (Fin r)} (hST : Disjoint S T) :
    invCount (S ∪ T) W = invCount S W + invCount T W := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
  have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
  exact Finset.disjoint_left.mp hST h1 h2

private lemma invCount_union_right {r : ℕ} {S T W : Finset (Fin r)} (hTW : Disjoint T W) :
    invCount S (T ∪ W) = invCount S T + invCount S W := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
  have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
  exact Finset.disjoint_left.mp hTW h1 h2

private lemma invCount_empty_left {r : ℕ} (T : Finset (Fin r)) : invCount ∅ T = 0 := by
  simp [invCount]

private lemma invCount_empty_right {r : ℕ} (S : Finset (Fin r)) : invCount S ∅ = 0 := by
  simp [invCount]

private lemma invCount_singleton_left {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    invCount {a} T = (T.filter fun b => b < a).card := by
  unfold invCount
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) heq
  · intro b hb
    simp only [Finset.mem_filter] at hb
    exact ⟨(a, b), by simp [hb.1, hb.2], rfl⟩

private lemma invCount_singleton_right {r : ℕ} (S : Finset (Fin r)) (b : Fin r) :
    invCount S {b} = (S.filter fun a => b < a).card := by
  unfold invCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext heq (hp₁.1.2.trans hp₂.1.2.symm)
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact ⟨(a, b), by simp [ha.1, ha.2], rfl⟩

private lemma invCount_symm {r : ℕ} {S T : Finset (Fin r)} (hST : Disjoint S T) :
    invCount S T + invCount T S = S.card * T.card := by
  unfold invCount
  have hswap : ((T ×ˢ S).filter fun p => p.2 < p.1).card =
      ((S ×ˢ T).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      cases heq; rfl
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(b, a), by simp [hp.1.1, hp.1.2, hp.2], rfl⟩
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hunion : ((S ×ˢ T).filter fun p => p.2 < p.1) ∪ ((S ×ˢ T).filter fun p => p.1 < p.2) =
        S ×ˢ T := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ⟨ha, hb⟩
        have hne : a ≠ b := fun heq => Finset.disjoint_left.mp hST ha (heq ▸ hb)
        rcases lt_or_gt_of_ne hne with h | h
        · right; exact ⟨⟨ha, hb⟩, h⟩
        · left; exact ⟨⟨ha, hb⟩, h⟩
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact lt_asymm (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2

private lemma koszulSign_assoc {r : ℕ} {S T W : Finset (Fin r)}
    (hST : Disjoint S T) (hTW : Disjoint T W) :
    koszulSign S T * koszulSign (S ∪ T) W = koszulSign T W * koszulSign S (T ∪ W) := by
  unfold koszulSign
  rw [← pow_add, ← pow_add, invCount_union_left hST, invCount_union_right hTW]
  congr 1; omega

private lemma koszulSign_comm {r : ℕ} {S T : Finset (Fin r)} (hST : Disjoint S T) :
    koszulSign S T = (-1 : ℤ) ^ (S.card * T.card) * koszulSign T S := by
  unfold koszulSign
  rw [← pow_add]
  have h := invCount_symm hST
  have : invCount S T + (S.card * T.card + invCount T S) = 2 * invCount S T + 2 * invCount T S := by omega
  have heq : (-1 : ℤ) ^ (S.card * T.card + invCount T S) =
      (-1 : ℤ) ^ (invCount S T + 2 * invCount T S) := by
    congr 1; omega
  rw [heq, pow_add]
  have h2 : (-1 : ℤ) ^ (2 * invCount T S) = 1 := by rw [pow_mul]; norm_num
  rw [h2, mul_one]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma eraseSign_insert_eq {r : ℕ} {U : Finset (Fin r)} {i : Fin r} :
    (insert i U).filter (fun j => j < i) = U.filter (fun j => j < i) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hj, hlt⟩
  · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩

private lemma eraseSign_leibniz_left {r : ℕ} {S T : Finset (Fin r)} {i : Fin r}
    (hST : Disjoint S T) (hi : i ∈ S) :
    koszulSign S T * eraseSign S i = eraseSign (S ∪ T) i * koszulSign (S.erase i) T := by
  unfold koszulSign eraseSign
  rw [← pow_add, ← pow_add]
  have h1 : invCount S T = invCount (S.erase i) T + (T.filter fun b => b < i).card := by
    have hSeq : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
    conv_lhs => rw [hSeq]
    rw [show insert i (S.erase i) = {i} ∪ S.erase i by ext x; simp,
      invCount_union_left (by simp), invCount_singleton_left, add_comm]
  have h2 : ((S ∪ T).filter fun j => j < i).card =
      (S.filter fun j => j < i).card + (T.filter fun j => j < i).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
  exact neg_one_pow_eq_of_mod_two (by omega)

private lemma eraseSign_leibniz_right {r : ℕ} {S T : Finset (Fin r)} {i : Fin r}
    (hST : Disjoint S T) (hi : i ∈ T) :
    koszulSign S T * eraseSign T i * (-1 : ℤ) ^ S.card =
      eraseSign (S ∪ T) i * koszulSign S (T.erase i) := by
  unfold koszulSign eraseSign
  rw [← pow_add, ← pow_add, ← pow_add]
  have hiS : i ∉ S := fun h => Finset.disjoint_left.mp hST h hi
  have h1 : invCount S T = invCount S (T.erase i) + (S.filter fun a => i < a).card := by
    have hTeq : T = insert i (T.erase i) := (Finset.insert_erase hi).symm
    conv_lhs => rw [hTeq]
    rw [show insert i (T.erase i) = {i} ∪ T.erase i by ext x; simp,
      invCount_union_right (by simp), invCount_singleton_right, add_comm]
  have h2 : ((S ∪ T).filter fun j => j < i).card =
      (S.filter fun j => j < i).card + (T.filter fun j => j < i).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
  have h3 : (S.filter fun a => a < i).card + (S.filter fun a => i < a).card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        have hne : a ≠ i := fun h => hiS (h ▸ ha)
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact ⟨ha, h⟩
        · right; exact ⟨ha, h⟩
    · rw [Finset.disjoint_left]
      intro a h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  exact neg_one_pow_eq_of_mod_two (by omega)

/-! ### Part 1: CDGA axioms and `H^0` -/

private lemma kMul_eq {r : ℕ} {R : Type} [CommRing R] (a b : Koszul r R) (U : Finset (Fin r)) :
    kMul a b U = ∑ S ∈ U.powerset, (koszulSign S (U \ S) : R) * a S * b (U \ S) := by
  unfold kMul
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [if_pos disjoint_sdiff_self_right]

private lemma kMul_assoc {r : ℕ} {R : Type} [CommRing R] (a b c : Koszul r R) :
    kMul (kMul a b) c = kMul a (kMul b c) := by
  ext U
  rw [kMul_eq, kMul_eq]
  simp_rw [kMul_eq, Finset.mul_sum, Finset.sum_mul]
  let idx : Finset (Finset (Fin r) × Finset (Fin r)) :=
    (U.powerset ×ˢ U.powerset).filter fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ U
  have hlhs : ∑ P ∈ U.powerset, ∑ S ∈ P.powerset,
      (koszulSign P (U \ P) : R) * ((koszulSign S (P \ S) : R) * a S * b (P \ S)) * c (U \ P) =
      ∑ p ∈ idx, (koszulSign (p.1 ∪ p.2) (U \ (p.1 ∪ p.2)) : R) *
        (koszulSign p.1 p.2 : R) * a p.1 * b p.2 * c (U \ (p.1 ∪ p.2)) := by
    rw [show (∑ P ∈ U.powerset, ∑ S ∈ P.powerset,
        (koszulSign P (U \ P) : R) * ((koszulSign S (P \ S) : R) * a S * b (P \ S)) * c (U \ P)) =
      ∑ x ∈ U.powerset.sigma (fun P => P.powerset),
        (koszulSign x.1 (U \ x.1) : R) * ((koszulSign x.2 (x.1 \ x.2) : R) * a x.2 * b (x.1 \ x.2)) * c (U \ x.1)
      from (Finset.sum_sigma (s := U.powerset) (t := fun P => P.powerset)
        (f := fun x => (koszulSign x.1 (U \ x.1) : R) * ((koszulSign x.2 (x.1 \ x.2) : R) * a x.2 * b (x.1 \ x.2)) * c (U \ x.1))).symm]
    refine Finset.sum_bij (fun x _ => (x.2, x.1 \ x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨P, S⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
      simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      refine ⟨⟨hx.2.trans hx.1, Finset.sdiff_subset.trans hx.1⟩, disjoint_sdiff_self_right, ?_⟩
      rw [Finset.union_sdiff_of_subset hx.2]; exact hx.1
    · rintro ⟨P₁, S₁⟩ h₁ ⟨P₂, S₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have hS : S₁ = S₂ := heq.1
      have hP : P₁ = P₂ := by
        rw [← Finset.union_sdiff_of_subset h₁.2, ← Finset.union_sdiff_of_subset h₂.2, heq.2, hS]
      subst hP; subst hS; rfl
    · rintro ⟨S, T⟩ hp
      simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      refine ⟨⟨S ∪ T, S⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨hp.2.2, Finset.subset_union_left⟩
      · simp [Finset.union_sdiff_cancel_left hp.2.1]
    · rintro ⟨P, S⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
      rw [Finset.union_sdiff_of_subset hx.2]; ring
  have hrhs : ∑ S ∈ U.powerset, ∑ T ∈ (U \ S).powerset,
      (koszulSign S (U \ S) : R) * a S * ((koszulSign T ((U \ S) \ T) : R) * b T * c ((U \ S) \ T)) =
      ∑ p ∈ idx, (koszulSign p.1 (p.2 ∪ (U \ (p.1 ∪ p.2))) : R) *
        (koszulSign p.2 (U \ (p.1 ∪ p.2)) : R) * a p.1 * b p.2 * c (U \ (p.1 ∪ p.2)) := by
    rw [show (∑ S ∈ U.powerset, ∑ T ∈ (U \ S).powerset,
        (koszulSign S (U \ S) : R) * a S * ((koszulSign T ((U \ S) \ T) : R) * b T * c ((U \ S) \ T))) =
      ∑ x ∈ U.powerset.sigma (fun S => (U \ S).powerset),
        (koszulSign x.1 (U \ x.1) : R) * a x.1 * ((koszulSign x.2 ((U \ x.1) \ x.2) : R) * b x.2 * c ((U \ x.1) \ x.2))
      from (Finset.sum_sigma (s := U.powerset) (t := fun S => (U \ S).powerset)
        (f := fun x => (koszulSign x.1 (U \ x.1) : R) * a x.1 * ((koszulSign x.2 ((U \ x.1) \ x.2) : R) * b x.2 * c ((U \ x.1) \ x.2)))).symm]
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨S, T⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.subset_sdiff] at hx
      simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2.symm, Finset.union_subset hx.1 hx.2.1⟩
    · rintro ⟨S₁, T₁⟩ _ ⟨S₂, T₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨S, T⟩ hp
      simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      refine ⟨⟨S, T⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.subset_sdiff]
      exact ⟨(Finset.subset_union_left.trans hp.2.2), Finset.subset_union_right.trans hp.2.2, hp.2.1.symm⟩
    · rintro ⟨S, T⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.subset_sdiff] at hx
      have hsdiff : (U \ S) \ T = U \ (S ∪ T) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      have hunion : T ∪ (U \ (S ∪ T)) = U \ S := by
        rw [← hsdiff, Finset.union_sdiff_of_subset (Finset.subset_sdiff.mpr ⟨hx.2.1, hx.2.2⟩)]
      rw [hsdiff, hunion]; ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun ⟨S, T⟩ hp => ?_
  simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
  have hTW : Disjoint T (U \ (S ∪ T)) :=
    Finset.disjoint_left.mpr fun x hxT hxW => (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right S hxT)
  have hsign := koszulSign_assoc hp.2.1 hTW
  have hsignR : ((koszulSign (S ∪ T) (U \ (S ∪ T)) : R) * (koszulSign S T : R)) =
      (koszulSign S (T ∪ (U \ (S ∪ T))) : R) * (koszulSign T (U \ (S ∪ T)) : R) := by
    have : (koszulSign S T * koszulSign (S ∪ T) (U \ (S ∪ T)) : ℤ) =
        koszulSign T (U \ (S ∪ T)) * koszulSign S (T ∪ (U \ (S ∪ T))) := hsign
    have := congrArg (Int.cast (R := R)) this
    simp only [Int.cast_mul] at this
    calc (koszulSign (S ∪ T) (U \ (S ∪ T)) : R) * (koszulSign S T : R)
        = (koszulSign S T : R) * (koszulSign (S ∪ T) (U \ (S ∪ T)) : R) := mul_comm _ _
      _ = (koszulSign T (U \ (S ∪ T)) : R) * (koszulSign S (T ∪ (U \ (S ∪ T))) : R) := this
      _ = (koszulSign S (T ∪ (U \ (S ∪ T))) : R) * (koszulSign T (U \ (S ∪ T)) : R) := mul_comm _ _
  calc (koszulSign (S ∪ T) (U \ (S ∪ T)) : R) * (koszulSign S T : R) * a S * b T * c (U \ (S ∪ T))
      = ((koszulSign (S ∪ T) (U \ (S ∪ T)) : R) * (koszulSign S T : R)) * (a S * b T * c (U \ (S ∪ T))) := by ring
    _ = ((koszulSign S (T ∪ (U \ (S ∪ T))) : R) * (koszulSign T (U \ (S ∪ T)) : R)) * (a S * b T * c (U \ (S ∪ T))) := by rw [hsignR]
    _ = (koszulSign S (T ∪ (U \ (S ∪ T))) : R) * (koszulSign T (U \ (S ∪ T)) : R) * a S * b T * c (U \ (S ∪ T)) := by ring

private lemma kMul_basis {r : ℕ} {R : Type} [CommRing R] (S T : Finset (Fin r)) (U : Finset (Fin r)) :
    kMul (kBasis S : Koszul r R) (kBasis T) U =
      if Disjoint S T ∧ U = S ∪ T then (koszulSign S T : R) else 0 := by
  rw [kMul_eq]
  by_cases hcond : Disjoint S T ∧ U = S ∪ T
  · rw [if_pos hcond]
    rcases hcond with ⟨hST, rfl⟩
    rw [Finset.sum_eq_single S]
    · simp [kBasis, Finset.union_sdiff_cancel_left hST]
    · intro A _ hAS; simp [kBasis, hAS]
    · intro h; exact (h (Finset.mem_powerset.mpr Finset.subset_union_left)).elim
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAS : A = S
    · subst hAS
      have hne : U \ A ≠ T := by
        intro heq; apply hcond
        refine ⟨by rw [← heq]; exact disjoint_sdiff_self_right, ?_⟩
        rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA)]
      simp [kBasis, hne]
    · simp [kBasis, hAS]

private lemma kDiff_apply_eq {r : ℕ} {R : Type} [CommRing R] (s : Fin r → R)
    (a : Koszul r R) (U : Finset (Fin r)) :
    kDiff s a U = ∑ i : Fin r,
      if i ∈ U then 0 else (eraseSign U i : R) * s i * a (insert i U) := by
  show ∑ i : Fin r, (if i ∈ U then 0 else (eraseSign (insert i U) i : R) * s i * a (insert i U)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · simp [eraseSign, eraseSign_insert_eq]

private lemma kDiff_sq {r : ℕ} {R : Type} [CommRing R] (s : Fin r → R) (a : Koszul r R) :
    kDiff s (kDiff s a) = 0 := by
  ext U
  simp only [Pi.zero_apply, kDiff_apply_eq]
  let P := Finset.univ.filter fun p : Fin r × Fin r => p.1 ∉ U ∧ p.2 ∉ U ∧ p.1 ≠ p.2
  have hsum : ∑ i : Fin r, (if i ∈ U then 0 else (eraseSign U i : R) * s i *
      ∑ j : Fin r, if j ∈ insert i U then 0 else (eraseSign (insert i U) j : R) * s j * a (insert j (insert i U))) =
      ∑ p ∈ P, (eraseSign U p.1 : R) * (eraseSign (insert p.1 U) p.2 : R) *
        s p.1 * s p.2 * a (insert p.2 (insert p.1 U)) := by
    have h1 : ∀ i : Fin r,
        (if i ∈ U then (0 : R) else (eraseSign U i : R) * s i *
          ∑ j : Fin r, if j ∈ insert i U then 0 else (eraseSign (insert i U) j : R) * s j * a (insert j (insert i U))) =
        ∑ j : Fin r, if i ∉ U ∧ j ∉ U ∧ i ≠ j then
          (eraseSign U i : R) * (eraseSign (insert i U) j : R) * s i * s j * a (insert j (insert i U)) else 0 := by
      intro i
      by_cases hi : i ∈ U
      · simp [hi]
      · rw [if_neg hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ U
        · simp [hi, hj]
        · by_cases hij : i = j
          · subst hij; simp [hi]
          · have : j ∉ insert i U := by simp [hj, Ne.symm hij]
            rw [if_neg this, if_pos ⟨hi, hj, hij⟩]; ring
    simp_rw [h1]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    simp only [P, Finset.sum_filter]
  rw [hsum]
  have hneg : ∀ p ∈ P,
      (eraseSign U p.1 : R) * (eraseSign (insert p.1 U) p.2 : R) *
        s p.1 * s p.2 * a (insert p.2 (insert p.1 U)) =
      -((eraseSign U p.2 : R) * (eraseSign (insert p.2 U) p.1 : R) *
        s p.2 * s p.1 * a (insert p.1 (insert p.2 U))) := by
    rintro ⟨i, j⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hins : insert j (insert i U) = insert i (insert j U) := Finset.insert_comm j i U
    rw [hins]
    have hsc : (eraseSign U i * eraseSign (insert i U) j : ℤ) =
        -(eraseSign U j * eraseSign (insert j U) i) := by
      unfold eraseSign
      rw [← pow_add, ← pow_add]
      rcases lt_or_gt_of_ne hp.2.2 with hlt | hgt
      · have hci : ((insert i U).filter fun k => k < j).card = (U.filter fun k => k < j).card + 1 := by
          rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem (by simp [hp.1])]
        have hcj : ((insert j U).filter fun k => k < i).card = (U.filter fun k => k < i).card := by
          rw [Finset.filter_insert, if_neg (not_lt_of_gt hlt)]
        rw [hci, hcj, show (U.filter fun k => k < i).card + ((U.filter fun k => k < j).card + 1) =
            ((U.filter fun k => k < j).card + (U.filter fun k => k < i).card) + 1 by omega, pow_succ]
        ring
      · have hci : ((insert i U).filter fun k => k < j).card = (U.filter fun k => k < j).card := by
          rw [Finset.filter_insert, if_neg (not_lt_of_gt hgt)]
        have hcj : ((insert j U).filter fun k => k < i).card = (U.filter fun k => k < i).card + 1 := by
          rw [Finset.filter_insert, if_pos hgt, Finset.card_insert_of_notMem (by simp [hp.2.1])]
        rw [hci, hcj, show (U.filter fun k => k < j).card + ((U.filter fun k => k < i).card + 1) =
            ((U.filter fun k => k < i).card + (U.filter fun k => k < j).card) + 1 by omega, pow_succ]
        ring
    have hscR : (eraseSign U i : R) * (eraseSign (insert i U) j : R) =
        -((eraseSign U j : R) * (eraseSign (insert j U) i : R)) := by
      have := congrArg (Int.cast (R := R)) hsc
      simpa only [Int.cast_mul, Int.cast_neg] using this
    rw [hscR]; ring
  let P_lt := P.filter fun p => p.1 < p.2
  let P_gt := P.filter fun p => p.2 < p.1
  have hpart : P = P_lt ∪ P_gt := by
    ext ⟨i, j⟩
    simp only [P_lt, P_gt, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj]
  have hswap : ∑ p ∈ P_gt, (eraseSign U p.1 : R) * (eraseSign (insert p.1 U) p.2 : R) *
        s p.1 * s p.2 * a (insert p.2 (insert p.1 U)) =
      ∑ p ∈ P_lt, (eraseSign U p.2 : R) * (eraseSign (insert p.2 U) p.1 : R) *
        s p.2 * s p.1 * a (insert p.1 (insert p.2 U)) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq; cases heq; rfl
    · rintro ⟨i, j⟩ hp
      simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(j, i), ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩, rfl⟩
    · intro p _; rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [hneg p (Finset.mem_filter.mp hp).1, neg_add_cancel]

private lemma kDiff_leibniz {r : ℕ} {R : Type} [CommRing R] (s : Fin r → R)
    {p q : ℕ} {a b : Koszul r R} (ha : IsHomogDeg p a) (hb : IsHomogDeg q b) :
    kDiff s (kMul a b) =
      kMul (kDiff s a) b + ((-1 : ℤ) ^ p : R) • kMul a (kDiff s b) := by
  ext U
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kDiff_apply_eq, kMul_eq]
  -- Expand LHS: sum over (i, S) with i ∉ U, S ⊆ insert i U
  -- Split into i ∈ S (gives kMul (kDiff s a) b U) and i ∉ S (gives (-1)^p * kMul a (kDiff s b) U)
  have hlhs : ∑ i : Fin r, (if i ∈ U then (0 : R) else (eraseSign U i : R) * s i *
      ∑ S ∈ (insert i U).powerset, (koszulSign S (insert i U \ S) : R) * a S * b (insert i U \ S)) =
      (∑ i : Fin r, if i ∈ U then 0 else ∑ S' ∈ U.powerset,
        if i ∈ S' then 0 else (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) *
          s i * a (insert i S') * b (U \ S')) +
      (∑ i : Fin r, if i ∈ U then 0 else ∑ S ∈ U.powerset,
        if i ∈ S then 0 else (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) *
          s i * a S * b (insert i (U \ S))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U
    · simp [hi]
    · simp only [hi, ↓reduceIte, Finset.mul_sum]
      let P1 := (insert i U).powerset.filter fun S => i ∈ S
      let P2 := (insert i U).powerset.filter fun S => i ∉ S
      have hpart : (insert i U).powerset = P1 ∪ P2 := by
        ext S; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
        by_cases h : i ∈ S <;> simp [h]
      have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun S h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · rw [show (∑ S' ∈ U.powerset, if i ∈ S' then (0 : R) else
            (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S')) =
            ∑ S' ∈ U.powerset, (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S') from
            Finset.sum_congr rfl fun S' hS' => if_neg (fun h => hi (Finset.mem_powerset.mp hS' h))]
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [P1, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          intro x hx
          rcases Finset.mem_insert.mp (hS.1 (Finset.mem_of_mem_erase hx)) with rfl | hxU
          · exact (Finset.ne_of_mem_erase hx rfl).elim
          · exact hxU
        · intro S₁ h₁ S₂ h₂ heq
          simp only [P1, Finset.mem_filter] at h₁ h₂
          rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq]
        · intro S' hS'
          have hiS' : i ∉ S' := fun h => hi (Finset.mem_powerset.mp hS' h)
          refine ⟨insert i S', ?_, Finset.erase_insert hiS'⟩
          simp only [P1, Finset.mem_filter, Finset.mem_powerset] at hS' ⊢
          exact ⟨Finset.insert_subset_insert i hS', Finset.mem_insert_self i S'⟩
        · intro S hS
          simp only [P1, Finset.mem_filter, Finset.mem_powerset] at hS
          have hiS' : i ∉ S.erase i := Finset.notMem_erase i S
          have hins : insert i (S.erase i) = S := Finset.insert_erase hS.2
          have hsdiff : insert i U \ S = U \ S.erase i := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            by_cases hx : x = i
            · subst hx; simp [hS.2, hi]
            · simp [hx]
          rw [hins, hsdiff]; ring
      · rw [show (∑ S ∈ U.powerset, if i ∈ S then (0 : R) else
            (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S))) =
            ∑ S ∈ U.powerset, (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S)) from
            Finset.sum_congr rfl fun S hS => if_neg (fun h => hi (Finset.mem_powerset.mp hS h))]
        refine Finset.sum_bij (fun S _ => S) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [P2, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          intro x hx
          rcases Finset.mem_insert.mp (hS.1 hx) with rfl | hxU
          · exact (hS.2 hx).elim
          · exact hxU
        · intro _ _ _ _ h; exact h
        · intro S hS
          have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
          refine ⟨S, ?_, rfl⟩
          simp only [P2, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact ⟨hS.trans (Finset.subset_insert i U), hiS⟩
        · intro S hS
          simp only [P2, Finset.mem_filter, Finset.mem_powerset] at hS
          have hsdiff : insert i U \ S = insert i (U \ S) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hx : x = i
            · subst hx; simp [hS.2, hi]
            · simp [hx]
          rw [hsdiff]; ring
  rw [hlhs]
  have hsplit_sum : ∀ (f : Fin r → R),
      ∑ i : Fin r, f i =
        (∑ i : Fin r, if i ∈ U then 0 else f i) +
        (∑ i : Fin r, if i ∈ U then f i else 0) := fun f => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hsum1 : ∑ x ∈ U.powerset,
      (koszulSign x (U \ x) : R) * (∑ i : Fin r, if i ∈ x then 0 else (eraseSign x i : R) * s i * a (insert i x)) * b (U \ x) =
      (∑ i : Fin r, if i ∈ U then 0 else ∑ S' ∈ U.powerset,
        if i ∈ S' then 0 else (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S')) +
      (∑ i : Fin r, if i ∈ U then ∑ S' ∈ U.powerset,
        if i ∈ S' then 0 else (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S') else 0) := by
    have hre : ∑ x ∈ U.powerset,
        (koszulSign x (U \ x) : R) * (∑ i : Fin r, if i ∈ x then 0 else (eraseSign x i : R) * s i * a (insert i x)) * b (U \ x) =
        ∑ i : Fin r, ∑ S' ∈ U.powerset,
          if i ∈ S' then 0 else (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hre, hsplit_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiU : i ∈ U
    · simp [hiU]
    · simp only [hiU, ↓reduceIte]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      have hiS' : i ∉ S' := fun h => hiU (Finset.mem_powerset.mp hS' h)
      simp only [hiS', ↓reduceIte]
      have hsign := eraseSign_leibniz_left (S := insert i S') (T := U \ S')
        (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rcases Finset.mem_insert.mp hx1 with rfl | hxS'
          · exact hiU (Finset.mem_sdiff.mp hx2).1
          · exact (Finset.mem_sdiff.mp hx2).2 hxS')
        (Finset.mem_insert_self i S')
      rw [Finset.erase_insert hiS',
        show insert i S' ∪ (U \ S') = insert i U by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
          by_cases hxi : x = i
          · subst hxi; simp
          · simp only [hxi, false_or]
            by_cases hxS' : x ∈ S'
            · simp [hxS', Finset.mem_powerset.mp hS' hxS']
            · simp [hxS']] at hsign
      have hsignR : (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) =
          (koszulSign S' (U \ S') : R) * (eraseSign S' i : R) := by
        have hcast := congrArg (Int.cast (R := R)) hsign
        simp only [Int.cast_mul] at hcast
        have heq1 : (eraseSign (insert i S') i : R) = (eraseSign S' i : R) := by
          simp [eraseSign, eraseSign_insert_eq]
        have heq2 : (eraseSign (insert i U) i : R) = (eraseSign U i : R) := by
          simp [eraseSign, eraseSign_insert_eq]
        rw [heq1, heq2] at hcast
        have hsq1 : (eraseSign S' i : R) * (eraseSign S' i : R) = 1 := by
          have : eraseSign S' i * eraseSign S' i = 1 := by unfold eraseSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast (R := R)) this
        have hsq2 : (eraseSign U i : R) * (eraseSign U i : R) = 1 := by
          have : eraseSign U i * eraseSign U i = 1 := by unfold eraseSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast (R := R)) this
        calc (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R)
            = (eraseSign U i : R) * ((koszulSign (insert i S') (U \ S') : R) * ((eraseSign S' i : R) * (eraseSign S' i : R))) := by
                rw [hsq1, mul_one]
          _ = (eraseSign U i : R) * (((koszulSign (insert i S') (U \ S') : R) * (eraseSign S' i : R)) * (eraseSign S' i : R)) := by
                rw [mul_assoc]
          _ = (eraseSign U i : R) * (((eraseSign U i : R) * (koszulSign S' (U \ S') : R)) * (eraseSign S' i : R)) := by
                rw [hcast]
          _ = ((eraseSign U i : R) * (eraseSign U i : R)) * ((koszulSign S' (U \ S') : R) * (eraseSign S' i : R)) := by
                ring
          _ = (koszulSign S' (U \ S') : R) * (eraseSign S' i : R) := by rw [hsq2, one_mul]
      calc (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S')
          = ((koszulSign S' (U \ S') : R) * (eraseSign S' i : R)) * (s i * a (insert i S') * b (U \ S')) := by ring
        _ = ((eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R)) * (s i * a (insert i S') * b (U \ S')) := by rw [hsignR]
        _ = (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S') := by ring
  have hsum2 : ((-1 : ℤ) ^ p : R) * ∑ x ∈ U.powerset,
      (koszulSign x (U \ x) : R) * a x * (∑ i : Fin r, if i ∈ U \ x then 0 else (eraseSign (U \ x) i : R) * s i * b (insert i (U \ x))) =
      (∑ i : Fin r, if i ∈ U then 0 else ∑ S ∈ U.powerset,
        if i ∈ S then 0 else (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S))) +
      (∑ i : Fin r, if i ∈ U then ∑ S ∈ U.powerset,
        if i ∈ S then ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S)))) else 0 else 0) := by
    have hre : ((-1 : ℤ) ^ p : R) * ∑ x ∈ U.powerset,
        (koszulSign x (U \ x) : R) * a x * (∑ i : Fin r, if i ∈ U \ x then 0 else (eraseSign (U \ x) i : R) * s i * b (insert i (U \ x))) =
        ∑ i : Fin r, ∑ S ∈ U.powerset,
          if i ∈ U \ S then 0 else ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S)))) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hre, hsplit_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiU : i ∈ U
      · simp [hiU]
      · simp only [hiU, ↓reduceIte]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hiS : i ∉ S := fun h => hiU (Finset.mem_powerset.mp hS h)
        have hius : i ∉ U \ S := fun h => hiU (Finset.mem_sdiff.mp h).1
        simp only [hiS, hius, ↓reduceIte]
        by_cases hcard : S.card = p
        · have hdisj : Disjoint S (insert i (U \ S)) := Finset.disjoint_left.mpr fun x hxS hxT => by
            rcases Finset.mem_insert.mp hxT with rfl | hxd
            · exact hiS hxS
            · exact (Finset.mem_sdiff.mp hxd).2 hxS
          have hsign := eraseSign_leibniz_right hdisj (Finset.mem_insert_self i (U \ S))
          rw [Finset.erase_insert hius,
            show S ∪ insert i (U \ S) = insert i U by
              ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
              by_cases hxi : x = i
              · subst hxi; simp
              · simp only [hxi, false_or]
                by_cases hxS : x ∈ S
                · simp [hxS, Finset.mem_powerset.mp hS hxS]
                · simp [hxS]] at hsign
          rw [hcard] at hsign
          have hsignR : (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) =
              ((-1 : ℤ) ^ p : R) * (koszulSign S (U \ S) : R) * (eraseSign (U \ S) i : R) := by
            have hcast := congrArg (Int.cast (R := R)) hsign
            simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcast
            have heq1 : (eraseSign (insert i U) i : R) = (eraseSign U i : R) := by
              simp [eraseSign, eraseSign_insert_eq]
            have heq2 : (eraseSign (insert i (U \ S)) i : R) = (eraseSign (U \ S) i : R) := by
              simp [eraseSign, eraseSign_insert_eq]
            rw [heq1, heq2] at hcast
            have hsq1 : (eraseSign U i : R) * (eraseSign U i : R) = 1 := by
              have : eraseSign U i * eraseSign U i = 1 := by unfold eraseSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
              simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast (R := R)) this
            have hsq2 : (eraseSign (U \ S) i : R) * (eraseSign (U \ S) i : R) = 1 := by
              have : eraseSign (U \ S) i * eraseSign (U \ S) i = 1 := by unfold eraseSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
              simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast (R := R)) this
            have hsq3 : ((-1 : ℤ) ^ p : R) * ((-1 : ℤ) ^ p : R) = 1 := by
              have : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
              simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using congrArg (Int.cast (R := R)) this
            let A : R := (eraseSign U i : R)
            let B : R := (koszulSign S (insert i (U \ S)) : R)
            let C : R := (eraseSign (U \ S) i : R)
            let D : R := ((-1 : ℤ) ^ p : R)
            let E : R := (koszulSign S (U \ S) : R)
            change A * B = D * E * C
            have hcast' : B * C * D = A * E := by
              dsimp only [A, B, C, D, E]
              rw [Int.cast_neg, Int.cast_one]
              exact hcast
            have hAA : A * A = 1 := hsq1
            have hCC : C * C = 1 := hsq2
            have hDD : D * D = 1 := hsq3
            calc A * B = A * B * (C * C) * (D * D) := by rw [hCC, hDD, mul_one, mul_one]
              _ = A * (B * C * D) * (C * D) := by ring
              _ = A * (A * E) * (C * D) := by rw [hcast']
              _ = (A * A) * (D * E * C) := by ring
              _ = D * E * C := by rw [hAA, one_mul]
          calc ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S))))
              = (((-1 : ℤ) ^ p : R) * (koszulSign S (U \ S) : R) * (eraseSign (U \ S) i : R)) * (s i * a S * b (insert i (U \ S))) := by ring
            _ = ((eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R)) * (s i * a S * b (insert i (U \ S))) := by rw [hsignR]
            _ = (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S)) := by ring
        · simp [ha S hcard]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiU : i ∈ U
      · simp only [hiU, ↓reduceIte]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hiS : i ∈ S
        · have : i ∉ U \ S := fun h => (Finset.mem_sdiff.mp h).2 hiS
          simp [hiS, this]
        · have : i ∈ U \ S := Finset.mem_sdiff.mpr ⟨hiU, hiS⟩
          simp [hiS, this]
      · simp [hiU]
  have hcancel : (∑ i : Fin r, if i ∈ U then ∑ S' ∈ U.powerset,
        if i ∈ S' then 0 else (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S') else 0) +
      (∑ i : Fin r, if i ∈ U then ∑ S ∈ U.powerset,
        if i ∈ S then ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S)))) else 0 else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiU : i ∈ U
    · simp only [hiU, ↓reduceIte]
      have hsub1 : (∑ S' ∈ U.powerset, if i ∈ S' then (0 : R) else
            (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S')) =
          ∑ S ∈ U.powerset.filter (fun S => i ∈ S),
            (koszulSign (S.erase i) (U \ S.erase i) : R) * ((eraseSign (S.erase i) i : R) * s i * a S) * b (U \ S.erase i) := by
        have hrewrite : (∑ S' ∈ U.powerset, if i ∈ S' then (0 : R) else
              (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S')) =
            ∑ S' ∈ U.powerset, if i ∉ S' then
              (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S') else 0 :=
          Finset.sum_congr rfl fun S' _ => by by_cases h : i ∈ S' <;> simp [h]
        rw [hrewrite, ← Finset.sum_filter (p := fun S' => i ∉ S') (s := U.powerset)]
        refine Finset.sum_bij (fun S' _ => insert i S') ?_ ?_ ?_ ?_
        · intro S' hS'
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS' ⊢
          exact ⟨Finset.insert_subset hiU hS'.1, Finset.mem_insert_self i S'⟩
        · intro S₁ h₁ S₂ h₂ heq
          simp only [Finset.mem_filter] at h₁ h₂
          have := congrArg (fun T => T.erase i) heq
          simpa [Finset.erase_insert h₁.2, Finset.erase_insert h₂.2] using this
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          refine ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i S).trans hS.1), Finset.notMem_erase i S⟩, Finset.insert_erase hS.2⟩
        · intro S' hS'
          simp only [Finset.mem_filter] at hS'
          simp [Finset.erase_insert hS'.2]
      have hsub2 : (∑ S ∈ U.powerset, if i ∈ S then
            ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S)))) else 0) =
          ∑ S ∈ U.powerset.filter (fun S => i ∈ S),
            ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S)))) := by
        rw [← Finset.sum_filter]
      rw [hsub1, hsub2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      by_cases hcard : S.card = p
      · have hins_eq : insert i (U \ S) = U \ S.erase i := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
          by_cases hxi : x = i
          · subst hxi; simp [hiU]
          · simp [hxi]
        have hdisj : Disjoint S (U \ S) := disjoint_sdiff_self_right
        have h1 := eraseSign_leibniz_left hdisj hS.2
        have h2 := eraseSign_leibniz_right (S := S.erase i) (T := U \ S.erase i)
          disjoint_sdiff_self_right (Finset.mem_sdiff.mpr ⟨hiU, Finset.notMem_erase i S⟩)
        rw [Finset.union_sdiff_of_subset hS.1] at h1
        rw [Finset.union_sdiff_of_subset ((Finset.erase_subset i S).trans hS.1),
          show (U \ S.erase i).erase i = U \ S by
            ext x; simp only [Finset.mem_erase, Finset.mem_sdiff]
            by_cases hxi : x = i
            · subst hxi; simp [hS.2]
            · simp [hxi]] at h2
        have he1 : (eraseSign S i : R) = (eraseSign (S.erase i) i : R) := by
          have : S = insert i (S.erase i) := (Finset.insert_erase hS.2).symm
          conv_lhs => rw [this]
          simp [eraseSign, eraseSign_insert_eq]
        have he2 : (eraseSign (U \ S.erase i) i : R) = (eraseSign (U \ S) i : R) := by
          rw [← hins_eq]; simp [eraseSign, eraseSign_insert_eq]
        have hcard' : (S.erase i).card + 1 = p := by
          rw [Finset.card_erase_of_mem hS.2, hcard]
          have : 0 < S.card := Finset.card_pos.mpr ⟨i, hS.2⟩; omega
        have hpow : ((-1 : ℤ) ^ (S.erase i).card : R) = -((-1 : ℤ) ^ p : R) := by
          rw [← hcard', pow_succ]; simp
        have hsqS : (eraseSign (S.erase i) i : R) * (eraseSign (S.erase i) i : R) = 1 := by
          have : eraseSign (S.erase i) i * eraseSign (S.erase i) i = 1 := by unfold eraseSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast (R := R)) this
        have hsqT : (eraseSign (U \ S) i : R) * (eraseSign (U \ S) i : R) = 1 := by
          have : eraseSign (U \ S) i * eraseSign (U \ S) i = 1 := by unfold eraseSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast (R := R)) this
        have hsum_sign : (koszulSign (S.erase i) (U \ S.erase i) : R) * (eraseSign (S.erase i) i : R) +
            ((-1 : ℤ) ^ p : R) * (koszulSign S (U \ S) : R) * (eraseSign (U \ S) i : R) = 0 := by
          have hc1 := congrArg (Int.cast (R := R)) h1
          have hc2 := congrArg (Int.cast (R := R)) h2
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hc1 hc2
          rw [he1] at hc1; rw [he2] at hc2
          have hpow' : ((-1 : R) ^ (S.erase i).card) = -(((-1 : ℤ) : R) ^ p) := by
            simpa only [Int.cast_neg, Int.cast_one] using hpow
          rw [hpow'] at hc2
          have hEq : (koszulSign (S.erase i) (U \ S.erase i) : R) * (eraseSign (U \ S) i : R) * (-((-1 : ℤ) ^ p : R)) =
              (koszulSign S (U \ S) : R) * (eraseSign (S.erase i) i : R) := hc2.trans hc1.symm
          have hpowsq : ((-1 : ℤ) ^ p : R) * ((-1 : ℤ) ^ p : R) = 1 := by
            have : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
            simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using congrArg (Int.cast (R := R)) this
          let K1 : R := (koszulSign (S.erase i) (U \ S.erase i) : R)
          let K2 : R := (koszulSign S (U \ S) : R)
          let ES : R := (eraseSign (S.erase i) i : R)
          let ET : R := (eraseSign (U \ S) i : R)
          let D : R := ((-1 : ℤ) ^ p : R)
          change K1 * ES + D * K2 * ET = 0
          have hEq' : K1 * ET * (-D) = K2 * ES := hEq
          have hES : ES * ES = 1 := hsqS
          have hET : ET * ET = 1 := hsqT
          have hDD : D * D = 1 := hpowsq
          calc K1 * ES + D * K2 * ET
              = K1 * ES * (D * D) * (ET * ET) + D * (K2 * (ES * ES)) * ET := by
                  rw [hDD, hET, hES, mul_one, mul_one, mul_one]
            _ = (-D * ET * ES) * (K1 * ET * (-D) - K2 * ES) := by ring
            _ = 0 := by rw [hEq', sub_self, mul_zero]
        rw [hins_eq]
        calc (koszulSign (S.erase i) (U \ S.erase i) : R) * ((eraseSign (S.erase i) i : R) * s i * a S) * b (U \ S.erase i) +
              ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (U \ S.erase i)))
            = ((koszulSign (S.erase i) (U \ S.erase i) : R) * (eraseSign (S.erase i) i : R) +
                ((-1 : ℤ) ^ p : R) * (koszulSign S (U \ S) : R) * (eraseSign (U \ S) i : R)) * (s i * a S * b (U \ S.erase i)) := by ring
          _ = 0 := by rw [hsum_sign, zero_mul]
      · simp [ha S hcard]
    · simp [hiU]
  rw [hsum1, hsum2]
  calc (∑ i : Fin r, if i ∈ U then 0 else ∑ S' ∈ U.powerset,
          if i ∈ S' then 0 else (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S')) +
        (∑ i : Fin r, if i ∈ U then 0 else ∑ S ∈ U.powerset,
          if i ∈ S then 0 else (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S)))
      = ((∑ i : Fin r, if i ∈ U then 0 else ∑ S' ∈ U.powerset,
            if i ∈ S' then 0 else (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S')) +
          (∑ i : Fin r, if i ∈ U then 0 else ∑ S ∈ U.powerset,
            if i ∈ S then 0 else (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S)))) + 0 := by ring
    _ = ((∑ i : Fin r, if i ∈ U then 0 else ∑ S' ∈ U.powerset,
            if i ∈ S' then 0 else (eraseSign U i : R) * (koszulSign (insert i S') (U \ S') : R) * s i * a (insert i S') * b (U \ S')) +
          (∑ i : Fin r, if i ∈ U then 0 else ∑ S ∈ U.powerset,
            if i ∈ S then 0 else (eraseSign U i : R) * (koszulSign S (insert i (U \ S)) : R) * s i * a S * b (insert i (U \ S)))) +
        ((∑ i : Fin r, if i ∈ U then ∑ S' ∈ U.powerset,
            if i ∈ S' then 0 else (koszulSign S' (U \ S') : R) * ((eraseSign S' i : R) * s i * a (insert i S')) * b (U \ S') else 0) +
          (∑ i : Fin r, if i ∈ U then ∑ S ∈ U.powerset,
            if i ∈ S then ((-1 : ℤ) ^ p : R) * ((koszulSign S (U \ S) : R) * a S * ((eraseSign (U \ S) i : R) * s i * b (insert i (U \ S)))) else 0 else 0)) := by rw [hcancel]
    _ = _ := by ring

private lemma part1 (r : ℕ) (R : Type) [CommRing R] (s : Fin r → R) :
    (∀ a b c : Koszul r R, kMul (kMul a b) c = kMul a (kMul b c)) ∧
    (∀ a : Koszul r R, kMul kOne a = a ∧ kMul a kOne = a) ∧
    (∀ S T : Finset (Fin r),
      kMul (kBasis S : Koszul r R) (kBasis T) =
        ((-1 : ℤ) ^ (S.card * T.card) : R) • kMul (kBasis T : Koszul r R) (kBasis S)) ∧
    (∀ i : Fin r, kMul (kBasis {i} : Koszul r R) (kBasis {i}) = 0) ∧
    (∀ (k : ℕ) (a : Koszul r R), IsHomogDeg (k + 1) a → IsHomogDeg k (kDiff s a)) ∧
    (∀ a : Koszul r R, kDiff s (kDiff s a) = 0) ∧
    (∀ (p q : ℕ) (a b : Koszul r R), IsHomogDeg p a → IsHomogDeg q b →
      kDiff s (kMul a b) =
        kMul (kDiff s a) b + ((-1 : ℤ) ^ p : R) • kMul a (kDiff s b)) ∧
    (∀ a : Koszul r R,
      (∃ b : Koszul r R, IsHomogDeg 1 b ∧ kDiff s b = a) ↔
        a ∅ ∈ Ideal.span (Set.range s) ∧ IsHomogDeg 0 a) := by
  refine ⟨kMul_assoc, ?_, ?_, ?_, ?_, kDiff_sq s, fun _ _ _ _ ha hb => kDiff_leibniz s ha hb, ?_⟩
  · intro a
    constructor
    · ext U; rw [kMul_eq, Finset.sum_eq_single ∅]
      · simp [kOne, koszulSign, invCount_empty_left]
      · intro S _ hS; simp [kOne, hS]
      · intro h; exact (h (Finset.empty_mem_powerset U)).elim
    · ext U; rw [kMul_eq, Finset.sum_eq_single U]
      · simp [kOne, koszulSign, invCount_empty_right]
      · intro S hS hSU
        have hne : U \ S ≠ ∅ := by
          intro h0
          exact hSU (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) (Finset.sdiff_eq_empty_iff_subset.mp h0))
        simp [kOne, hne]
      · intro h; exact (h (Finset.mem_powerset_self U)).elim
  · intro S T; ext U
    simp only [Pi.smul_apply, smul_eq_mul, kMul_basis]
    by_cases hcond : Disjoint S T ∧ U = S ∪ T
    · have hcond' : Disjoint T S ∧ U = T ∪ S := ⟨hcond.1.symm, by rw [hcond.2, Finset.union_comm]⟩
      rw [if_pos hcond, if_pos hcond']
      have := congrArg (Int.cast (R := R)) (koszulSign_comm hcond.1)
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using this
    · have hcond' : ¬ (Disjoint T S ∧ U = T ∪ S) := fun h => hcond ⟨h.1.symm, by rw [h.2, Finset.union_comm]⟩
      rw [if_neg hcond, if_neg hcond', mul_zero]
  · intro i; ext U; rw [kMul_basis, if_neg (fun h => by simp at h)]; rfl
  · intro k a ha U hU
    rw [kDiff_apply_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · rfl
    · have hcard : (insert i U).card ≠ k + 1 := by
        rw [Finset.card_insert_of_notMem hi]; omega
      rw [ha (insert i U) hcard, mul_zero]
  · intro a
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [kDiff_apply_eq]
        refine Ideal.sum_mem _ fun i _ => ?_
        simp only [Finset.notMem_empty, ↓reduceIte, eraseSign, Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one, one_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · intro U hU
        rw [kDiff_apply_eq]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · rfl
        · have hcard : (insert i U).card ≠ 1 := by
            rw [Finset.card_insert_of_notMem hi]; omega
          rw [hb (insert i U) hcard, mul_zero]
    · rintro ⟨hmem, ha0⟩
      rw [Ideal.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      let b : Koszul r R := fun U =>
        if h : U.card = 1 then
          ∑ i : Fin r, if U = {i} then c i else 0
        else 0
      refine ⟨b, fun U hU => dif_neg hU, ?_⟩
      ext U
      by_cases hU : U = ∅
      · subst hU
        rw [kDiff_apply_eq, ← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.notMem_empty, ↓reduceIte, eraseSign, Finset.filter_empty,
          Finset.card_empty, pow_zero, Int.cast_one, one_mul, b,
          show (insert i ∅ : Finset (Fin r)) = {i} from rfl,
          Finset.card_singleton, ↓reduceDIte]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hj; simp [hj.symm]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · have hcard : U.card ≠ 0 := fun h0 => hU (Finset.card_eq_zero.mp h0)
        rw [ha0 U hcard, kDiff_apply_eq]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · rfl
        · have hne1 : (insert i U).card ≠ 1 := by
            rw [Finset.card_insert_of_notMem hi]; omega
          simp [b, hne1]

/-! ### Part 2: Regular-sequence acyclicity by mapping-cone induction -/

private def split0 {r : ℕ} {R : Type} (a : Koszul (r + 1) R) : Koszul r R :=
  fun U => a (U.image Fin.castSucc)

private def split1 {r : ℕ} {R : Type} (a : Koszul (r + 1) R) : Koszul r R :=
  fun U => a (insert (Fin.last r) (U.image Fin.castSucc))

private def joinKoszul {r : ℕ} {R : Type} (a0 a1 : Koszul r R) : Koszul (r + 1) R :=
  fun U =>
    if Fin.last r ∈ U then
      a1 (Finset.univ.filter fun i : Fin r => Fin.castSucc i ∈ U)
    else
      a0 (Finset.univ.filter fun i : Fin r => Fin.castSucc i ∈ U)

private lemma split0_join {r : ℕ} {R : Type} (a0 a1 : Koszul r R) :
    split0 (joinKoszul a0 a1) = a0 := by
  ext U
  unfold split0 joinKoszul
  have hnot : Fin.last r ∉ U.image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ h; exact (Fin.castSucc_lt_last i).ne h
  rw [if_neg hnot]
  congr 1; ext i; simp [Finset.mem_filter, Finset.mem_image, Fin.castSucc_inj]

private lemma split1_join {r : ℕ} {R : Type} (a0 a1 : Koszul r R) :
    split1 (joinKoszul a0 a1) = a1 := by
  ext U
  unfold split1 joinKoszul
  rw [if_pos (Finset.mem_insert_self _ _)]
  congr 1; ext i; simp [Finset.mem_filter, Finset.mem_image, Fin.castSucc_inj, (Fin.castSucc_lt_last i).ne]

private lemma join_split {r : ℕ} {R : Type} (a : Koszul (r + 1) R) :
    joinKoszul (split0 a) (split1 a) = a := by
  ext U
  unfold joinKoszul split0 split1
  by_cases hmem : Fin.last r ∈ U
  · rw [if_pos hmem]; congr 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hmem
      · exact hi
    · intro hx
      by_cases hxl : x = Fin.last r
      · left; exact hxl
      · right
        have hlt : x.val < r := by
          have := x.isLt; have : x.val ≠ r := fun h => hxl (Fin.ext h); omega
        exact ⟨⟨x.val, hlt⟩, hx, rfl⟩
  · rw [if_neg hmem]; congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiU, rfl⟩; exact hiU
    · intro hx
      have hlt : x.val < r := by
        have := x.isLt; have : x.val ≠ r := fun h => hmem (Fin.ext (show x.val = (Fin.last r).val from h) ▸ hx); omega
      exact ⟨⟨x.val, hlt⟩, hx, rfl⟩

private lemma eraseSign_image_castSucc {r : ℕ} (U : Finset (Fin r)) (i : Fin r) :
    eraseSign (U.image Fin.castSucc) (Fin.castSucc i) = eraseSign U i := by
  unfold eraseSign; congr 1
  refine Finset.card_bij (fun x hx => ⟨x.val, lt_of_lt_of_le (show x.val < i.val from (Finset.mem_filter.mp hx).2) (Nat.le_of_lt i.isLt)⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    rcases hx.1 with ⟨j, hjU, rfl⟩
    exact ⟨hjU, hx.2⟩
  · intro x₁ _ x₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨Fin.castSucc j, by simp [hj.1, hj.2], rfl⟩

private lemma eraseSign_insert_last {r : ℕ} (U : Finset (Fin r)) :
    eraseSign (U.image Fin.castSucc) (Fin.last r) = (-1 : ℤ) ^ U.card := by
  unfold eraseSign; congr 1
  have : ((U.image Fin.castSucc).filter fun j => j < Fin.last r) = U.image Fin.castSucc := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Fin.castSucc_lt_last i
  rw [this, Finset.card_image_of_injective _ (Fin.castSucc_injective r)]

private lemma eraseSign_insert_last_cast {r : ℕ} (U : Finset (Fin r)) (i : Fin r) :
    eraseSign (insert (Fin.last r) (U.image Fin.castSucc)) (Fin.castSucc i) = eraseSign U i := by
  unfold eraseSign
  rw [Finset.filter_insert, if_neg (not_lt_of_gt (Fin.castSucc_lt_last i))]
  exact eraseSign_image_castSucc U i

private lemma split0_kDiff {r : ℕ} {R : Type} [CommRing R] (s : Fin (r + 1) → R)
    (a : Koszul (r + 1) R) (k : ℕ) (ha : IsHomogDeg (k + 1) a) :
    split0 (kDiff s a) =
      kDiff (s ∘ Fin.castSucc) (split0 a) +
        ((-1 : ℤ) ^ k : R) • (s (Fin.last r) • split1 a) := by
  ext U
  simp only [split0, split1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kDiff_apply_eq]
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin r,
      (if Fin.castSucc i ∈ U.image Fin.castSucc then (0 : R)
        else (eraseSign (U.image Fin.castSucc) (Fin.castSucc i) : R) * s (Fin.castSucc i) *
          a (insert (Fin.castSucc i) (U.image Fin.castSucc))) =
      if i ∈ U then 0 else (eraseSign U i : R) * (s ∘ Fin.castSucc) i * a ((insert i U).image Fin.castSucc) := by
    intro i
    by_cases hi : i ∈ U
    · have : Fin.castSucc i ∈ U.image Fin.castSucc := Finset.mem_image_of_mem _ hi
      simp [hi, this]
    · have hnot : Fin.castSucc i ∉ U.image Fin.castSucc := fun h => by
        rcases Finset.mem_image.mp h with ⟨j, hjU, heq⟩
        exact hi ((Fin.castSucc_injective r heq) ▸ hjU)
      rw [if_neg hnot, if_neg hi, eraseSign_image_castSucc, Finset.image_insert]; rfl
  simp_rw [hcast]
  congr 1
  have hnot_last : Fin.last r ∉ U.image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ h; exact (Fin.castSucc_lt_last i).ne h
  rw [if_neg hnot_last, eraseSign_insert_last]
  by_cases hcard : U.card = k
  · rw [hcard]; push_cast; ring
  · have hne : (insert (Fin.last r) (U.image Fin.castSucc)).card ≠ k + 1 := by
      rw [Finset.card_insert_of_notMem hnot_last,
        Finset.card_image_of_injective _ (Fin.castSucc_injective r)]
      omega
    rw [ha _ hne]; ring

private lemma split1_kDiff {r : ℕ} {R : Type} [CommRing R] (s : Fin (r + 1) → R)
    (a : Koszul (r + 1) R) :
    split1 (kDiff s a) = kDiff (s ∘ Fin.castSucc) (split1 a) := by
  ext U
  simp only [split1, kDiff_apply_eq]
  rw [Fin.sum_univ_castSucc, if_pos (Finset.mem_insert_self _ _), add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U
  · have : Fin.castSucc i ∈ insert (Fin.last r) (U.image Fin.castSucc) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
    simp [hi, this]
  · have hnot : Fin.castSucc i ∉ insert (Fin.last r) (U.image Fin.castSucc) := by
      rintro h
      rcases Finset.mem_insert.mp h with heq | hmem
      · exact (Fin.castSucc_lt_last i).ne heq
      · rcases Finset.mem_image.mp hmem with ⟨j, hjU, heq⟩
        exact hi ((Fin.castSucc_injective r heq) ▸ hjU)
    rw [if_neg hnot, if_neg hi, eraseSign_insert_last_cast, Finset.insert_comm, Finset.image_insert]
    rfl

private lemma regSeq_exact :
    ∀ (r : ℕ) (R : Type) [CommRing R] (s : Fin r → R),
      IsRegSeq s → ∀ k : ℕ, 1 ≤ k → IsExactAt s k := by
  intro r
  induction r with
  | zero =>
    intro R _ s _ k hk a ha _
    refine ⟨0, fun _ _ => rfl, ?_⟩
    ext U; simp only [map_zero, Pi.zero_apply]
    have h0 : U.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim U ∅)
    exact (ha U (by omega)).symm
  | succ r ih =>
    intro R _ s hreg k hk a ha hd
    let s' : Fin r → R := s ∘ Fin.castSucc
    have hreg' : IsRegSeq s' := by
      intro i x hx
      have hset : { y : R | ∃ j : Fin r, j < i ∧ y = s' j } =
          { y : R | ∃ j : Fin (r + 1), j < Fin.castSucc i ∧ y = s j } := by
        ext y; constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.castSucc j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j.val, lt_trans hj i.isLt⟩, hj, rfl⟩
      rw [hset] at hx ⊢
      exact hreg (Fin.castSucc i) x hx
    have ha0_hom : IsHomogDeg k (split0 a) := fun U hU => by
      apply ha
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective r)]; exact hU
    have ha1_hom : IsHomogDeg (k - 1) (split1 a) := fun U hU => by
      apply ha
      have hnot : Fin.last r ∉ U.image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro i _ h; exact (Fin.castSucc_lt_last i).ne h
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (Fin.castSucc_injective r)]
      omega
    have hd1 : kDiff s' (split1 a) = 0 := by
      rw [← split1_kDiff s a, hd]; rfl
    have hd0 : kDiff s' (split0 a) + ((-1 : ℤ) ^ (k - 1) : R) • (s (Fin.last r) • split1 a) = 0 := by
      have ha' : IsHomogDeg ((k - 1) + 1) a := by rwa [Nat.sub_add_cancel hk]
      rw [← split0_kDiff s a (k - 1) ha', hd]; rfl
    have hex_b1 : ∃ b1 : Koszul r R, IsHomogDeg k b1 ∧ kDiff s' b1 = split1 a := by
      by_cases hk1 : k = 1
      · subst hk1
        have hmem_span : s (Fin.last r) * split1 a ∅ ∈ Ideal.span (Set.range s') := by
          have heq := congrFun hd0 ∅
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Nat.sub_self, pow_zero,
            Int.cast_one, one_mul] at heq
          have hseq : s (Fin.last r) * split1 a ∅ = -(kDiff s' (split0 a) ∅) :=
            eq_neg_of_add_eq_zero_right heq
          rw [hseq]
          apply Submodule.neg_mem
          rw [kDiff_apply_eq]
          refine Ideal.sum_mem _ fun i _ => ?_
          simp only [Finset.notMem_empty, ↓reduceIte, eraseSign, Finset.filter_empty,
            Finset.card_empty, pow_zero, Int.cast_one, one_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have hset : Set.range s' = { y : R | ∃ j : Fin (r + 1), j < Fin.last r ∧ y = s j } := by
          ext y; constructor
          · rintro ⟨i, rfl⟩; exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.val, hj⟩, rfl⟩
        have hx_mem : split1 a ∅ ∈ Ideal.span (Set.range s') := by
          rw [hset] at hmem_span ⊢
          exact hreg (Fin.last r) (split1 a ∅) hmem_span
        exact ((part1 r R s').2.2.2.2.2.2.2 (split1 a)).mpr ⟨hx_mem, ha1_hom⟩
      · have hge : 1 ≤ k - 1 := by omega
        obtain ⟨b1, hb1_hom, hb1_eq⟩ := ih R s' hreg' (k - 1) hge (split1 a) ha1_hom hd1
        exact ⟨b1, by rwa [Nat.sub_add_cancel hk] at hb1_hom, hb1_eq⟩
    obtain ⟨b1, hb1_hom, hb1_eq⟩ := hex_b1
    let c0 : Koszul r R := split0 a - ((-1 : ℤ) ^ k : R) • (s (Fin.last r) • b1)
    have hc0_hom : IsHomogDeg k c0 := fun U hU => by
      simp only [c0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha0_hom U hU, hb1_hom U hU,
        mul_zero, sub_self]
    have hc0_d : kDiff s' c0 = 0 := by
      simp only [c0, map_sub, map_smul, hb1_eq]
      have hpow : ((-1 : ℤ) ^ k : R) = -((-1 : ℤ) ^ (k - 1) : R) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        simp [mul_neg, mul_one]
      rw [hpow, neg_smul, sub_neg_eq_add]
      exact hd0
    obtain ⟨b0, hb0_hom, hb0_eq⟩ := ih R s' hreg' k hk c0 hc0_hom hc0_d
    let b := joinKoszul b0 b1
    have hb_hom : IsHomogDeg (k + 1) b := fun U hU => by
      unfold b joinKoszul
      split_ifs with hmem
      · apply hb1_hom
        have h1 : (U.erase (Fin.last r)).card = U.card - 1 := Finset.card_erase_of_mem hmem
        have h2 : (Finset.univ.filter fun i : Fin r => i.castSucc ∈ U).card = (U.erase (Fin.last r)).card := by
          refine Finset.card_bij (fun i _ => Fin.castSucc i)
            (fun i hi => Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => Fin.castSucc_injective r h) (fun x hx => ?_)
          have hne : x ≠ Fin.last r := (Finset.mem_erase.mp hx).1
          have hlt : x.val < r := by have := x.isLt; have : x.val ≠ r := fun h => hne (Fin.ext h); omega
          exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hx).2⟩, rfl⟩
        rw [h2]; have := Finset.card_pos.mpr ⟨Fin.last r, hmem⟩; omega
      · apply hb0_hom
        have h2 : (Finset.univ.filter fun i : Fin r => i.castSucc ∈ U).card = U.card := by
          refine Finset.card_bij (fun i _ => Fin.castSucc i)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.castSucc_injective r h) (fun x hx => ?_)
          have hlt : x.val < r := by have := x.isLt; have : x.val ≠ r := fun h => hmem (Fin.ext (show x.val = (Fin.last r).val from h) ▸ hx); omega
          exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [h2]; omega
    refine ⟨b, hb_hom, ?_⟩
    rw [← join_split (kDiff s b), ← join_split a]
    have h0 : split0 (kDiff s b) = split0 a := by
      rw [split0_kDiff s b k hb_hom, split0_join, split1_join, hb0_eq]
      simp [c0]
    have h1 : split1 (kDiff s b) = split1 a := by
      rw [split1_kDiff s b, split1_join, hb1_eq]
    rw [h0, h1]

/-! ### Part 3: Split extension `K(s, 0) -> K(s)` and non-acyclicity -/

private lemma part3 (r t : ℕ) (R : Type) [CommRing R] (s : Fin r → R) :
    Function.Surjective (extProj (r := r) (t := t) (R := R)) ∧
    (∀ a b : Koszul (r + t) R, extProj (kMul a b) = kMul (extProj a) (extProj b)) ∧
    extProj (r := r) (t := t) (R := R) kOne = kOne ∧
    (∀ a : Koszul (r + t) R, extProj (kDiff (extSection s) a) = kDiff s (extProj a)) ∧
    (IsRegSeq s → 1 ≤ t → Ideal.span (Set.range s) ≠ ⊤ →
      ¬ IsExactAt (extSection (t := t) s) 1) := by
  let emb : Fin r → Fin (r + t) := fun i => ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (Fin.mk.inj h)
  have hemb_lt : ∀ i j : Fin r, emb i < emb j ↔ i < j := fun _ _ => Iff.rfl
  have hinv_emb : ∀ S T : Finset (Fin r),
      invCount (S.image emb) (T.image emb) = invCount S T := by
    intro S T; unfold invCount
    refine Finset.card_bij (fun p _ => (⟨p.1.val, by
        rcases Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).1 with ⟨i, _, hi⟩
        exact hi ▸ i.isLt⟩, ⟨p.2.val, by
        rcases Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).2 with ⟨j, _, hj⟩
        exact hj ▸ j.isLt⟩)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
      rcases hp.1.1 with ⟨i, hiS, rfl⟩
      rcases hp.1.2 with ⟨j, hjT, rfl⟩
      exact ⟨⟨hiS, hjT⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(emb i, emb j), by simp [Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2, (hemb_lt j i).mpr hp.2], rfl⟩
  have herase_emb : ∀ (U : Finset (Fin r)) (i : Fin r),
      eraseSign (U.image emb) (emb i) = eraseSign U i := by
    intro U i; unfold eraseSign; congr 1
    refine Finset.card_bij (fun x hx => ⟨x.val, lt_trans (show x.val < i.val from (Finset.mem_filter.mp hx).2) i.isLt⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
      rcases hx.1 with ⟨j, hjU, rfl⟩
      exact ⟨hjU, hx.2⟩
    · intro x₁ _ x₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro j hj
      simp only [Finset.mem_filter] at hj
      exact ⟨emb j, by simp [Finset.mem_image_of_mem _ hj.1, (hemb_lt j i).mpr hj.2], rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Surjective
    intro b
    let a : Koszul (r + t) R := fun U =>
      if ∀ x ∈ U, x.val < r then b (Finset.univ.filter fun i : Fin r => emb i ∈ U) else 0
    refine ⟨a, ?_⟩
    ext U
    show a (U.image emb) = b U
    have hall : ∀ x ∈ U.image emb, x.val < r := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact i.isLt
    change (if ∀ x ∈ U.image emb, x.val < r then b (Finset.univ.filter fun i : Fin r => emb i ∈ U.image emb) else 0) = b U
    rw [if_pos hall]
    refine congrArg b ?_
    ext i; simp [Finset.mem_filter, Finset.mem_image, hemb_inj.eq_iff]
  · -- Multiplicative
    intro a b; ext U
    show kMul a b (U.image emb) = kMul (extProj a) (extProj b) U
    rw [kMul_eq, kMul_eq]
    refine Finset.sum_bij (fun S' _ => Finset.univ.filter fun i : Fin r => emb i ∈ S') ?_ ?_ ?_ ?_
    · intro S' hS'
      simp only [Finset.mem_powerset] at hS' ⊢
      intro i hi
      rcases Finset.mem_image.mp (hS' (Finset.mem_filter.mp hi).2) with ⟨j, hjU, heq⟩
      exact (hemb_inj heq) ▸ hjU
    · intro S₁ h₁ S₂ h₂ heq
      simp only [Finset.mem_powerset] at h₁ h₂
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp (h₁ hx) with ⟨i, _, rfl⟩
        have : i ∈ Finset.univ.filter (fun i : Fin r => emb i ∈ S₂) := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
        exact (Finset.mem_filter.mp this).2
      · intro hx
        rcases Finset.mem_image.mp (h₂ hx) with ⟨i, _, rfl⟩
        have : i ∈ Finset.univ.filter (fun i : Fin r => emb i ∈ S₁) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
        exact (Finset.mem_filter.mp this).2
    · intro S hS
      refine ⟨S.image emb, Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hS)), ?_⟩
      ext i; simp [Finset.mem_filter, Finset.mem_image, hemb_inj.eq_iff]
    · intro S' hS'
      let P' := Finset.univ.filter fun i : Fin r => emb i ∈ S'
      have himg : P'.image emb = S' := by
        ext x; simp only [P', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          rcases Finset.mem_image.mp (Finset.mem_powerset.mp hS' hx) with ⟨i, _, rfl⟩
          exact ⟨i, hx, rfl⟩
      have hsdiff : (U \ P').image emb = U.image emb \ S' := by
        ext x; simp only [P', Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨hiU, hiS'⟩, rfl⟩; exact ⟨⟨i, hiU, rfl⟩, hiS'⟩
        · rintro ⟨⟨i, hiU, rfl⟩, hiS'⟩; exact ⟨i, ⟨hiU, hiS'⟩, rfl⟩
      show (koszulSign S' (U.image emb \ S') : R) * a S' * b (U.image emb \ S') =
        (koszulSign P' (U \ P') : R) * a (P'.image emb) * b ((U \ P').image emb)
      rw [himg, hsdiff]
      congr 2; congr 1
      unfold koszulSign
      have := hinv_emb P' (U \ P')
      rw [himg, hsdiff] at this
      rw [this]
  · -- Unital
    ext U; show kOne (U.image emb) = kOne U
    simp [kOne, Finset.image_eq_empty]
  · -- Commutes with differential
    intro a; ext U
    show kDiff (extSection s) a (U.image emb) = kDiff s (extProj a) U
    rw [kDiff_apply_eq, kDiff_apply_eq]
    have hsplit : ∀ f : Fin (r + t) → R,
        (∀ i : Fin (r + t), r ≤ i.val → f i = 0) →
        ∑ i : Fin (r + t), f i = ∑ j : Fin r, f (emb j) := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      · intro i _ hi
        apply hf i
        by_contra hlt
        push Not at hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [hsplit]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hmem_iff : emb j ∈ U.image emb ↔ j ∈ U := by
        constructor
        · intro h; rcases Finset.mem_image.mp h with ⟨k, hk, heq⟩; exact hemb_inj heq ▸ hk
        · intro h; exact Finset.mem_image_of_mem _ h
      by_cases hj : j ∈ U
      · simp [hj, hmem_iff.mpr hj]
      · rw [if_neg (fun h => hj (hmem_iff.mp h)), if_neg hj, herase_emb,
          show extSection s (emb j) = s j from dif_pos j.isLt]
        change _ * a (insert (emb j) (U.image emb)) = _ * a ((insert j U).image emb)
        rw [Finset.image_insert]
    · intro i hi
      have hs0 : extSection s i = 0 := dif_neg (not_lt_of_ge hi)
      simp [hs0]
  · -- Non-acyclicity at degree -1 when t ≥ 1 and I ≠ ⊤
    intro _ ht hne hexact
    let lastIdx : Fin (r + t) := ⟨r, by omega⟩
    let a : Koszul (r + t) R := kBasis {lastIdx}
    have ha_hom : IsHomogDeg 1 a := fun U hU => by
      show (if U = {lastIdx} then (1 : R) else 0) = 0
      rw [if_neg (fun heq => hU (by simp [heq]))]
    have ha_d : kDiff (extSection s) a = 0 := by
      ext U; simp only [Pi.zero_apply, kDiff_apply_eq]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi
      · rfl
      · by_cases hi_last : i = lastIdx
        · subst hi_last
          have hs0 : extSection s lastIdx = 0 := dif_neg (by simp [lastIdx])
          simp [hs0]
        · have hne_set : insert i U ≠ {lastIdx} := fun heq =>
            hi_last (Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_self i U))
          simp [a, kBasis, hne_set]
    obtain ⟨b, _, hb_eq⟩ := hexact a ha_hom ha_d
    have h1 : (1 : R) ∈ Ideal.span (Set.range s) := by
      have hev := congrFun hb_eq {lastIdx}
      have ha1 : a {lastIdx} = 1 := by simp [a, kBasis]
      rw [ha1, kDiff_apply_eq] at hev
      rw [← hev]
      refine Ideal.sum_mem _ fun i _ => ?_
      split_ifs with hi
      · exact Ideal.zero_mem _
      · by_cases hlt : i.val < r
        · have hs_mem : extSection s i ∈ Ideal.span (Set.range s) := by
            rw [show extSection s i = s ⟨i.val, hlt⟩ from dif_pos hlt]
            exact Ideal.subset_span ⟨⟨i.val, hlt⟩, rfl⟩
          rw [mul_assoc, mul_comm (extSection s i)]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hs_mem)
        · have hs0 : extSection s i = 0 := dif_neg hlt
          simp [hs0]
    exact hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-! ### Part 4: Concrete regular sequence `(X_0, X_1)` in `k[X_0, X_1]` -/

private lemma part4 (k : Type) [Field k] :
    let R := MvPolynomial (Fin 2) k
    let s : Fin 2 → R := ![MvPolynomial.X 0, MvPolynomial.X 1]
    IsRegSeq s ∧
    (∀ d : ℕ, 1 ≤ d → IsExactAt s d) ∧
    ¬ IsExactAt (extSection (t := 1) s) 1 := by
  intro R s
  have hreg : IsRegSeq s := by
    intro i x hx
    fin_cases i
    · dsimp only at hx ⊢
      have hbot : Ideal.span { y : R | ∃ j : Fin 2, j < ⟨0, by omega⟩ ∧ y = s j } = ⊥ := by
        have hempty : { y : R | ∃ j : Fin 2, j < ⟨0, by omega⟩ ∧ y = s j } = ∅ := by
          ext y; simp
        rw [hempty, Ideal.span_empty]
      rw [hbot, Ideal.mem_bot] at hx ⊢
      have hX0 : (MvPolynomial.X 0 : R) ≠ 0 := MvPolynomial.X_ne_zero 0
      exact (mul_eq_zero.mp hx).resolve_left hX0
    · dsimp only at hx ⊢
      have hspan : Ideal.span { y : R | ∃ j : Fin 2, j < ⟨1, by omega⟩ ∧ y = s j } =
          Ideal.span {MvPolynomial.X 0} := by
        congr 1; ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have : j = 0 := Fin.ext (by omega)
          subst this; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [hspan, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨q, hq⟩ := hx
      have heval_zero : ∀ p : R,
          MvPolynomial.eval₂ (algebraMap k (Polynomial k)) (fun j : Fin 2 => if j = 0 then (0 : Polynomial k) else Polynomial.X) p = 0 →
          ∃ r : R, p = MvPolynomial.X 0 * r := by
        intro p hp
        have hsupp0 : ∀ m ∈ p.support, 0 < m 0 := by
          intro m hm
          by_contra h0
          have hm0 : m 0 = 0 := by omega
          have hcoef : (MvPolynomial.eval₂ (algebraMap k (Polynomial k))
              (fun j : Fin 2 => if j = 0 then (0 : Polynomial k) else Polynomial.X) p).coeff (m 1) = 0 := by
            simpa using congrArg (fun f : Polynomial k => f.coeff (m 1)) hp
          rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff] at hcoef
          rw [Finset.sum_eq_single m] at hcoef
          · simp only [Fin.prod_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
              hm0, pow_zero, one_mul, Polynomial.algebraMap_eq] at hcoef
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at hcoef
            exact (MvPolynomial.mem_support_iff.mp hm) hcoef
          · intro m' hm' hne
            by_cases hm'0 : m' 0 = 0
            · simp only [Fin.prod_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
                hm'0, pow_zero, one_mul, Polynomial.algebraMap_eq]
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
              · exact mul_zero _
              · intro h1; apply hne; refine Finsupp.ext fun j => ?_; fin_cases j <;> simp [hm0, hm'0, h1]
            · simp [Fin.prod_univ_two, hm'0]
          · intro h; exact (h hm).elim
        refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single 0 1) (p.coeff m), ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [show (MvPolynomial.X 0 : R) = MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl,
          MvPolynomial.monomial_mul, one_mul]
        have hm_eq : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single (0 : Fin 2) 1) = m := by
          refine Finsupp.ext fun j => ?_; fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Finsupp.coe_add, Finsupp.coe_tsub,
              Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
            have := hsupp0 m hm; omega
          · simp only [Fin.mk_one, Fin.isValue, Finsupp.coe_add, Finsupp.coe_tsub,
              Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
              Nat.sub_zero, zero_add]
        rw [hm_eq]
      let ev := MvPolynomial.eval₂Hom (algebraMap k (Polynomial k))
        (fun j : Fin 2 => if j = 0 then (0 : Polynomial k) else Polynomial.X)
      have hpx : ev (MvPolynomial.X 1 * x) = ev (MvPolynomial.X 0 * q) := congrArg ev hq
      simp only [map_mul, ev, MvPolynomial.eval₂Hom_X', ↓reduceIte, zero_mul,
        show (1 : Fin 2) ≠ 0 by decide] at hpx
      have hx0 : ev x = 0 := (mul_eq_zero.mp hpx).resolve_left Polynomial.X_ne_zero
      exact heval_zero x (by simpa [ev] using hx0)
  have hne_top : Ideal.span (Set.range s) ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Ideal.span (Set.range s) := htop ▸ Submodule.mem_top
    have hker : Ideal.span (Set.range s) ≤ RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · change MvPolynomial.eval (fun _ : Fin 2 => (0 : k)) (MvPolynomial.X 0) = 0
        exact MvPolynomial.eval_X 0
      · change MvPolynomial.eval (fun _ : Fin 2 => (0 : k)) (MvPolynomial.X 1) = 0
        exact MvPolynomial.eval_X 1
    have := hker h1
    simp at this
  exact ⟨hreg, regSeq_exact 2 R s hreg, (part3 2 1 R s).2.2.2.2 hreg (le_refl 1) hne_top⟩

end OMAMo315924Proof

theorem OMA.solution : type_of% @OMA.S_mo_315924.main :=
  ⟨OMAMo315924Proof.part1,
   OMAMo315924Proof.regSeq_exact,
   OMAMo315924Proof.part3,
   OMAMo315924Proof.part4⟩
