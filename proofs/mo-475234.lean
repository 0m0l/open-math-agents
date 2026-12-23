import OMAStatements.S_mo_475234
import Mathlib

/-! MathOverflow 475234: facets of cyclic polytopes (Gale evenness count). -/

namespace OMA.P475234

open Finset OMA.S_mo_475234

open Finset

def g (e : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n+1, 0 => if 0 = e then g e n 0 else 0
  | n+1, d+1 => g e n d + if (d+1) % 2 = e then g e n (d+1) else 0

noncomputable def Gc (e : ℕ) (A : Finset ℝ) (d : ℕ) : ℕ :=
  ((A.powersetCard d).filter
    (fun Z => ∀ s ∈ A, s ∉ Z → (Z.filter (fun y => s < y)).card % 2 = e)).card

lemma Gc_empty (e d : ℕ) : Gc e ∅ d = g e 0 d := by
  cases d with
  | zero => simp [Gc, g]
  | succ d => simp [Gc, g]

lemma Gc_insert_zero (e : ℕ) (a : ℝ) (A : Finset ℝ) :
    Gc e (insert a A) 0 = if 0 = e then Gc e A 0 else 0 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [Gc, filter_singleton]
  · have : (0 = e) = False := by simp; omega
    simp [Gc, this]

lemma Gc_insert (e : ℕ) (a : ℝ) (A : Finset ℝ) (ha : ∀ x ∈ A, a < x) (d : ℕ) :
    Gc e (insert a A) (d+1) = Gc e A d + if (d+1) % 2 = e then Gc e A (d+1) else 0 := by
  have haA : a ∉ A := fun h => lt_irrefl a (ha a h)
  unfold Gc
  rw [powersetCard_succ_insert haA, filter_union, card_union_of_disjoint]
  · rw [filter_image, card_image_of_injOn, add_comm]
    · congr 1
      · congr 1
        apply filter_congr
        intro Z hZ
        rw [mem_powersetCard] at hZ
        constructor
        · intro hc s hs hsZ
          have := hc s (mem_insert_of_mem hs) (by
            rw [mem_insert]; rintro (rfl | h)
            · exact lt_irrefl _ (ha _ hs)
            · exact hsZ h)
          rwa [filter_insert, if_neg (not_lt.2 (ha s hs).le)] at this
        · intro hc s hs hsZ
          rw [mem_insert, not_or] at hsZ
          rw [mem_insert] at hs
          rcases hs with rfl | hs
          · exact absurd rfl hsZ.1
          · rw [filter_insert, if_neg (not_lt.2 (ha s hs).le)]
            exact hc s hs hsZ.2
      · split_ifs with h
        · congr 1
          apply filter_congr
          intro Z hZ
          rw [mem_powersetCard] at hZ
          constructor
          · intro hc s hs hsZ
            exact hc s (mem_insert_of_mem hs) hsZ
          · intro hc s hs hsZ
            rw [mem_insert] at hs
            rcases hs with rfl | hs
            · rw [filter_true_of_mem (fun y hy => ha y (hZ.1 hy)), hZ.2]
              exact h
            · exact hc s hs hsZ
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro Z hZ hc
          rw [mem_powersetCard] at hZ
          apply h
          have := hc a (mem_insert_self _ _) (fun haZ => haA (hZ.1 haZ))
          rwa [filter_true_of_mem (fun y hy => ha y (hZ.1 hy)), hZ.2] at this
    · intro Z1 hZ1 Z2 hZ2 h12
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hZ1 hZ2
      have h1 : a ∉ Z1 := fun h => haA (hZ1.1.1 h)
      have h2 : a ∉ Z2 := fun h => haA (hZ2.1.1 h)
      have := congrArg (fun Z => Z.erase a) h12
      simpa [erase_insert h1, erase_insert h2] using this
  · apply disjoint_filter_filter
    rw [disjoint_left]
    intro Z hZ hZ'
    rw [mem_image] at hZ'
    obtain ⟨W, -, rfl⟩ := hZ'
    rw [mem_powersetCard] at hZ
    exact haA (hZ.1 (mem_insert_self _ _))

lemma Gc_eq (e : ℕ) (A : Finset ℝ) : ∀ d, Gc e A d = g e A.card d := by
  induction A using Finset.induction_on_min with
  | empty => intro d; simpa using Gc_empty e d
  | insert a A ha ih =>
    have haA : a ∉ A := fun h => lt_irrefl a (ha a h)
    intro d
    rw [card_insert_of_notMem haA]
    cases d with
    | zero => rw [Gc_insert_zero, g, ih]
    | succ d => rw [Gc_insert e a A ha, g, ih, ih]

lemma g0_closed (n : ℕ) : ∀ m, g 0 n (2*m) = (n-m).choose m ∧
    g 0 n (2*m+1) = if n = 0 then 0 else (n-1-m).choose m := by
  induction n with
  | zero => intro m; cases m <;> simp [g]
  | succ n ih =>
    intro m
    constructor
    · cases m with
      | zero => simp [g, (ih 0).1]
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by ring, g, (ih m).2,
          show (2*m+1+1) % 2 = 0 by omega, if_pos rfl, show 2*m+1+1 = 2*(m+1) by ring, (ih (m+1)).1]
        rcases Nat.lt_or_ge m n with h | h
        · obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - m - 1, by omega⟩
          rw [if_neg (by omega), show m + 1 + k + 1 - (m + 1) = k + 1 by omega,
            show m + 1 + k - 1 - m = k by omega, show m + 1 + k - (m + 1) = k by omega,
            Nat.choose_succ_succ]
        · rw [show n + 1 - (m + 1) = 0 by omega, show n - (m+1) = 0 by omega]
          split_ifs with h0
          · simp
          · rw [show n - 1 - m = 0 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < m by omega)]
    · rw [g, (ih m).1, if_neg (by omega), if_neg (by omega)]
      simp only [add_zero]
      congr 1

lemma g1_closed (n : ℕ) : g 1 n 0 = (if n = 0 then 1 else 0) ∧ ∀ m,
    g 1 n (2*m+1) = (if n = 0 then 0 else (n-1-m).choose m) ∧
    g 1 n (2*m+2) = if n ≤ 1 then 0 else (n-m-2).choose m := by
  induction n with
  | zero => refine ⟨by simp [g], fun m => ?_⟩; simp [g]
  | succ n ih =>
    refine ⟨by simp [g], fun m => ⟨?_, ?_⟩⟩
    · rw [g, show (2*m+1) % 2 = 1 by omega, if_pos rfl, if_neg (by omega)]
      cases m with
      | zero =>
        rw [(ih.2 0).1, ih.1]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [if_neg (by omega), if_neg (by omega)]; simp
      | succ m =>
        rw [(ih.2 (m+1)).1, show 2*(m+1) = 2*m+2 by ring, (ih.2 m).2]
        rcases Nat.lt_or_ge (m+1) n with h | h
        · obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 + k := ⟨n - m - 2, by omega⟩
          rw [if_neg (by omega), if_neg (by omega), show m + 2 + k + 1 - 1 - (m + 1) = k + 1 by omega,
            show m + 2 + k - m - 2 = k by omega, show m + 2 + k - 1 - (m + 1) = k by omega,
            Nat.choose_succ_succ]
        · rw [show n + 1 - 1 - (m + 1) = 0 by omega]
          simp only [Nat.choose_eq_zero_of_lt (show 0 < m + 1 by omega)]
          split_ifs with h1 h2 h2
          · rfl
          · rw [show n - 1 - (m+1) = 0 by omega]; simp
          · rw [show n - m - 2 = 0 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < m by omega)]
          · rw [show n - m - 2 = 0 by omega, show n - 1 - (m+1) = 0 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < m by omega)]
    · rw [show 2*m+2 = (2*m+1)+1 by ring, g, (ih.2 m).1, show (2*m+1+1) % 2 = 0 by omega]
      simp only [show ¬ ((0:ℕ) = 1) by omega, if_false, add_zero]
      split_ifs with h1 h2 h2 <;> first | rfl | omega | (congr 1; omega)


lemma prod_sign (s : ℝ) (Z : Finset ℝ) (hs : s ∉ Z) :
    (0 < ∏ z ∈ Z, (s - z) ∧ (Z.filter (fun y => s < y)).card % 2 = 0) ∨
    (∏ z ∈ Z, (s - z) < 0 ∧ (Z.filter (fun y => s < y)).card % 2 = 1) := by
  induction Z using Finset.induction_on with
  | empty => left; simp
  | insert a Z haZ ih =>
    have hsa : s ≠ a := fun h => hs (h ▸ mem_insert_self _ _)
    have hsZ : s ∉ Z := fun h => hs (mem_insert_of_mem h)
    rw [prod_insert haZ, filter_insert]
    rcases lt_or_gt_of_ne hsa with h | h
    · rw [if_pos h, card_insert_of_notMem (fun hm => haZ (mem_filter.1 hm).1)]
      rcases ih hsZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨mul_neg_of_neg_of_pos (by linarith) h1, by omega⟩
      · left; exact ⟨mul_pos_of_neg_of_neg (by linarith) h1, by omega⟩
    · rw [if_neg (not_lt.2 h.le)]
      rcases ih hsZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨mul_pos (by linarith) h1, h2⟩
      · right; exact ⟨mul_neg_of_pos_of_neg (by linarith) h1, h2⟩

abbrev GoodSign (A Z : Finset ℝ) : Prop :=
  (∀ s ∈ A, s ∉ Z → 0 < ∏ z ∈ Z, (s - z)) ∨ (∀ s ∈ A, s ∉ Z → ∏ z ∈ Z, (s - z) < 0)

lemma count_total (A : Finset ℝ) (d : ℕ) (hd : 1 ≤ d) (hA : d + 1 ≤ A.card) :
    ((A.powersetCard d).filter (fun Z => GoodSign A Z)).card =
      if Even d then (A.card - d / 2).choose (d / 2) + (A.card - d / 2 - 1).choose (d / 2 - 1)
      else 2 * (A.card - d / 2 - 1).choose (d / 2) := by
  classical
  have h1 : (A.powersetCard d).filter (fun Z => GoodSign A Z) =
      (A.powersetCard d).filter
        (fun Z => ∀ s ∈ A, s ∉ Z → (Z.filter (fun y => s < y)).card % 2 = 0) ∪
      (A.powersetCard d).filter
        (fun Z => ∀ s ∈ A, s ∉ Z → (Z.filter (fun y => s < y)).card % 2 = 1) := by
    rw [← filter_or]
    apply filter_congr
    intro Z _
    unfold GoodSign
    apply or_congr
    · apply forall₂_congr; intro s hs; apply imp_congr_right; intro hsZ
      rcases prod_sign s Z hsZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · constructor
        · intro h; linarith
        · intro h; omega
    · apply forall₂_congr; intro s hs; apply imp_congr_right; intro hsZ
      rcases prod_sign s Z hsZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · intro h; linarith
        · intro h; omega
      · simp [h1, h2]
  rw [h1, card_union_of_disjoint]
  · have e0 := Gc_eq 0 A d
    have e1 := Gc_eq 1 A d
    unfold Gc at e0 e1
    rw [e0, e1]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' d
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [if_pos (by exact ⟨m+1, by ring⟩), (g0_closed _ _).1,
        show 2 * (m+1) = 2*m+2 by ring, ((g1_closed _).2 m).2, if_neg (by omega),
        show (2 * m + 2) / 2 = m + 1 by omega]
      congr 2
    · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩), (g0_closed _ _).2,
        ((g1_closed _).2 m).1, if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
      rw [show A.card - 1 - m = A.card - m - 1 by omega]
      ring
  · rw [disjoint_left]
    intro Z hZ0 hZ1
    rw [mem_filter, mem_powersetCard] at hZ0 hZ1
    obtain ⟨s, hs, hsZ⟩ := exists_mem_notMem_of_card_lt_card
      (show Z.card < A.card by rw [hZ0.1.2]; omega)
    have := hZ0.2 s hs hsZ
    have := hZ1.2 s hs hsZ
    omega

open Polynomial

section geometry

variable {d : ℕ}

noncomputable def L (d : ℕ) (p : ℝ[X]) (x : Fin d → ℝ) : ℝ :=
  p.coeff 0 + ∑ k : Fin d, p.coeff (k.val + 1) * x k

lemma L_moment (p : ℝ[X]) (hp : p.natDegree ≤ d) (s : ℝ) :
    L d p (momentCurve d s) = p.eval s := by
  rw [eval_eq_sum_range' (n := d+1) (by omega), Finset.sum_range_succ']
  simp only [L, momentCurve]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff (i+1) * s^(i+1)) d]
  simp only [pow_zero, mul_one]
  ring

lemma L_C_mul (a : ℝ) (p : ℝ[X]) (x : Fin d → ℝ) : L d (C a * p) x = a * L d p x := by
  simp only [L, coeff_C_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def M (Z : Finset ℝ) : ℝ[X] := ∏ z ∈ Z, (X - C z)

lemma M_eval (Z : Finset ℝ) (s : ℝ) : (M Z).eval s = ∏ z ∈ Z, (s - z) := by
  simp [M, eval_prod]

lemma M_natDegree (Z : Finset ℝ) : (M Z).natDegree = Z.card := by
  unfold M
  exact natDegree_finsetProd_X_sub_C_eq_card Z id

lemma M_monic (Z : Finset ℝ) : (M Z).Monic :=
  monic_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)

noncomputable def Φ (d : ℕ) (A Z : Finset ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ ↑(A.image (momentCurve d)) ∩ {x | L d (M Z) x = 0}

lemma key_vanish {ι : Type*} (s : Finset ι) (u : ι → ℝ) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 0)
    (hw2 : ∑ i ∈ s, w i • momentCurve d (u i) = 0) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∑ i ∈ s, w i * p.eval (u i) = 0 := by
  have h2 : ∀ k : Fin d, ∑ i ∈ s, w i * (momentCurve d (u i)) k = 0 := by
    intro k
    have := congrFun hw2 k
    simpa [Finset.sum_apply] using this
  simp_rw [← L_moment p hp]
  simp only [L, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∑ i ∈ s, w i * p.coeff 0 = 0 := by rw [← Finset.sum_mul, hw, zero_mul]
  rw [this, zero_add]
  apply Finset.sum_eq_zero
  intro k _
  simp_rw [mul_left_comm (w _), ← Finset.mul_sum, h2, mul_zero]

lemma affInd (Z : Finset ℝ) (hZ : Z.card ≤ d) :
    AffineIndependent ℝ (fun z : Z => momentCurve d (z : ℝ)) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hw2 e0 he0
  have hdeg : (∏ e ∈ s.erase e0, (X - C ((e : Z) : ℝ))).natDegree ≤ d := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    have h1 : s.card ≤ Z.card := by
      have := Finset.card_le_univ s
      simpa using this
    have h2 := Finset.card_erase_le (s := s) (a := e0)
    omega
  have := key_vanish s (fun z : Z => (z : ℝ)) w hw hw2 _ hdeg
  rw [Finset.sum_eq_single e0] at this
  · rw [eval_prod] at this
    simp only [eval_sub, eval_X, eval_C] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso
      rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨e, he, hz⟩ := h
      rw [mem_erase] at he
      exact he.1 (Subtype.ext (sub_eq_zero.1 hz)).symm
  · intro b hb hne
    rw [eval_prod, Finset.prod_eq_zero (i := b) (mem_erase.2 ⟨hne, hb⟩) (by simp), mul_zero]
  · intro h; exact absurd he0 h

lemma face_sub (A : Finset ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)), ℓ x ≤ c)
    (x : Fin d → ℝ) (hx : x ∈ convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)))
    (hxc : ℓ x = c) :
    x ∈ convexHull ℝ (↑((A.filter (fun s => ℓ (momentCurve d s) = c)).image (momentCurve d)) :
      Set (Fin d → ℝ)) := by
  classical
  rw [Finset.mem_convexHull'] at hx ⊢
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  have hB : ∀ y ∈ A.image (momentCurve d), ℓ y ≤ c :=
    fun y hy => hle y (subset_convexHull ℝ _ (by exact_mod_cast hy))
  have hsum : ∑ y ∈ A.image (momentCurve d), w y * (c - ℓ y) = 0 := by
    have : ℓ x = ∑ y ∈ A.image (momentCurve d), w y * ℓ y := by
      rw [← hwx, map_sum]; simp [map_smul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y hy => mul_nonneg (hw0 y hy) (sub_nonneg.2 (hB y hy)))).1 hsum
  have hsub : (A.filter (fun s => ℓ (momentCurve d s) = c)).image (momentCurve d) ⊆
      A.image (momentCurve d) := image_subset_image (filter_subset _ _)
  have hzero : ∀ y ∈ A.image (momentCurve d),
      y ∉ (A.filter (fun s => ℓ (momentCurve d s) = c)).image (momentCurve d) → w y = 0 := by
    intro y hy hy'
    rcases mul_eq_zero.1 (hz y hy) with h | h
    · exact h
    · exfalso
      apply hy'
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
      exact mem_image.2 ⟨s, mem_filter.2 ⟨hs, by linarith⟩, rfl⟩
  refine ⟨w, fun y hy => hw0 y (hsub hy), ?_, ?_⟩
  · rw [Finset.sum_subset hsub (fun y hy hy' => hzero y hy hy')]; exact hw1
  · rw [Finset.sum_subset hsub (fun y hy hy' => by rw [hzero y hy hy', zero_smul])]; exact hwx

noncomputable def Qp (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : ℝ[X] :=
  C (-c) + ∑ k : Fin d, C (ℓ (fun j => if k = j then 1 else 0)) * X ^ (k.val + 1)

lemma Qp_coeff0 (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : (Qp ℓ c).coeff 0 = -c := by
  simp [Qp, coeff_X_pow]

lemma Qp_coeff_succ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (k : Fin d) :
    (Qp ℓ c).coeff (k.val + 1) = ℓ (fun j => if k = j then 1 else 0) := by
  simp [Qp, coeff_X_pow, Fin.val_inj]

lemma Qp_natDegree (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : (Qp ℓ c).natDegree ≤ d := by
  unfold Qp
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_sum_le_of_forall_le _ _
    (fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega))

lemma Qp_L (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (x : Fin d → ℝ) : L d (Qp ℓ c) x = ℓ x - c := by
  simp only [L, Qp_coeff0, Qp_coeff_succ]
  rw [LinearMap.pi_apply_eq_sum_univ ℓ x]
  simp only [smul_eq_mul]
  rw [show ∑ k : Fin d, ℓ (fun j => if k = j then 1 else 0) * x k
      = ∑ k : Fin d, x k * ℓ (fun j => if k = j then 1 else 0) from
    Finset.sum_congr rfl (fun k _ => mul_comm _ _)]
  ring

lemma Qp_eval (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (s : ℝ) :
    (Qp ℓ c).eval s = ℓ (momentCurve d s) - c := by
  rw [← L_moment _ (Qp_natDegree ℓ c), Qp_L]

lemma Qp_ne_zero (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (hℓ : ℓ ≠ 0) : Qp ℓ c ≠ 0 := by
  intro h
  apply hℓ
  apply LinearMap.ext
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ ℓ x, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Qp_coeff_succ ℓ c i, h, coeff_zero, smul_zero]

lemma mem_hull (A : Finset ℝ) (s : ℝ) (hs : s ∈ A) :
    momentCurve d s ∈ convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)) :=
  subset_convexHull ℝ _ (by simp only [coe_image]; exact ⟨s, hs, rfl⟩)

lemma facet_forward (A : Finset ℝ) (hd : 1 ≤ d) (F : Set (Fin d → ℝ))
    (hF : IsFacet d (convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ))) F) :
    ∃ Z ∈ (A.powersetCard d).filter (fun Z => GoodSign A Z), Φ d A Z = F := by
  classical
  obtain ⟨⟨ℓ, c, hℓ, hle, rfl⟩, hne, hrank⟩ := hF
  set Z := A.filter (fun s => ℓ (momentCurve d s) = c) with hZdef
  have hFsub : convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)) ∩ {x | ℓ x = c} ⊆
      convexHull ℝ (↑(Z.image (momentCurve d)) : Set (Fin d → ℝ)) :=
    fun x hx => face_sub A ℓ c hle x hx.1 hx.2
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have := hFsub hx
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at this
    simp at this
  have hcardZ : d ≤ Z.card := by
    have h1 : vectorSpan ℝ (convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)) ∩
        {x | ℓ x = c}) ≤ vectorSpan ℝ (↑(Z.image (momentCurve d)) : Set (Fin d → ℝ)) := by
      have := vectorSpan_mono ℝ (hFsub.trans (convexHull_subset_affineSpan _))
      exact this.trans_eq (direction_affineSpan ℝ _)
    have h2 := Submodule.finrank_mono h1
    have h3 := finrank_vectorSpan_image_finset_le ℝ (momentCurve d) Z (n := Z.card - 1)
      (by have := hZne.card_pos; omega)
    have := hZne.card_pos
    omega
  have hQ0 : Qp ℓ c ≠ 0 := Qp_ne_zero ℓ c hℓ
  have hroots : Z.val ≤ (Qp ℓ c).roots := by
    rw [Multiset.le_iff_subset Z.nodup]
    intro z hz
    rw [mem_roots hQ0, IsRoot, Qp_eval]
    have := (mem_filter.1 (Finset.mem_def.2 hz)).2
    linarith
  have hcard1 := Multiset.card_le_card hroots
  have hcard2 := card_roots' (Qp ℓ c)
  have hdeg := Qp_natDegree ℓ c
  have hZv : Multiset.card Z.val = Z.card := rfl
  have hZd : Z.card = d := by omega
  have hrootsEq : Z.val = (Qp ℓ c).roots := Multiset.eq_of_le_of_card_le hroots (by omega)
  have hQM : Qp ℓ c = C (Qp ℓ c).leadingCoeff * M Z := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Qp ℓ c) (by rw [← hrootsEq]; omega)
    rw [← hrootsEq] at this
    exact this.symm
  have ha : (Qp ℓ c).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ0
  have hLQ : ∀ x, ℓ x - c = (Qp ℓ c).leadingCoeff * L d (M Z) x := by
    intro x
    rw [← Qp_L, ← L_C_mul, ← hQM]
  have hMdeg : (M Z).natDegree ≤ d := by rw [M_natDegree, hZd]
  have hevalQ : ∀ s, ℓ (momentCurve d s) - c = (Qp ℓ c).leadingCoeff * ∏ z ∈ Z, (s - z) := by
    intro s
    rw [hLQ, L_moment _ hMdeg, M_eval]
  refine ⟨Z, mem_filter.2 ⟨mem_powersetCard.2 ⟨filter_subset _ _, hZd⟩, ?_⟩, ?_⟩
  · have hneg : ∀ s ∈ A, s ∉ Z → (Qp ℓ c).leadingCoeff * ∏ z ∈ Z, (s - z) < 0 := by
      intro s hs hsZ
      rw [← hevalQ]
      have h1 : ℓ (momentCurve d s) ≤ c := hle _ (mem_hull A s hs)
      have h2 : ℓ (momentCurve d s) ≠ c := fun h => hsZ (mem_filter.2 ⟨hs, h⟩)
      exact sub_neg.2 (lt_of_le_of_ne h1 h2)
    rcases lt_or_gt_of_ne ha with h | h
    · left
      intro s hs hsZ
      have := hneg s hs hsZ
      by_contra hp
      push Not at hp
      nlinarith
    · right
      intro s hs hsZ
      have := hneg s hs hsZ
      by_contra hp
      push Not at hp
      nlinarith
  · ext x
    simp only [Φ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    apply and_congr_right
    intro _
    have := hLQ x
    constructor
    · intro h
      rw [h, mul_zero] at this
      linarith
    · intro h
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ha

lemma facet_backward (A : Finset ℝ) (hd : 1 ≤ d) (Z : Finset ℝ)
    (hZ : Z ∈ (A.powersetCard d).filter (fun Z => GoodSign A Z)) :
    IsFacet d (convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ))) (Φ d A Z) := by
  classical
  obtain ⟨hZA, hZd⟩ := mem_powersetCard.1 (mem_filter.1 hZ).1
  have hgs := (mem_filter.1 hZ).2
  obtain ⟨a, ha0, hneg⟩ : ∃ a : ℝ, a ≠ 0 ∧ ∀ s ∈ A, s ∉ Z → a * ∏ z ∈ Z, (s - z) < 0 := by
    rcases hgs with h | h
    · exact ⟨-1, by norm_num, fun s hs hsZ => by have := h s hs hsZ; linarith⟩
    · exact ⟨1, by norm_num, fun s hs hsZ => by have := h s hs hsZ; linarith⟩
  set Q := C a * M Z with hQ
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ k : Fin d, Q.coeff (k.val + 1) • LinearMap.proj k
  have hℓ : ∀ x, ℓ x = ∑ k : Fin d, Q.coeff (k.val + 1) * x k := by
    intro x
    simp [ℓ]
  set c := -Q.coeff 0 with hc
  have hLc : ∀ x, ℓ x - c = a * L d (M Z) x := by
    intro x
    rw [hℓ, ← L_C_mul]
    simp only [L, hc, ← hQ]
    ring
  have hMdeg : (M Z).natDegree ≤ d := by rw [M_natDegree, hZd]
  have hzero : ∀ z ∈ Z, L d (M Z) (momentCurve d z) = 0 := by
    intro z hz
    rw [L_moment _ hMdeg, M_eval, prod_eq_zero hz (sub_self z)]
  have hℓne : ℓ ≠ 0 := by
    intro h0
    have := hℓ (fun j => if j = ⟨d - 1, by omega⟩ then 1 else 0)
    rw [h0, LinearMap.zero_apply] at this
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [show d - 1 + 1 = d by omega, hQ, coeff_C_mul, ← hZd, ← M_natDegree,
      (M_monic Z).coeff_natDegree, mul_one] at this
    exact ha0 this.symm
  refine ⟨⟨ℓ, c, hℓne, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have hconv : Convex ℝ {x | ℓ x ≤ c} := convex_halfSpace_le ℓ.isLinear c
    have hsub : (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)) ⊆ {x | ℓ x ≤ c} := by
      intro y hy
      simp only [coe_image, Set.mem_image, mem_coe] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      show ℓ (momentCurve d s) ≤ c
      have := hLc (momentCurve d s)
      rw [L_moment _ hMdeg, M_eval] at this
      by_cases hsZ : s ∈ Z
      · rw [prod_eq_zero hsZ (sub_self s), mul_zero] at this; linarith
      · have := hneg s hs hsZ; linarith
    exact convexHull_min hsub hconv hx
  · ext x
    simp only [Φ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    apply and_congr_right
    intro _
    have := hLc x
    constructor
    · intro h
      rw [h, mul_zero] at this
      linarith
    · intro h
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ha0
  · obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < Z.card)
    exact ⟨momentCurve d z, mem_hull A z (hZA hz), hzero z hz⟩
  · apply le_antisymm
    · have hker : vectorSpan ℝ (Φ d A Z) ≤ LinearMap.ker ℓ := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro v ⟨x, hx, y, hy, rfl⟩
        show ℓ (x -ᵥ y) = 0
        rw [vsub_eq_sub, map_sub]
        have h1 := hLc x
        have h2 := hLc y
        rw [hx.2, mul_zero] at h1
        rw [hy.2, mul_zero] at h2
        linarith
      have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
      have hrange : Module.finrank ℝ (LinearMap.range ℓ) = 1 := by
        apply le_antisymm
        · exact (Submodule.finrank_le _).trans (by simp)
        · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
          exact hℓne
      have := Submodule.finrank_mono hker
      rw [Module.finrank_fin_fun] at hrk
      omega
    · have hai := affInd (d := d) Z (by omega)
      have h1 := hai.finrank_vectorSpan (n := d - 1) (by simp [hZd]; omega)
      rw [← h1]
      apply Submodule.finrank_mono
      apply vectorSpan_mono
      rintro _ ⟨z, rfl⟩
      exact ⟨mem_hull A z (hZA z.2), hzero z z.2⟩

lemma Φ_inj (A : Finset ℝ) :
    Set.InjOn (Φ d A) ↑((A.powersetCard d).filter (fun Z => GoodSign A Z)) := by
  intro Z1 h1 Z2 h2 h12
  rw [mem_coe] at h1 h2
  have key : ∀ Z ∈ (A.powersetCard d).filter (fun Z => GoodSign A Z), ∀ s ∈ A,
      (s ∈ Z ↔ momentCurve d s ∈ Φ d A Z) := by
    intro Z hZ s hs
    have hZd := (mem_powersetCard.1 (mem_filter.1 hZ).1).2
    simp only [Φ, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_hull A s hs, true_and]
    rw [L_moment _ (by rw [M_natDegree, hZd]), M_eval, prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hZ1A := (mem_powersetCard.1 (mem_filter.1 h1).1).1
  have hZ2A := (mem_powersetCard.1 (mem_filter.1 h2).1).1
  ext s
  constructor
  · intro hs
    have hsA := hZ1A hs
    rw [key Z2 h2 s hsA, ← h12, ← key Z1 h1 s hsA]
    exact hs
  · intro hs
    have hsA := hZ2A hs
    rw [key Z1 h1 s hsA, h12, ← key Z2 h2 s hsA]
    exact hs

end geometry

theorem final_count : ∀ (d n : ℕ) (t : Fin n → ℝ), 1 ≤ d → d + 1 ≤ n → Function.Injective t →
    {F : Set (Fin d → ℝ) | IsFacet d (cyclicPolytope d n t) F}.ncard =
      if Even d then (n - d / 2).choose (d / 2) + (n - d / 2 - 1).choose (d / 2 - 1)
      else 2 * (n - d / 2 - 1).choose (d / 2) := by
  intro d n t hd hn ht
  classical
  set A := (Finset.univ : Finset (Fin n)).image t with hAdef
  have hA : A.card = n := by
    rw [hAdef, card_image_of_injective _ ht, card_univ, Fintype.card_fin]
  have hP : cyclicPolytope d n t = convexHull ℝ (↑(A.image (momentCurve d)) : Set (Fin d → ℝ)) := by
    unfold cyclicPolytope
    congr 1
    ext x
    simp [A]
  have hset : {F : Set (Fin d → ℝ) | IsFacet d (cyclicPolytope d n t) F} =
      Φ d A '' ↑((A.powersetCard d).filter (fun Z => GoodSign A Z)) := by
    rw [hP]
    ext F
    constructor
    · intro hF
      obtain ⟨Z, hZ, rfl⟩ := facet_forward A hd F hF
      exact ⟨Z, hZ, rfl⟩
    · rintro ⟨Z, hZ, rfl⟩
      exact facet_backward A hd Z hZ
  rw [hset, (Φ_inj A).ncard_image, Set.ncard_coe_finset, count_total A d hd (by omega), hA]

end OMA.P475234

theorem OMA.solution : type_of% @OMA.S_mo_475234.main := OMA.P475234.final_count
