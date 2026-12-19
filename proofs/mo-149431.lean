import OMAStatements.S_mo_149431
import Mathlib

/-!
A polynomial target can be perturbed near the first node while keeping the earlier
sampled values and residual maxima fixed. The new node has a small Newton denominator,
which makes the next interpolant's error large. Iterating with geometric perturbation
bounds gives a continuous limit with arbitrarily late large errors.
-/

open OMA.S_mo_149431 (I)
open Polynomial Filter Finset
open scoped Topology

namespace GreedyInterpolation

noncomputable section

private def left : I := ⟨-1, le_rfl, by norm_num⟩

private theorem polynomial_max (P : Polynomial ℝ) :
    ∃ y : I, ∀ t : I, P.eval (t : ℝ) ≤ P.eval (y : ℝ) := by
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨left, left.property⟩)
    P.continuous.continuousOn
  exact ⟨⟨y, hy⟩, fun t => hm t.property⟩

private theorem residual_max (P Q : Polynomial ℝ) :
    ∃ y : I, ∀ t : I, |P.eval (t : ℝ) - Q.eval (t : ℝ)| ≤ |P.eval (y : ℝ) - Q.eval (y : ℝ)| := by
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨left, left.property⟩)
    (P.continuous.sub Q.continuous).abs.continuousOn
  exact ⟨⟨y, hy⟩, fun t => hm t.property⟩

private theorem nonzero_in_interval {P : Polynomial ℝ} (hP : P ≠ 0)
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Set.Ioo a b, P.eval (t : ℝ) ≠ 0 := by
  by_contra! h
  apply hP
  apply eq_of_infinite_eval_eq
  exact (Set.Ioo_infinite hab).mono fun t ht => by simpa using h t ht

private def nodal (x : ℕ → I) (n : ℕ) : Polynomial ℝ :=
  ∏ j ∈ range (n + 1), (X - C (x j : ℝ))

private theorem nodal_eval (x : ℕ → I) (n : ℕ) (t : ℝ) :
    (nodal x n).eval (t : ℝ) = ∏ j ∈ range (n + 1), (t - (x j : ℝ)) := by
  simp [nodal, eval_prod]

private theorem nodal_zero (x : ℕ → I) {n j : ℕ} (hj : j ≤ n) :
    (nodal x n).eval (x j : ℝ) = 0 := by
  rw [nodal_eval]
  exact prod_eq_zero (mem_range.mpr (by omega : j < n + 1)) (sub_self _)

private theorem nodal_ne_zero (x : ℕ → I) (n : ℕ) : nodal x n ≠ 0 :=
  (monic_prod_X_sub_C (fun j => (x j : ℝ)) (range (n + 1))).ne_zero

private structure Frame where
  n : ℕ
  x : ℕ → I
  p : ℕ → Polynomial ℝ
  first : x 0 = left
  distinct : ∀ i ≤ n, ∀ j ≤ n, x i = x j → i = j
  degree : ∀ k ≤ n, (p k).natDegree ≤ k

private def Frame.Fits (A : Frame) (P : Polynomial ℝ) : Prop :=
  (∀ k ≤ A.n, ∀ j ≤ k, (A.p k).eval (A.x j : ℝ) = P.eval (A.x j : ℝ)) ∧
  (∀ k < A.n, ∀ t : I, |P.eval (t : ℝ) - (A.p k).eval (t : ℝ)| ≤
    |P.eval (A.x (k + 1) : ℝ) - (A.p k).eval (A.x (k + 1) : ℝ)|)

private def Frame.Extends (A B : Frame) : Prop :=
  A.n ≤ B.n ∧ ∀ j ≤ A.n, B.x j = A.x j ∧ B.p j = A.p j

private theorem Frame.Extends.refl (A : Frame) : A.Extends A :=
  ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem Frame.Extends.trans {A B D : Frame} (h : A.Extends B) (g : B.Extends D) :
    A.Extends D := ⟨h.1.trans g.1, fun j hj =>
      ⟨(g.2 j (hj.trans h.1)).1.trans (h.2 j hj).1,
       (g.2 j (hj.trans h.1)).2.trans (h.2 j hj).2⟩⟩

private theorem Frame.exact_of_degree {A : Frame} {P : Polynomial ℝ}
    (h : A.Fits P) (hd : P.natDegree ≤ A.n) : A.p A.n = P := by
  let v : Fin (A.n + 1) → ℝ := fun i => A.x i
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    apply A.distinct i (by omega) j (by omega)
    exact Subtype.val_injective hij
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ hv (fun i => h.1 _ le_rfl _ (by omega)) ?_
  simpa only [Fintype.card_fin, Nat.lt_succ_iff] using max_le (A.degree _ le_rfl) hd

private def Frame.newton (A : Frame) (P : Polynomial ℝ) (y : I) : Polynomial ℝ :=
  A.p A.n + C ((P.eval (y : ℝ) - (A.p A.n).eval (y : ℝ)) / (nodal A.x A.n).eval (y : ℝ)) * nodal A.x A.n

private def Frame.advance (A : Frame) (P : Polynomial ℝ) (y : I)
    (hy : ∀ j ≤ A.n, y ≠ A.x j) : Frame where
  n := A.n + 1
  x := Function.update A.x (A.n + 1) y
  p := Function.update A.p (A.n + 1) (A.newton P y)
  first := by rw [Function.update_of_ne (by omega), A.first]
  distinct := by
    intro i hi j hj hij
    change i ≤ A.n + 1 at hi
    change j ≤ A.n + 1 at hj
    by_cases hI : i = A.n + 1 <;> by_cases hJ : j = A.n + 1
    · exact hI.trans hJ.symm
    · subst i
      rw [Function.update_self, Function.update_of_ne hJ] at hij
      exact False.elim (hy j (by omega) hij)
    · subst j
      rw [Function.update_of_ne hI, Function.update_self] at hij
      exact False.elim (hy i (by omega) hij.symm)
    · rw [Function.update_of_ne hI, Function.update_of_ne hJ] at hij
      exact A.distinct i (by omega) j (by omega) hij
  degree := by
    intro k hk
    change k ≤ A.n + 1 at hk
    by_cases hkn : k = A.n + 1
    · subst k
      rw [Function.update_self, Frame.newton]
      exact (natDegree_add_le _ _).trans (max_le ((A.degree _ le_rfl).trans (Nat.le_succ _))
        ((natDegree_C_mul_le _ _).trans (by simp [nodal])))
    · rw [Function.update_of_ne hkn]
      exact A.degree k (by omega)

private theorem Frame.advance_extends (A : Frame) (P : Polynomial ℝ) (y : I)
    (hy : ∀ j ≤ A.n, y ≠ A.x j) : A.Extends (A.advance P y hy) := by
  refine ⟨Nat.le_succ _, fun j hj => ?_⟩
  have hn : j ≠ A.n + 1 := by omega
  simp [Frame.advance, Function.update_of_ne hn]

private theorem Frame.advance_fits {A : Frame} {P : Polynomial ℝ} (hf : A.Fits P) {y : I}
    (hy : ∀ j ≤ A.n, y ≠ A.x j)
    (hm : ∀ t : I, |P.eval (t : ℝ) - (A.p A.n).eval (t : ℝ)| ≤ |P.eval (y : ℝ) - (A.p A.n).eval (y : ℝ)|) :
    (A.advance P y hy).Fits P := by
  have hp : (nodal A.x A.n).eval (y : ℝ) ≠ 0 := by
    rw [nodal_eval]
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      hy j (by simpa using hj) (Subtype.val_injective h)
  constructor
  · intro k hk j hj
    change k ≤ A.n + 1 at hk
    by_cases he : k = A.n + 1
    · subst k
      simp only [Frame.advance, Function.update_self, Frame.newton, eval_add, eval_mul, eval_C]
      by_cases hjn : j = A.n + 1
      · subst j
        rw [Function.update_self, div_mul_cancel₀ _ hp]
        ring
      · have hj' : j ≤ A.n := by omega
        rw [Function.update_of_ne hjn, nodal_zero _ hj', mul_zero, add_zero]
        exact hf.1 _ le_rfl _ hj'
    · have hk' : k ≤ A.n := by omega
      simpa only [Frame.advance, Function.update_of_ne he,
        Function.update_of_ne (show j ≠ A.n + 1 by omega)] using hf.1 _ hk' _ hj
  · intro k hk t
    change k < A.n + 1 at hk
    by_cases he : k = A.n
    · subst k
      simpa only [Frame.advance, Function.update_self,
        Function.update_of_ne (show A.n ≠ A.n + 1 by omega)] using hm t
    · have hk' : k < A.n := by omega
      simpa only [Frame.advance, Function.update_of_ne (show k ≠ A.n + 1 by omega),
        Function.update_of_ne (show k + 1 ≠ A.n + 1 by omega)] using hf.2 _ hk' t

private theorem Frame.extend_to {P : Polynomial ℝ} {A : Frame} (h : A.Fits P)
    {m : ℕ} (h₁ : A.n ≤ m) (h₂ : m ≤ P.natDegree) :
    ∃ B : Frame, B.n = m ∧ A.Extends B ∧ B.Fits P := by
  induction m, h₁ using Nat.le_induction with
  | base => exact ⟨A, rfl, .refl A, h⟩
  | succ m hm ih =>
    obtain ⟨B, hb, hab, hB⟩ := ih (by omega)
    have hne : P - B.p B.n ≠ 0 := by
      intro hz
      have hh := B.degree _ le_rfl
      rw [← sub_eq_zero.mp hz] at hh
      omega
    obtain ⟨z, hz, hzne⟩ := nonzero_in_interval hne (show (-1 : ℝ) < 1 by norm_num)
    obtain ⟨y, hy⟩ := residual_max P (B.p B.n)
    have hpos : 0 < |P.eval (y : ℝ) - (B.p B.n).eval (y : ℝ)| := by
      refine lt_of_lt_of_le (abs_pos.mpr ?_) (hy ⟨z, hz.1.le, hz.2.le⟩)
      simpa only [eval_sub] using hzne
    have hy' : ∀ j ≤ B.n, y ≠ B.x j := by
      intro j hj he
      rw [he, hB.1 _ le_rfl j hj, sub_self, abs_zero] at hpos
      exact (lt_irrefl _ hpos)
    exact ⟨B.advance P y hy', by simp [Frame.advance, hb],
      hab.trans (B.advance_extends P y hy'), B.advance_fits hB hy' hy⟩

/-- A nonnegative polynomial weight that vanishes at the old nodes and is bounded by
each earlier residual's gap below its maximum. -/
private theorem exists_weight {A : Frame} {P : Polynomial ℝ} (h : A.Fits P)
    (M : ℕ → ℝ) (hM : ∀ k < A.n, 0 < M k)
    (hbound : ∀ k < A.n, ∀ t : I, |P.eval (t : ℝ) - (A.p k).eval (t : ℝ)| ≤ M k) :
    ∃ W : Polynomial ℝ, W ≠ 0 ∧
      (∀ t : I, 0 ≤ W.eval (t : ℝ) ∧ W.eval (t : ℝ) ≤ 1) ∧
      (∀ j ≤ A.n, W.eval (A.x j : ℝ) = 0) ∧
      (∀ k < A.n, ∀ t : I,
        W.eval (t : ℝ) ≤ M k - |P.eval (t : ℝ) - (A.p k).eval (t : ℝ)|) := by
  let V := nodal A.x A.n
  obtain ⟨v, hv⟩ := polynomial_max (V ^ 2)
  let K := 1 + V.eval (v : ℝ) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let U := C K⁻¹ * V ^ 2
  have hU (t : I) : U.eval (t : ℝ) = V.eval (t : ℝ) ^ 2 / K := by
    simp [U, div_eq_mul_inv, mul_comm]
  have hUbound (t : I) : 0 ≤ U.eval (t : ℝ) ∧ U.eval (t : ℝ) ≤ 1 := by
    rw [hU]
    refine ⟨div_nonneg (sq_nonneg _) hK.le, (div_le_one₀ hK).2 ?_⟩
    have := hv t
    simp only [eval_pow] at this
    dsimp [K]
    linarith
  let den (k : ℕ) := 1 + 2 * M k + M k ^ 2
  have hden (k : ℕ) (hk : k < A.n) : 0 < den k := by
    dsimp [den]
    linarith [hM k hk, sq_nonneg (M k)]
  let G (k : ℕ) := C (den k)⁻¹ * (C (M k ^ 2) - (P - A.p k) ^ 2)
  have hG (k : ℕ) (t : I) :
      (G k).eval (t : ℝ) = (M k ^ 2 - (P.eval (t : ℝ) - (A.p k).eval (t : ℝ)) ^ 2) / den k := by
    simp [G, div_eq_mul_inv, mul_comm]
  have hGbound (k : ℕ) (hk : k < A.n) (t : I) :
      0 ≤ (G k).eval (t : ℝ) ∧ (G k).eval (t : ℝ) ≤ 1 ∧
        (G k).eval (t : ℝ) ≤ M k - |P.eval (t : ℝ) - (A.p k).eval (t : ℝ)| := by
    let r := P.eval (t : ℝ) - (A.p k).eval (t : ℝ)
    have hr : |r| ≤ M k := hbound k hk t
    have hf : M k ^ 2 - r ^ 2 = (M k - |r|) * (M k + |r|) := by
      rw [← sq_abs r]
      ring
    rw [hG]
    change 0 ≤ (M k ^ 2 - r ^ 2) / den k ∧ (M k ^ 2 - r ^ 2) / den k ≤ 1 ∧
      (M k ^ 2 - r ^ 2) / den k ≤ M k - |r|
    refine ⟨?_, ?_, ?_⟩
    · rw [hf]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr) (by linarith [hM k hk, abs_nonneg r]))
        (hden k hk).le
    · apply (div_le_one₀ (hden k hk)).2
      dsimp [den]
      linarith [hM k hk, sq_nonneg r]
    · apply (div_le_iff₀ (hden k hk)).2
      rw [hf]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr)
      dsimp [den]
      linarith [sq_nonneg (M k)]
  let W := U * ∏ k ∈ range A.n, G k
  have hW (t : I) : W.eval (t : ℝ) = U.eval (t : ℝ) * ∏ k ∈ range A.n, (G k).eval (t : ℝ) := by
    simp [W, eval_prod]
  have hprod0 (t : I) : 0 ≤ ∏ k ∈ range A.n, (G k).eval (t : ℝ) :=
    prod_nonneg fun k hk => (hGbound k (mem_range.mp hk) t).1
  have hprod1 (t : I) : ∏ k ∈ range A.n, (G k).eval (t : ℝ) ≤ 1 :=
    prod_le_one (fun k hk => (hGbound k (mem_range.mp hk) t).1)
      (fun k hk => (hGbound k (mem_range.mp hk) t).2.1)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · apply mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hK.ne')) (pow_ne_zero _ (nodal_ne_zero _ _)))
    apply prod_ne_zero_iff.mpr
    intro k hk he
    have hz : P.eval (left : ℝ) - (A.p k).eval (left : ℝ) = 0 := by
      rw [← A.first, h.1 k (Nat.le_of_lt (mem_range.mp hk)) 0 (Nat.zero_le _), sub_self]
    have hn : (G k).eval (left : ℝ) ≠ 0 := by
      rw [hG, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      exact div_ne_zero (pow_ne_zero _ (hM k (mem_range.mp hk)).ne') (hden k (mem_range.mp hk)).ne'
    exact hn (by simp [he])
  · intro t
    rw [hW]
    exact ⟨mul_nonneg (hUbound t).1 (hprod0 t),
      (mul_le_of_le_one_left (hprod0 t) (hUbound t).2).trans (hprod1 t)⟩
  · intro j hj
    rw [hW, hU]
    simp [V, nodal_zero _ hj]
  · intro k hk t
    rw [hW]
    calc
      _ ≤ ∏ l ∈ range A.n, (G l).eval (t : ℝ) :=
        mul_le_of_le_one_left (hprod0 t) (hUbound t).2
      _ ≤ (G k).eval (t : ℝ) := by
        simpa using
          (prod_le_prod_of_subset_of_le_one (singleton_subset_iff.mpr (mem_range.mpr hk))
            (fun l hl => (hGbound l (mem_range.mp hl) t).1)
            (fun l hl _ => (hGbound l (mem_range.mp hl) t).2.1) :
            (∏ l ∈ range A.n, (G l).eval (t : ℝ)) ≤ ∏ l ∈ {k}, (G l).eval (t : ℝ))
      _ ≤ _ := (hGbound k hk t).2.2

/-- Raising a quadratic peak to a power localizes the weighted perturbation. -/
private theorem concentrated_polynomial (W : Polynomial ℝ) (hne : W ≠ 0)
    (hW : ∀ t : I, 0 ≤ W.eval (t : ℝ) ∧ W.eval (t : ℝ) ≤ 1)
    {ρ a : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ (D : Polynomial ℝ) (y : I), (y : ℝ) + 1 < ρ ∧ D.eval (y : ℝ) = a ∧
      (∀ t : I, 0 ≤ D.eval (t : ℝ) ∧ D.eval (t : ℝ) ≤ a) ∧
      (∀ t : I, W.eval (t : ℝ) = 0 → D.eval (t : ℝ) = 0) ∧
      (∀ t : I, ρ ≤ (t : ℝ) + 1 → D.eval (t : ℝ) ≤ W.eval (t : ℝ)) := by
  obtain ⟨s₀, hs₀, hsne⟩ := nonzero_in_interval hne (show (-1 : ℝ) < -1 + ρ / 2 by linarith)
  let s : I := ⟨s₀, hs₀.1.le, by linarith [hs₀.2]⟩
  have hs : 0 < W.eval (s : ℝ) := lt_of_le_of_ne (hW s).1 (Ne.symm hsne)
  let q : Polynomial ℝ := 1 - C (1 / 4) * (X - C s₀) ^ 2
  have hq (t : I) : q.eval (t : ℝ) = 1 - ((t : ℝ) - s₀) ^ 2 / 4 := by
    simp [q]
    ring
  have hq0 (t : I) : 0 ≤ q.eval (t : ℝ) := by
    have h₁ := t.property.1
    have h₂ := t.property.2
    have h₃ := s.property.1
    have h₄ := s.property.2
    change -1 ≤ s₀ at h₃
    change s₀ ≤ 1 at h₄
    rw [hq]
    nlinarith [mul_nonneg (show 0 ≤ 2 + ((t : ℝ) - s₀) by linarith)
      (show 0 ≤ 2 - ((t : ℝ) - s₀) by linarith)]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hs
    (show 1 - ρ ^ 2 / 16 < 1 by nlinarith [sq_pos_of_pos hρ])
  have hsmall (t : I) (ht : ρ ≤ (t : ℝ) + 1) : q.eval (t : ℝ) ^ m < W.eval (s : ℝ) := by
    apply lt_of_le_of_lt (pow_le_pow_left₀ (hq0 t) ?_ _) hm
    rw [hq]
    have h₁ : ρ / 2 ≤ (t : ℝ) - s₀ := by linarith [hs₀.2]
    have h₂ : (ρ / 2) ^ 2 ≤ ((t : ℝ) - s₀) ^ 2 := pow_le_pow_left₀ (by positivity) h₁ 2
    linarith
  let H := W * q ^ m
  have hH (t : I) : H.eval (t : ℝ) = W.eval (t : ℝ) * q.eval (t : ℝ) ^ m := by simp [H]
  have hH0 (t : I) : 0 ≤ H.eval (t : ℝ) := by
    rw [hH]
    exact mul_nonneg (hW t).1 (pow_nonneg (hq0 t) _)
  have hHs : H.eval (s : ℝ) = W.eval (s : ℝ) := by
    rw [hH, hq]
    change W.eval s₀ * (1 - (s₀ - s₀) ^ 2 / 4) ^ m = W.eval s₀
    simp
  obtain ⟨y, hy⟩ := polynomial_max H
  have hys : W.eval (s : ℝ) ≤ H.eval (y : ℝ) := hHs ▸ hy s
  have hy0 := hs.trans_le hys
  have hyt : (y : ℝ) + 1 < ρ := by
    by_contra! h
    apply (not_lt_of_ge hys)
    rw [hH]
    exact (mul_le_of_le_one_left (pow_nonneg (hq0 y) _) (hW y).2).trans_lt (hsmall y h)
  let D := C (a / H.eval (y : ℝ)) * H
  have hD (t : I) : D.eval (t : ℝ) = a * (H.eval (t : ℝ) / H.eval (y : ℝ)) := by
    simp [D, div_eq_mul_inv, mul_left_comm, mul_comm]
  refine ⟨D, y, hyt, ?_, ?_, ?_, ?_⟩
  · rw [hD, div_self hy0.ne', mul_one]
  · intro t
    rw [hD]
    exact ⟨mul_nonneg ha.le (div_nonneg (hH0 t) hy0.le),
      mul_le_of_le_one_right ha.le ((div_le_one₀ hy0).2 (hy t))⟩
  · intro t ht
    simp [hD, hH, ht]
  · intro t ht
    have hh : q.eval (t : ℝ) ^ m / H.eval (y : ℝ) ≤ 1 :=
      (div_le_one₀ hy0).2 ((hsmall t ht).le.trans hys)
    rw [hD, hH, mul_div_assoc, mul_left_comm]
    have hcoef := mul_le_of_le_one_left (div_nonneg (pow_nonneg (hq0 t) m) hy0.le) ha₁
    exact mul_le_of_le_one_right (hW t).1 (hcoef.trans hh)

/-- A perturbation below any prescribed budget preserves the prefix and makes the
first Newton update after that prefix have large error. -/
private theorem improve {A : Frame} {P : Polynomial ℝ} (h : A.Fits P)
    (hd : A.n = P.natDegree) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ (Q : Polynomial ℝ) (B : Frame), B.n = Q.natDegree ∧ A.Extends B ∧ B.Fits Q ∧
      A.n + 1 < B.n ∧
      (∀ t : I, 0 ≤ P.eval (t : ℝ) - Q.eval (t : ℝ) ∧ P.eval (t : ℝ) - Q.eval (t : ℝ) ≤ b) ∧
      1 < |Q.eval (B.x (A.n + 2) : ℝ) - (B.p (A.n + 1)).eval (B.x (A.n + 2) : ℝ)| := by
  let M (k : ℕ) := |P.eval (A.x (k + 1) : ℝ) - (A.p k).eval (A.x (k + 1) : ℝ)|
  have hM (k : ℕ) (hk : k < A.n) : 0 < M k := by
    have hne : P - A.p k ≠ 0 := by
      intro he
      have hh := A.degree k hk.le
      rw [← sub_eq_zero.mp he, ← hd] at hh
      omega
    obtain ⟨z, hz, hz'⟩ := nonzero_in_interval hne (show (-1 : ℝ) < 1 by norm_num)
    refine lt_of_lt_of_le (abs_pos.mpr ?_) (h.2 k hk ⟨z, hz.1.le, hz.2.le⟩)
    simpa only [eval_sub] using hz'
  have hexact : A.p A.n = P := A.exact_of_degree h hd.ge
  obtain ⟨W, hWne, hW, hWzeros, hWgap⟩ := exists_weight h M hM h.2
  have haev : ∀ᶠ u : ℝ in 𝓝 0, u < b ∧ ∀ k ∈ range A.n, u < M k / 2 :=
    (eventually_lt_nhds hb).and ((eventually_all_finset _).2 fun k hk =>
      eventually_lt_nhds (by linarith [hM k (mem_range.mp hk)]))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp haev
  let a := η / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b ∧ ∀ k ∈ range A.n, a < M k / 2 := hη' (y := a) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha]
    dsimp [a]
    linarith)
  let V := nodal A.x A.n
  obtain ⟨z₀, hz₀, hz'⟩ := nonzero_in_interval (nodal_ne_zero A.x A.n) (show (-1 : ℝ) < 1 by norm_num)
  let z : I := ⟨z₀, hz₀.1.le, hz₀.2.le⟩
  have hz : 0 < |V.eval (z : ℝ)| := abs_pos.mpr hz'
  have hVleft : V.eval (-1) = 0 := by
    change V.eval (left : ℝ) = 0
    rw [← A.first]
    exact nodal_zero _ (Nat.zero_le _)
  have heV : ∀ᶠ u : ℝ in 𝓝 (-1), |V.eval u| < a * |V.eval (z : ℝ)| / 4 := by
    have hc : ContinuousAt (fun u => |V.eval u|) (-1) := V.continuous.abs.continuousAt
    refine hc.eventually (p := fun v => v < a * |V.eval (z : ℝ)| / 4) ?_
    apply eventually_lt_nhds
    dsimp
    rw [hVleft, abs_zero]
    positivity
  have heM : ∀ᶠ u : ℝ in 𝓝 (-1), ∀ k ∈ range A.n,
      |P.eval u - (A.p k).eval u| < M k / 2 := by
    apply (eventually_all_finset _).2
    intro k hk
    have hc : ContinuousAt (fun u => |P.eval u - (A.p k).eval u|) (-1) :=
      (P.continuous.sub (A.p k).continuous).abs.continuousAt
    refine hc.eventually (p := fun v => v < M k / 2) ?_
    apply eventually_lt_nhds
    change |P.eval (left : ℝ) - (A.p k).eval (left : ℝ)| < M k / 2
    rw [← A.first, h.1 k (Nat.le_of_lt (mem_range.mp hk)) 0 (Nat.zero_le _), sub_self, abs_zero]
    linarith [hM k (mem_range.mp hk)]
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (heV.and heM)
  let ρ := min 1 r
  have hρ : 0 < ρ := lt_min (by norm_num) hr
  have hnear (t : I) (ht : (t : ℝ) + 1 < ρ) :
      |V.eval (t : ℝ)| < a * |V.eval (z : ℝ)| / 4 ∧
      ∀ k ∈ range A.n, |P.eval (t : ℝ) - (A.p k).eval (t : ℝ)| < M k / 2 := by
    apply hloc
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith [t.property.1])]
    exact ht.trans_le (min_le_right _ _)
  obtain ⟨D, y, hyloc, hDy, hD, hDzero, hDgap⟩ :=
    concentrated_polynomial W hWne hW hρ (min_le_left _ _) ha (hab.1.le.trans hb₁)
  have hDz (j : ℕ) (hj : j ≤ A.n) : D.eval (A.x j : ℝ) = 0 := hDzero _ (hWzeros j hj)
  have hyfresh (j : ℕ) (hj : j ≤ A.n) : y ≠ A.x j := by
    intro hye
    rw [hye, hDz j hj] at hDy
    exact ha.ne' hDy.symm
  let Q := P - D
  have evalQ (t : I) : Q.eval (t : ℝ) = P.eval (t : ℝ) - D.eval (t : ℝ) := eval_sub P D _
  have hQold (j : ℕ) (hj : j ≤ A.n) : Q.eval (A.x j : ℝ) = P.eval (A.x j : ℝ) := by
    rw [evalQ, hDz j hj, sub_zero]
  have hQ : A.Fits Q := by
    constructor
    · intro k hk j hj
      rw [hQold j (hj.trans hk)]
      exact h.1 k hk j hj
    · intro k hk t
      rw [hQold _ (by omega : k + 1 ≤ A.n), evalQ]
      change |P.eval (t : ℝ) - D.eval (t : ℝ) - (A.p k).eval (t : ℝ)| ≤ M k
      rw [sub_right_comm]
      calc
        _ ≤ |P.eval (t : ℝ) - (A.p k).eval (t : ℝ)| + |D.eval (t : ℝ)| := abs_sub _ _
        _ ≤ M k := by
          rw [abs_of_nonneg (hD t).1]
          by_cases ht : (t : ℝ) + 1 < ρ
          · linarith [(hnear t ht).2 k (mem_range.mpr hk), hab.2 k (mem_range.mpr hk), (hD t).2]
          · linarith [hDgap t (le_of_not_gt ht), hWgap k hk t]
  have hdiff (t : I) : Q.eval (t : ℝ) - (A.p A.n).eval (t : ℝ) = -D.eval (t : ℝ) := by
    rw [evalQ, hexact]
    ring
  have hym (t : I) : |Q.eval (t : ℝ) - (A.p A.n).eval (t : ℝ)| ≤
      |Q.eval (y : ℝ) - (A.p A.n).eval (y : ℝ)| := by
    rw [hdiff, hdiff, abs_neg, abs_neg, hDy, abs_of_pos ha, abs_of_nonneg (hD t).1]
    exact (hD t).2
  let E := A.advance Q y hyfresh
  have hE : E.Fits Q := A.advance_fits hQ hyfresh hym
  have hEn : E.n = A.n + 1 := rfl
  have hVne : V.eval (y : ℝ) ≠ 0 := by
    rw [nodal_eval]
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun he =>
      hyfresh j (by simpa using hj) (Subtype.val_injective he)
  let c := (-a / V.eval (y : ℝ)) * V.eval (z : ℝ)
  have hc : 4 < |c| := by
    dsimp [c]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos ha, div_mul_eq_mul_div]
    exact (lt_div_iff₀ (abs_pos.mpr hVne)).2 (by linarith [(hnear y hyloc).1])
  have hspike : 1 < |Q.eval (z : ℝ) - (E.p E.n).eval (z : ℝ)| := by
    have hp : E.p E.n = A.newton Q y := by simp [E, Frame.advance]
    rw [hp, Frame.newton, eval_add, eval_mul, eval_C, hdiff y, hDy]
    change 1 < |Q.eval (z : ℝ) - ((A.p A.n).eval (z : ℝ) + c)|
    rw [sub_add_eq_sub_sub, hdiff]
    have htri := abs_sub_le (0 : ℝ) (-D.eval (z : ℝ)) c
    simp only [zero_sub, abs_neg, abs_of_nonneg (hD z).1] at htri
    linarith [hc, (hD z).2, hab.1]
  have hdeg : E.n < Q.natDegree := by
    by_contra! hle
    rw [E.exact_of_degree hE hle, sub_self, abs_zero] at hspike
    linarith
  obtain ⟨B, hB, hext, hfit⟩ := E.extend_to hE hdeg.le le_rfl
  have hn : A.n + 1 < B.n := by omega
  refine ⟨Q, B, hB, (A.advance_extends Q y hyfresh).trans hext, hfit, hn, ?_, ?_⟩
  · intro t
    rw [evalQ, sub_sub_cancel]
    exact ⟨(hD t).1, (hD t).2.trans hab.1.le⟩
  · have hm := hfit.2 (A.n + 1) hn z
    have hp := (hext.2 E.n le_rfl).2
    rw [hEn] at hp
    change 1 < |Q.eval (z : ℝ) - (E.p (A.n + 1)).eval (z : ℝ)| at hspike
    rw [← hp] at hspike
    exact hspike.trans_le hm

private structure Stage where
  P : Polynomial ℝ
  frame : Frame
  degree : frame.n = P.natDegree
  fits : frame.Fits P

private def initial : Stage where
  P := 1
  frame :=
    { n := 0
      x := fun _ => left
      p := fun _ => 1
      first := rfl
      distinct := by intro i hi j hj _; omega
      degree := by simp }
  degree := by simp
  fits := ⟨fun _ _ _ _ => rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩

private def budget (m : ℕ) : ℝ := (1 / 2) ^ (m + 2)

private def Stage.Step (A B : Stage) (m : ℕ) : Prop :=
  A.frame.Extends B.frame ∧ A.frame.n + 1 < B.frame.n ∧
  (∀ t : I, 0 ≤ A.P.eval (t : ℝ) - B.P.eval (t : ℝ) ∧
    A.P.eval (t : ℝ) - B.P.eval (t : ℝ) ≤ budget m) ∧
  1 < |B.P.eval (B.frame.x (A.frame.n + 2) : ℝ) -
    (B.frame.p (A.frame.n + 1)).eval (B.frame.x (A.frame.n + 2) : ℝ)|

private theorem Stage.exists_step (A : Stage) (m : ℕ) : ∃ B : Stage, A.Step B m := by
  have hb : 0 < budget m := by unfold budget; positivity
  have hb₁ : budget m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨Q, B, hB, hext, hfit, hn, hclose, hspike⟩ := improve A.fits A.degree hb hb₁
  exact ⟨⟨Q, B, hB, hfit⟩, hext, hn, hclose, hspike⟩

private def stage : ℕ → Stage
  | 0 => initial
  | m + 1 => ((stage m).exists_step m).choose

private theorem stage_step (m : ℕ) : (stage m).Step (stage (m + 1)) m :=
  ((stage m).exists_step m).choose_spec

private theorem stage_extends {l m : ℕ} (h : l ≤ m) :
    (stage l).frame.Extends (stage m).frame := by
  induction m, h using Nat.le_induction with
  | base => exact .refl _
  | succ m _ ih => exact ih.trans (stage_step m).1

private theorem stage_length (m : ℕ) : m ≤ (stage m).frame.n := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h := (stage_step m).2.1
    omega

private theorem stage_bounds (m : ℕ) (t : I) :
    (1 / 2 : ℝ) + (1 / 2) ^ (m + 1) ≤ (stage m).P.eval (t : ℝ) ∧
    (stage m).P.eval (t : ℝ) ≤ 1 := by
  induction m with
  | zero => norm_num [stage, initial]
  | succ m ih =>
    have h := (stage_step m).2.2.1 t
    unfold budget at h
    change (1 / 2 : ℝ) + (1 / 2) ^ (m + 2) ≤ _ ∧ _
    have hp : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2) ^ (m + 1) * (1 / 2) := pow_succ _ _
    constructor <;> linarith [h.1, h.2, ih.1, ih.2]

end

end GreedyInterpolation

open GreedyInterpolation in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149431.main) := by
  intro hmain
  let x (j : ℕ) := (stage j).frame.x j
  let p (j : ℕ) := (stage j).frame.p j
  have hagree {m j : ℕ} (hj : j ≤ (stage m).frame.n) :
      (stage m).frame.x j = x j ∧ (stage m).frame.p j = p j := by
    rcases le_total j m with h | h
    · exact (stage_extends h).2 j (stage_length j)
    · exact ⟨((stage_extends h).2 j hj).1.symm, ((stage_extends h).2 j hj).2.symm⟩
  have hinj : Function.Injective x := by
    intro i j hij
    let m := max i j
    have hi : i ≤ (stage m).frame.n := (le_max_left i j).trans (stage_length m)
    have hj : j ≤ (stage m).frame.n := (le_max_right i j).trans (stage_length m)
    exact (stage m).frame.distinct i hi j hj
      ((hagree hi).1.trans (hij.trans (hagree hj).1.symm))
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let u (m : ℕ) : C(I, ℝ) := (stage m).P.toContinuousMapOn I
  have hu : CauchySeq u := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric (C := 1 / 4) (r := 1 / 2)
      (by norm_num) fun m => ?_
    have hb : budget m = (1 / 4) * (1 / 2) ^ m := by
      rw [budget, pow_add]
      norm_num
      ring
    rw [← hb]
    apply (ContinuousMap.norm_le _ (by unfold budget; positivity)).2
    intro t
    have ht := (stage_step m).2.2.1 t
    change |(stage m).P.eval (t : ℝ) - (stage (m + 1)).P.eval (t : ℝ)| ≤ budget m
    rw [abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu
  have htend (t : I) : Tendsto (fun m => (stage m).P.eval (t : ℝ)) atTop (𝓝 (f t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hf
  have hnode (m j : ℕ) (hj : j ≤ (stage m).frame.n) :
      f (x j) = (stage m).P.eval (x j : ℝ) := by
    refine tendsto_nhds_unique (htend (x j)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with l hl
    have he := stage_extends hl
    have hj' := hj.trans he.1
    have h₁ := (stage m).fits.1 j hj j le_rfl
    have h₂ := (stage l).fits.1 j hj' j le_rfl
    rw [(hagree hj).1] at h₁
    rw [(hagree hj').1, (he.2 j hj).2] at h₂
    exact h₁.symm.trans h₂
  have hfirst : ∀ t : I, |f t| ≤ |f (x 0)| := by
    intro t
    have h₀ : f (x 0) = 1 := by
      rw [hnode 0 0 (Nat.zero_le _)]
      simp [stage, initial]
    have hn : 0 ≤ f t := ge_of_tendsto (htend t) (.of_forall fun m => by
      have h := (stage_bounds m t).1
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith)
    rw [h₀, abs_one, abs_of_nonneg hn]
    exact le_of_tendsto' (htend t) (fun m => (stage_bounds m t).2)
  have hinterp (k : ℕ) : (p k).natDegree ≤ k ∧ ∀ j ≤ k, (p k).eval (x j : ℝ) = f (x j) := by
    refine ⟨(stage k).frame.degree k (stage_length k), fun j hj => ?_⟩
    have hj' := hj.trans (stage_length k)
    rw [hnode k j hj', ← (hagree hj').1]
    exact (stage k).fits.1 k (stage_length k) j hj
  have hgreedy (k : ℕ) (t : I) : |f t - (p k).eval (t : ℝ)| ≤
      |f (x (k + 1)) - (p k).eval (x (k + 1) : ℝ)| := by
    apply le_of_tendsto ((htend t).sub_const ((p k).eval (t : ℝ))).abs
    filter_upwards [eventually_ge_atTop (k + 1)] with m hm
    have hk := hm.trans (stage_length m)
    have hk' : k < (stage m).frame.n := by omega
    have he := (stage m).fits.2 k hk' t
    rw [(hagree hk).1, (hagree hk'.le).2, ← hnode _ _ hk] at he
    exact he
  obtain ⟨N, hN⟩ := hmain f x p hinj hfirst hinterp hgreedy 1 zero_lt_one
  let k := (stage N).frame.n + 1
  have hk : k < (stage (N + 1)).frame.n := (stage_step N).2.1
  have hj : k + 1 ≤ (stage (N + 1)).frame.n := by omega
  have hspike := (stage_step N).2.2.2
  change 1 < |(stage (N + 1)).P.eval ((stage (N + 1)).frame.x (k + 1) : ℝ) -
    ((stage (N + 1)).frame.p k).eval ((stage (N + 1)).frame.x (k + 1) : ℝ)| at hspike
  rw [(hagree hj).1, (hagree hk.le).2, ← hnode _ _ hj] at hspike
  exact (not_lt_of_ge hspike.le) (hN k ((stage_length N).trans (Nat.le_succ _)) (x (k + 1)))
