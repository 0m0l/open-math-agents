import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2
-- Credit: @oskarssarns

/-
# Hadamard orders with k congruent to 3 modulo 4

For k < 251 the nineteen remaining orders are certified directly. At larger
indices the odd case of the Plotkin bound lets us start with one fewer word,
one fewer coordinate, and a lower bound on distance in place of exact products.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

/-- The remaining prime indices. It suffices to find a binary code missing one word. -/
def H1 : Prop :=
  ∀ k : ℕ, 251 ≤ k → k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    k % 4 = 3 → ∃ c : Fin (4 * k - 1) → Fin (4 * k - 1) → Bool,
      ∀ i j, i ≠ j → 2 * k ≤ (Finset.univ.filter fun x => c i x ≠ c j x).card

/-- The same distance condition for the remaining composite indices. -/
def H2 : Prop :=
  ∀ k : ℕ, 251 ≤ k → ¬ k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    k % 4 = 3 → ∃ c : Fin (4 * k - 1) → Fin (4 * k - 1) → Bool,
      ∀ i j, i ≠ j → 2 * k ≤ (Finset.univ.filter fun x => c i x ≠ c j x).card

open Matrix Finset
open scoped Matrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/431e26878ca7fa39480d0c0a6bf6598f99a9e80a/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean (via LTS Wiki)
-- Credit: @koolkao for the integer constructions, correlation checks and sequence data.
-- Adapted from the four-block arrays and the masks through length 163.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354985
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355085
-- The two arrays share their inner product calculation here.

/-- Reindex, transpose the rows into columns, and cast the dot products to the reals. -/
theorem real_of_sign_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (card : Fintype.card ι = n) (H : Matrix ι ι ℤ)
    (pm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (gram : H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := n) M := by
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun i j => (H (e.symm j) (e.symm i) : ℝ), ?_, ?_⟩
  · intro i j
    rcases pm (e.symm j) (e.symm i) with h | h <;> simp [h]
  · ext i j
    change (∑ l, (H (e.symm i) (e.symm l) : ℝ) * (H (e.symm j) (e.symm l) : ℝ)) =
      (n : Matrix (Fin n) (Fin n) ℝ) i j
    rw [← Equiv.sum_comp e]
    have hij := congrArg (fun A : Matrix ι ι ℤ => (A (e.symm i) (e.symm j) : ℝ)) gram
    by_cases h : i = j <;>
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.natCast_apply, card, h] using hij

/- One core suffices for both constructions. For a nonzero shift the four extra
columns contribute 4 to a pair of rows in the same block, cancelling the sum −4. -/
set_option maxHeartbeats 4200000 in
theorem four_blocks {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (border : Bool) (a b c d : G → ℤ)
    (pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1))
    (paf : ∀ s : G, s ≠ 0 →
      (∑ w, a w * a (w + s)) + (∑ w, b w * b (w + s)) +
      (∑ w, c w * c (w + s)) + (∑ w, d w * d (w + s)) = if border then -4 else 0)
    (sums : border = true →
      (∑ x, a x) = 0 ∧ (∑ x, b x) = 0 ∧ (∑ x, c x) = 0 ∧ (∑ x, d x) = 2) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (Fintype.card G + if border then 1 else 0)) M := by

  let corr (f g : G → ℤ) (s : G) : ℤ := ∑ w, f w * g (w + s)

  let conv (f g : G → ℤ) (t : G) : ℤ := ∑ w, f w * g (t - w)

  have sum_shift_shift (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]; congr 2; abel

  have sum_rev_rev (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

  have sum_shift_rev (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]; congr 2; abel

  have sum_rev_shift (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

  have corr_swap (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
    unfold corr
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun w => ?_)
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

  have conv_swap (f g : G → ℤ) (t : G) : conv g f t = conv f g t := by
    unfold conv
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight t)) _ _ (fun w => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [show t - (-w + t) = w by abel, show -w + t = t - w by abel]; ring

  have corr_zero {f : G → ℤ} (h : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = Fintype.card G := by
    have : ∀ w, f w * f w = 1 := by
      intro w; rcases h w with h1 | h1 <;> simp [h1]
    simp only [corr, add_zero, this]
    simp

  have autocorr_neg (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
    rw [← corr_swap]

  let gsV (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
    ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
      ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => -d (z + x), fun x z => c (z + x)],
      ![fun x z => -c (-z + -x), fun x z => d (z + x), fun x z => a (z + -x), fun x z => -b (z + x)],
      ![fun x z => -d (-z + -x), fun x z => -c (z + x), fun x z => b (z + x), fun x z => a (z + -x)]]

  have gsV_prod (a b c d : G → ℤ) (i j : Fin 4) (x y : G) :
      ∑ k, ∑ z, gsV a b c d i k x z * gsV a b c d j k y z =
        if i = j then corr a a (-1 • y + x) + corr b b (-1 • y + x) + corr c c (-1 • y + x) +
          corr d d (-1 • y + x) else 0 := by
    have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
      rw [← autocorr_neg]; congr 1; abel
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [gsV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_neg, sum_shift_shift, sum_rev_rev, sum_shift_rev, sum_rev_shift] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
        corr_swap d c, conv_swap b a, conv_swap c a, conv_swap d a, conv_swap c b, conv_swap d b,
        conv_swap d c]) <;> abel_nf <;> (try simp only [key]) <;>
      (try simp only [↓reduceIte]) <;> abel
  have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
      if s = 0 then 4 * (Fintype.card G : ℤ) else (if border then -4 else 0) := by
    intro s
    split_ifs with hs hb
    · subst hs
      rw [corr_zero (fun x => (pm x).1), corr_zero (fun x => (pm x).2.1),
        corr_zero (fun x => (pm x).2.2.1), corr_zero (fun x => (pm x).2.2.2)]
      ring
    · simpa [hb] using paf s hs
    · simpa [hb] using paf s hs
  have hiff : ∀ x y : G, (-1 • y + x = 0) ↔ x = y := by
    intro x y
    constructor
    · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
    · rintro rfl; abel
  have core_pm (i k : Fin 4) (x z : G) :
      gsV a b c d i k x z = 1 ∨ gsV a b c d i k x z = -1 := by
    obtain ⟨ha, hb, hc, hd⟩ := pm (z + -x)
    obtain ⟨ha', hb', hc', hd'⟩ := pm (-z + -x)
    obtain ⟨_, hb'', hc'', hd''⟩ := pm (z + x)
    fin_cases i <;> fin_cases k <;> simp [gsV] <;> omega
  cases border
  · let A : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
      fun ix kz => gsV a b c d ix.1 kz.1 ix.2 kz.2
    refine real_of_sign_gram (by simp) A (fun ix kz => core_pm _ _ _ _) ?_
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [Fintype.sum_prod_type, A,
      gsV_prod, tot, hiff, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hxy : x = y <;> simp [hij, hxy]
  obtain ⟨sa, sb, sc, sd⟩ := sums rfl

  have sum_translate (f : G → ℤ) (u : G) : ∑ z, f (z + u) = ∑ z, f z :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

  have sum_reflect (f : G → ℤ) (u : G) : ∑ z, f (-z + u) = ∑ z, f z :=
    Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun _ => rfl)

  let TL : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 1; 1, 1, -1, 1; -1, 1, 1, 1; -1, -1, -1, 1]
  let TR : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]
  let BL : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, 1, -1; -1, -1, 1, 1; -1, -1, -1, -1; 1, -1, 1, -1]

  let bordered (a b c d : G → ℤ) : Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ :=
      fun i j => match i, j with
      | .inl r, .inl l => TL r l
      | .inl r, .inr kz => TR r kz.1
      | .inr ix, .inl l => BL ix.1 l
      | .inr ix, .inr kz => gsV a b c d ix.1 kz.1 ix.2 kz.2
  refine real_of_sign_gram (by simp [mul_add, add_comm]) (bordered a b c d) ?_ ?_
  · rintro (r | ⟨i, x⟩) (l | ⟨k, z⟩)
    · fin_cases r <;> fin_cases l <;> simp [bordered, TL]
    · fin_cases r <;> fin_cases k <;> simp [bordered, TR]
    · fin_cases i <;> fin_cases l <;> simp [bordered, BL]
    · exact core_pm i k x z
  · have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 × G)) = 4 + 4 * Fintype.card G := by
      simp [Fintype.card_sum, Fintype.card_prod]
    rw [hcard]
    ext (r | ⟨i, x⟩) (l | ⟨j, y⟩)
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq]
      fin_cases r <;> fin_cases l <;> simp [TL, TR] <;> ring
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.mul_sum]
      fin_cases r <;> fin_cases j <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_translate, sum_reflect, sa, sb, sc,
          sd] <;> norm_num
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.sum_mul]
      fin_cases i <;> fin_cases l <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_translate, sum_reflect, sa, sb, sc,
          sd, neg_mul, one_mul] <;> norm_num
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type, bordered,
        Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, Prod.mk.injEq]
      rw [Fintype.sum_prod_type, gsV_prod]
      rw [Fin.sum_univ_four]
      by_cases hij : i = j
      · subst hij
        simp only [if_true, true_and]
        rw [tot]
        simp only [if_true]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos ((hiff x x).mpr rfl), if_pos rfl]
          fin_cases i <;> simp [BL]
        · rw [if_neg (fun h0 => hxy ((hiff x y).mp h0)), if_neg hxy]
          fin_cases i <;> simp [BL]
      · simp only [hij, if_false, false_and, smul_zero, add_zero]
        fin_cases i <;> fin_cases j <;> simp [BL] at hij ⊢

section Masks

variable {k : ℕ} [NeZero k]

/-- Reversing the shift merely swaps the two factors after a translation. -/
theorem reverse_shift (f : Fin k → ℤ) (d : Fin k) :
    (∑ x, f x * f (x + -d)) = ∑ x, f x * f (x + d) := by
  refine Fintype.sum_equiv (Equiv.addRight (-d)) _ _ (fun x => ?_)
  simp [mul_comm]

/-- The nonzero shifts occur in opposite pairs. -/
theorem half_period (f : Fin 4 → Fin k → ℤ) (P : ℤ → Prop)
    (h : ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
      P (∑ i, ∑ x, f i x * f i (x + d))) (d : Fin k) (hd : d ≠ 0) :
    P (∑ i, ∑ x, f i x * f i (x + d)) := by
  have pos := Fin.val_ne_zero_iff.mpr hd
  by_cases le : 2 * d.val ≤ k
  · exact h d (by omega) le
  have neg : (-d).val = k - d.val := by rw [Fin.val_neg, if_neg hd]
  have rev := h (-d) (by omega) (by omega)
  simpa only [reverse_shift] using rev

/-- Bit x is set precisely when the sign at x is negative. -/
theorem mask_certificate (border : Bool) (b : Fin 4 → ℕ)
    (test : ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
      (∑ i, ∑ x : Fin k, if (b i).testBit x.val = (b i).testBit (x+d).val
        then (1:ℤ) else -1) = if border then -4 else 0)
    (sums : border = true → ∀ i : Fin 4,
      (∑ x : Fin k, if (b i).testBit x.val then (-1:ℤ) else 1) = if i = 3 then 2 else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (k + if border then 1 else 0)) M := by
  let f := fun (i : Fin 4) (x : Fin k) => if (b i).testBit x.val then (-1 : ℤ) else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by
    simp only [f]
    split <;> simp
  have mulbit (p q : Bool) : (if p then (-1 : ℤ) else 1) * (if q then -1 else 1) =
      if p = q then 1 else -1 := by cases p <;> cases q <;> decide
  rw [← Fintype.card_fin k]
  refine four_blocks border (f 0) (f 1) (f 2) (f 3)
    (fun x => ⟨pm 0 x, pm 1 x, pm 2 x, pm 3 x⟩) ?_ ?_
  · intro s hs
    have h := half_period f (· = if border then -4 else 0) (by
      intro d hd le
      simp only [f, mulbit]
      exact test d hd le) s hs
    simpa only [Fin.sum_univ_four] using h
  · intro h
    exact ⟨sums h 0, sums h 1, sums h 2, sums h 3⟩

end Masks

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order156 : ∃ M, Hadamard.IsHadamard' (n := 156) M :=
  mask_certificate (k := 39) false
    ![0x744296bdd0,
      0x5044c7b042,
      0x6e2da26288,
      0x6d20c7c0e6]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order172 : ∃ M, Hadamard.IsHadamard' (n := 172) M :=
  mask_certificate (k := 43) false
    ![0x4a77c5c11ac,
      0x4a77c5c11ac,
      0x36a81b91c7a,
      0x144f58404c1]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order188 : ∃ M, Hadamard.IsHadamard' (n := 188) M :=
  mask_certificate (k := 47) false
    ![0x3b452c7607ae,
      0x2f7b38110749,
      0x3b452c89f851,
      0x5084c7110749]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order236 : ∃ M, Hadamard.IsHadamard' (n := 236) M :=
  mask_certificate (k := 59) false
    ![0x610dcba17433420,
      0x34589ef57433421,
      0x610dcba28bccbdf,
      0x4ba761097433421]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order268 : ∃ M, Hadamard.IsHadamard' (n := 268) M :=
  mask_certificate (k := 67) false
    ![0x359c281ba27ebc652,
      0x6d155eb4b811318e,
      0x638064fd84d627650,
      0x65db500c0a514cbc]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order412 : ∃ M, Hadamard.IsHadamard' (n := 412) M :=
  mask_certificate (k := 103) false
    ![0x62605a55228ef08ebb55a5f9b8,
      0x5978ca149b8153994bebbe7c4,
      0x637e497806a79fed8e16ba6e8e,
      0x71ddd7483fb36edcec863e5a1e]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order428 : ∃ M, Hadamard.IsHadamard' (n := 428) M :=
  mask_certificate (k := 107) false
    ![0x5e121f53c21158b3e8768c88682,
      0x31ef3253ea1158b3e889737797d,
      0x5e121f53c5eea74c1789737797d,
      0x4e10cdac121158b3e889737797d]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order476 : ∃ M, Hadamard.IsHadamard' (n := 476) M :=
  mask_certificate (k := 119) false
    ![0x454ba8121ae1e800be8c1bc586e59a,
      0x4dda193037dbb830c42148468672b7,
      0x7be339db6871a89b318f417e5d51a5,
      0x7372c8f9654be8ab432216fd5fc689]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order508 : ∃ M, Hadamard.IsHadamard' (n := 508) M :=
  mask_certificate (k := 127) false
    ![0x172a099c419697f17016967dc66fab16,
      0x7bcbf1deab02b2e9d9de1049de49e996,
      0x7feaf8c8ea95a595f8c88737c8378736,
      0x6ce5f876fb953e2cabced7621af84ca0]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order604 : ∃ M, Hadamard.IsHadamard' (n := 604) M :=
  mask_certificate (k := 151) false
    ![0x334f8af4227afacb7196712ca0a1bbd0ae0d32,
      0x2050cf57623e742b729250e46c3c4f70818814,
      0x6f80b34ce6bae892ac596f3b31436b4d9d03fe,
      0x52ce18bc3479bd5fd7e77006b7b2b077503e48]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order652 : ∃ M, Hadamard.IsHadamard' (n := 652) M :=
  mask_certificate (k := 163) false
    ![0x12383f66986b2a5fea77311a805ab29e69903e3b6,
      0x440d219387a8b53138934cc55ed78035f659d0602,
      0x71b161aa93c41733287bce9fe9e3ac94163fc4052,
      0x25e4f8bdfc449a87bab9aad1ff2cdd6b98f64b460]
    (by decide +kernel) (by simp)

-- Source: https://hexagonmath.org/pdf/2611.00637v1 (Appendix A, Table A2, orders 668 and 716).
-- Remove terminal padding, read bit x into position x, and put the block of sum 2 last.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order668 : ∃ M, Hadamard.IsHadamard' (n := 668) M :=
  mask_certificate (k := 166) true
    ![0x7c1cd56ea4a0496b5bb80f839aadd4b3f6d21488f,
      0x38e789eed00889f10d1a871cf13dda026ec1de5caf,
      0x2b3b9b166807032e90ca3d677372cd031f9a2de6b8,
      0x2da6ac01d3b04261b92abdb4d5a03a71f7b3c8daa8]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order716 : ∃ M, Hadamard.IsHadamard' (n := 716) M :=
  mask_certificate (k := 178) true
    ![0xbb6af86b119693b837c78e5db57c3588c4b623641c38,
      0x2ba671e1ec84689691e6a035d338f0f6414bb4b70cafe,
      0x93db90ac3d553a663ba00049edc8561ee562cce22fff,
      0x240d88a7dea8b20a9b5e273206c413ef57a6faba50ec6]
    (by decide +kernel) (by decide +kernel)

-- Source: https://arxiv.org/abs/math/0703312 (D. Ž. Đoković, pp. 1–2).
-- Unions of cosets of the subgroup generated by 39 in the four listed index sets.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order764 : ∃ M, Hadamard.IsHadamard' (n := 764) M :=
  mask_certificate (k := 191) false
    ![0x4ee921a2cbd6ea9873185259939d1ac1f505474bb0082580,
      0x4ee4efe325585b53c5edc02b9d2c13f6cf308608940e0a88,
      0x3f0d2614cefc2b02d16aeac33bf20e1670975d8b3024d04a,
      0x70a4ee50672ad90eecf785f2682f8e5f53bdf971027568c8]
    (by decide +kernel) (by simp)

-- Source: https://github.com/sagemath/sage/blob/develop/src/sage/combinat/designs/difference_family.py
-- Expand the orbits of Đoković [Djo1992c] for 219 and [Djo2008b] for 247.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order876 : ∃ M, Hadamard.IsHadamard' (n := 876) M :=
  mask_certificate (k := 219) false
    ![0x7acdf5a7af328d7a8caf0f4cc0b32fccd0f0acea14eb30a1a504ca0,
      0x546201791d2c712c9261b72174322a6ebff24c710f993b41c6fa4,
      0x5a58b1c02e4bd144d7d94409da61234101b0beb37d60e78cab5e232,
      0x36de28d1f85deae577a4b071ac2f623baaffc0105d1d8e58999797e]
    (by decide +kernel) (by simp)

-- Source: https://hexagonmath.org/pdf/2611.00637v1 (Appendix A, Table A1, order 892).
-- Place the j-th sign on the orbit of 3^j under multiplication by 3^74 modulo 223.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order892 : ∃ M, Hadamard.IsHadamard' (n := 892) M :=
  mask_certificate (k := 223) false
    ![0x54ab5b52b7f3d1228cc4d1f80bed1d830db8e1044511159f1b6c184f,
      0x1bb08815bc87707361486c4fa351474b25c220ed5bf7acba68679283,
      0x675a17e9a59c3a22c2da72227e741ba08f832a1506110dbf3ce7112b,
      0x712d0683212b6d4e444ea822259ae41d703d5ef31f74090d8e70d085]
    (by decide +kernel) (by simp)

-- Source: https://github.com/sagemath/sage/blob/develop/src/sage/combinat/t_sequences.py
-- Use the length-47 T-sequences [CRSKKY1989]. At x take the Hamilton product of
-- ( +−++−, ++−−+, +−−−−, +−−−− ) at x mod 5 and the T-vector at x mod 47.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order940 : ∃ M, Hadamard.IsHadamard' (n := 940) M :=
  mask_certificate (k := 235) false
    ![0x3f6424d33ee457821bd5c12fe556a0926c2d9839e5e3a191a4d6e4fc9fc,
      0x54a5cff62e878001cd0b44c04a510d8a4ebac636bafaaeef18c85384d3a,
      0x7116b0cbe8d5251ebf03748371b39aa3c04d3d00286ecacc8d1cb997c70,
      0x6109ac5317cd2c6ad4328ab22909d8c03c2ddee00ca9320fde79d018368]
    (by decide +kernel) (by simp)

-- Source: https://arxiv.org/abs/1511.08734 (D. Ž. Đoković and I. S. Kotsireas, §3).
-- Nonzero squares and the first family of orbits represented by J₁, K₁, L₁.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order956 : ∃ M, Hadamard.IsHadamard' (n := 956) M :=
  mask_certificate (k := 239) false
    ![0x106152817730cd1466f2a4b41f1b712707d2dab099d74cf3117eb579f7e,
      0x7f3b1ac21aaced4c2e8409c9e8bb27fc487c92605185f6c61af4db4a9c6a,
      0xd4c162c86e27c510647476e8050bb80b5d528d64d95a58e311bedef943a,
      0xa96c05906e30c1951479703c046dc22f77dc8d9ca7bd440b10e03052dd3]
    (by decide +kernel) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem order988 : ∃ M, Hadamard.IsHadamard' (n := 988) M :=
  mask_certificate (k := 247) false
    ![0xc9913aa7f252472b8a4af0b3fdd32ccb344032f0adae2b1db5b01aa3766ce,
      0x7180baa012516210358958ed7d991d47ae05a0e12c5fe3392cb09a22fef06,
      0x283033a39b6914c2af3425ab5ef33ae57ac05e1de0dcf6091f8f2fab066c0c,
      0x290b2f07eee2241b934d2b4b655ee0e21ba46804338228a783b9007b9bceaa]
    (by decide +kernel) (by simp)

/- The parent already covers 183 via q = 13. Below 251, after just that
exclusion, k ≠ 23 and the two Paley tests, only these nineteen indices remain. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem early_indices : ∀ t : Fin 251, t.val % 4 = 3 → t.val ≠ 23 → t.val ≠ 183 →
    ¬ IsPrimePow (4 * t.val - 1) → ¬ IsPrimePow (2 * t.val - 1) →
    t.val ∈ ({39, 43, 47, 59, 67, 103, 107, 119, 127, 151, 163,
      167, 179, 191, 219, 223, 235, 239, 247} : Finset ℕ) := by
  decide +kernel

theorem early_matrix {k : ℕ} (lt : k < 251) (mod4 : k % 4 = 3)
    (h23 : k ≠ 23) (h183 : k ≠ 183)
    (h4 : ¬ IsPrimePow (4 * k - 1)) (h2 : ¬ IsPrimePow (2 * k - 1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have hk := early_indices ⟨k, lt⟩ mod4 h23 h183 h4 h2
  change k ∈ ({39, 43, 47, 59, 67, 103, 107, 119, 127, 151, 163,
      167, 179, 191, 219, 223, 235, 239, 247} : Finset ℕ) at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order156
  · exact order172
  · exact order188
  · exact order236
  · exact order268
  · exact order412
  · exact order428
  · exact order476
  · exact order508
  · exact order604
  · exact order652
  · exact order668
  · exact order716
  · exact order764
  · exact order876
  · exact order892
  · exact order940
  · exact order956
  · exact order988

/- The odd case of the binary Plotkin bound, with an explicit completion.
Write the words as signs. Each column sum is odd, so its square is at least 1.
Summing the pairwise bounds gives exactly the opposite inequality. Equality
forces all distances and all column sums, and gives the missing row for free. -/
set_option maxHeartbeats 900000 in
theorem from_code {v k : ℕ} (size : v + 1 = 4 * k)
    (c : Fin v → Fin v → Bool)
    (far : ∀ i j, i ≠ j → 2 * k ≤ (univ.filter fun x => c i x ≠ c j x).card) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  let f (i x : Fin v) : ℤ := if c i x then -1 else 1
  let s (x : Fin v) := ∑ i, f i x
  let D (i j : Fin v) := ∑ x, f i x * f j x
  let B (i j : Fin v) : ℤ := (if i = j then (v : ℤ) + 1 else 0) - 1
  have lower (x : Fin v) : 1 ≤ s x ^ 2 := by
    have form : s x = (v : ℤ) - 2 * (∑ i, if c i x then (1:ℤ) else 0) := by
      have bit (p : Bool) : (if p then (-1:ℤ) else 1) = 1 - 2 * (if p then 1 else 0) := by
        cases p <;> decide
      simp only [s, f, bit, sum_sub_distrib, ← mul_sum]
      simp
    have : s x ≤ -1 ∨ 1 ≤ s x := by omega
    rcases this with h | h <;> nlinarith
  have upper (i j : Fin v) : D i j ≤ B i j := by
    have bit (p q : Bool) : (if p then (-1:ℤ) else 1) * (if q then -1 else 1) =
        1 - 2 * (if p ≠ q then 1 else 0) := by cases p <;> cases q <;> decide
    have form : D i j = (v : ℤ) - 2 * (↑(univ.filter fun x => c i x ≠ c j x).card : ℤ) := by
      simp only [D, f, bit, sum_sub_distrib, ← mul_sum, natCast_card_filter]
      simp
    rw [form]
    by_cases h : i = j
    · simp [B, h]
    · have := far i j h
      simp only [B, if_neg h]
      omega
  have rowsum (i : Fin v) : ∑ j, B i j = 1 := by
    simp [B, sum_sub_distrib]
  have exchange : ∑ x, s x ^ 2 = ∑ i, ∑ j, D i j := by
    simp only [s, sq, sum_mul, D]
    simp only [mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  have bounds : (∑ _ : Fin v, (1:ℤ)) ≤ ∑ x, s x ^ 2 :=
    sum_le_sum fun x _ => lower x
  have upperRow (i : Fin v) : ∑ j, D i j ≤ ∑ j, B i j :=
    sum_le_sum fun j _ => upper i j
  have eq : ∑ i, ∑ j, D i j = ∑ i, ∑ j, B i j := by
    apply le_antisymm (sum_le_sum fun i _ => upperRow i)
    simpa only [rowsum, ← exchange] using bounds
  have balanced (x : Fin v) : s x ^ 2 = 1 := by
    have sat : (∑ _ : Fin v, (1:ℤ)) = ∑ y, s y ^ 2 := by rw [exchange, eq]; simp only [rowsum]
    exact ((sum_eq_sum_iff_of_le (fun y _ => lower y)).mp sat x (mem_univ x)).symm
  have tight (i j : Fin v) : D i j = B i j := by
    have sat := (sum_eq_sum_iff_of_le (fun r _ => upperRow r)).mp eq i (mem_univ i)
    exact (sum_eq_sum_iff_of_le (fun t _ => upper i t)).mp sat j (mem_univ j)
  have last (i : Fin v) : ∑ x, f i x * s x = 1 := by
    simp only [s, mul_sum]
    rw [Finset.sum_comm]
    change ∑ j, D i j = 1
    simp only [tight, rowsum]
  let A : Matrix (Option (Fin v)) (Option (Fin v)) ℤ := fun i x =>
    match i, x with
    | _, none => 1
    | none, some y => -s y
    | some j, some y => f j y
  refine real_of_sign_gram (by simpa using size) A ?_ ?_
  · rintro (_ | i) (_ | x)
    · exact Or.inl rfl
    · have h := balanced x
      have : (s x - 1) * (s x + 1) = 0 := by nlinarith
      change -s x = 1 ∨ -s x = -1
      rcases mul_eq_zero.mp this with h | h <;> omega
    · exact Or.inl rfl
    · change f i x = 1 ∨ f i x = -1
      simp only [f]
      split <;> simp
  · ext (_ | i) (_ | j) <;> rw [Matrix.mul_apply, Fintype.sum_option] <;>
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    · simp [A, ← sq, balanced, add_comm]
    · simp [A, neg_mul, sum_neg_distrib, mul_comm (s _), last]
    · simp [A, mul_neg, sum_neg_distrib, last]
    · change 1 * 1 + D i j = _
      by_cases h : i = j <;> simp [tight, B, h, add_comm]

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1.H2 := by
  intro primes composites k _odd h23 _h29 h4 h2 twin _pow tower spence family h643 mod4
  by_cases lt : k < 251
  · have h183 : k ≠ 183 := by
      rintro rfl
      exact spence ⟨13, by decide +kernel, by decide, Or.inr (by decide +kernel), rfl⟩
    exact early_matrix lt mod4 h23 h183 h4 h2
  have size : 4 * k - 1 + 1 = 4 * k := by omega
  by_cases hp : k.Prime
  · obtain ⟨c, far⟩ := primes k (by omega) hp h4 h2 twin tower spence family h643 mod4
    exact from_code size c far
  · obtain ⟨c, far⟩ := composites k (by omega) hp h4 h2 twin tower spence family h643 mod4
    exact from_code size c far

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1
