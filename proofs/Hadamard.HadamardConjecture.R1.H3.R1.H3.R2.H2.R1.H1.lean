import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1

-- Step Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2.R1
-- Credit: @oskarssarns
-- H1 := ∀ k : ℕ, Odd k → 2 ≤ k → k < 167 →     ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →     ∃ M, Hadamard.IsHadamard' (n := 4*k) M

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/431e26878ca7fa39480d0c0a6bf6598f99a9e80a/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean (via LTS Wiki)
-- Credit: @koolkao for the integer constructions, correlation checks and sequence data.
/-!
# Residual Hadamard orders below 668

Adapted from the first-cases proof. We only need 24 indices, identified by
`residual_iff`. For 21 indices we use cyclic Goethals–Seidel arrays, for 81
we use the group `ZMod 9 × ZMod 9`, and for 101 and 149 we use Spence's
bordered construction. We convert the resulting integer row identities
directly to real column identities in `real_of_sign_matrix`.

The sequence data in the source come from the tables compiled in SageMath,
including Williamson quadruples (Hall, London), Djoković's supplementary
difference sets, T-sequences (Cohen et al., Kharaghani–Tayfeh-Rezaie,
Best–Djoković–Kharaghani–Ramp, Sawade, Schneider), Cooper–Wallis products,
and Spence's relative difference sets.
-/

open Matrix Finset

namespace ResidualHadamard

/-- An integer `±1` matrix `H` with `H * Hᵀ = n • 1`, `n` the number of rows. -/
def SignGram {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

/-- There is an integer Hadamard matrix of order `n`. -/
def HasSignMatrix (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, SignGram H

lemma reindex_signs {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (h : SignGram H) :
    HasSignMatrix (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨Matrix.reindex e e H, fun i j => by simpa using h.1 (e.symm i) (e.symm j), ?_⟩
  rw [Fintype.card_fin]
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  have := congrFun (congrFun h.2 (e.symm i)) (e.symm j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
  rw [this]
  simp [Matrix.smul_apply, Matrix.one_apply]

lemma cast_order {m n : ℕ} (h : m = n) (hm : HasSignMatrix m) : HasSignMatrix n := h ▸ hm

section GS

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Periodic cross-correlation. -/
def corr (f g : G → ℤ) (s : G) : ℤ := ∑ w, f w * g (w + s)

/-- Convolution. -/
def conv (f g : G → ℤ) (t : G) : ℤ := ∑ w, f w * g (t - w)

lemma sum_shift_shift (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

lemma sum_rev_rev (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

lemma sum_shift_rev (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

lemma sum_rev_shift (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

lemma corr_swap (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun w => ?_)
  simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

lemma conv_swap (f g : G → ℤ) (t : G) : conv g f t = conv f g t := by
  unfold conv
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight t)) _ _ (fun w => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [show t - (-w + t) = w by abel, show -w + t = t - w by abel]; ring

/-- The Goethals–Seidel array, entrywise, for group-developed blocks. -/
def gsE (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
    ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => d (z + x), fun x z => -c (z + x)],
    ![fun x z => -c (-z + -x), fun x z => -d (z + x), fun x z => a (z + -x), fun x z => b (z + x)],
    ![fun x z => -d (-z + -x), fun x z => c (z + x), fun x z => -b (z + x), fun x z => a (z + -x)]]

def gs (a b c d : G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun p q => gsE a b c d p.1 q.1 p.2 q.2

/-- Hypotheses on four `±1` sequences: total periodic autocorrelation vanishes off zero. -/
structure Complementary (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = 0

lemma corr_zero {f : G → ℤ} (h : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = Fintype.card G := by
  have : ∀ w, f w * f w = 1 := by
    intro w; rcases h w with h1 | h1 <;> simp [h1]
  simp only [corr, add_zero, this]
  simp

lemma autocorr_neg (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
  rw [← corr_swap]

theorem goethals_seidel [DecidableEq G] {a b c d : G → ℤ} (h : Complementary a b c d) : SignGram (gs a b c d) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨k, z⟩
    obtain ⟨ha, hb, hc, hd⟩ := h.pm (z + -x)
    obtain ⟨ha', hb', hc', hd'⟩ := h.pm (-z + -x)
    obtain ⟨_, hb'', hc'', hd''⟩ := h.pm (z + x)
    simp only [gs]
    fin_cases i <;> fin_cases k <;> simp [gsE] <;> omega
  · have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
        if s = 0 then 4 * (Fintype.card G : ℤ) else 0 := by
      intro s
      split_ifs with hs
      · subst hs
        rw [corr_zero (fun x => (h.pm x).1), corr_zero (fun x => (h.pm x).2.1),
          corr_zero (fun x => (h.pm x).2.2.1), corr_zero (fun x => (h.pm x).2.2.2)]
        ring
      · exact h.paf s hs
    ext ⟨i, x⟩ ⟨j, y⟩
    have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
      rw [← autocorr_neg]; congr 1; abel
    have ht := tot (-1 • y + x)
    have hiff : (-1 • y + x = 0) ↔ x = y := by
      constructor
      · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
      · rintro rfl; abel
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      gs, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;>
      simp only [gsE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_neg, sum_shift_shift, sum_rev_rev, sum_shift_rev, sum_rev_shift] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
        corr_swap d c, conv_swap b a, conv_swap c a, conv_swap d a, conv_swap c b, conv_swap d b,
        conv_swap d c]) <;> abel_nf
    all_goals first
      | (simp only [false_and, if_false, smul_zero, Fin.isValue]; done)
      | (simp only [key, true_and, Fin.isValue]
         by_cases hxy : x = y
         · simp only [hxy, if_true] at ht ⊢
           rw [if_pos (by abel)] at ht
           simp only [smul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
           linarith
         · simp only [hxy, if_false, smul_zero] at ht ⊢
           rw [if_neg (fun h0 => hxy (hiff.mp h0))] at ht
           linarith)

end GS

/- ### Kernel-checkable data for group-developed quadruples on `ZMod m` -/

/-- The sign encoded by bit `i` of `N` (`1` bit means `-1`). -/
def sg (N i : ℕ) : ℤ := if N.testBit i then -1 else 1

lemma sg_sign (N i : ℕ) : sg N i = 1 ∨ sg N i = -1 := by
  unfold sg; split_ifs <;> simp

/-- Partial periodic autocorrelation sums. -/
def pafR (N m s : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => pafR N m s i + sg N i * sg N ((i + s) % m)

lemma pafR_eq (N m s k : ℕ) :
    pafR N m s k = ∑ i ∈ Finset.range k, sg N i * sg N ((i + s) % m) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pafR, ih, Finset.sum_range_succ]

def tot4 (A B C D m s : ℕ) : ℤ := pafR A m s m + pafR B m s m + pafR C m s m + pafR D m s m

def allZ (A B C D m : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (tot4 A B C D m (k + 1) == 0) && allZ A B C D m k

lemma allZ_spec {A B C D m K : ℕ} (h : allZ A B C D m K = true) :
    ∀ s, 1 ≤ s → s ≤ K → tot4 A B C D m s = 0 := by
  induction K with
  | zero => intro s h1 h2; omega
  | succ K ih =>
    intro s h1 h2
    simp only [allZ, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_ge s (K + 1) with hs | hs
    · exact ih h.2 s h1 (by omega)
    · rw [show s = K + 1 by omega]; exact h.1

lemma corr_sg (N n : ℕ) (s : ZMod (n + 1)) :
    corr (fun x : ZMod (n + 1) => sg N x.val) (fun x => sg N x.val) s = pafR N (n + 1) s.val (n + 1) := by
  rw [pafR_eq, corr]
  rw [← Fin.sum_univ_eq_sum_range (fun i => sg N i * sg N ((i + s.val) % (n + 1)))]
  rfl

theorem cyclic_certificate (n A B C D : ℕ) (h : allZ A B C D (n + 1) n = true) : HasSignMatrix (4 * (n + 1)) := by
  have hq : Complementary (G := ZMod (n + 1)) (fun x => sg A x.val) (fun x => sg B x.val)
      (fun x => sg C x.val) (fun x => sg D x.val) := by
    refine ⟨fun x => ⟨sg_sign _ _, sg_sign _ _, sg_sign _ _, sg_sign _ _⟩, fun s hs => ?_⟩
    rw [corr_sg, corr_sg, corr_sg, corr_sg]
    have h1 : 1 ≤ s.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero s).mpr hs)
    have h2 : s.val ≤ n := Nat.lt_succ_iff.mp (ZMod.val_lt s)
    exact allZ_spec h s.val h1 h2
  have := reindex_signs (goethals_seidel hq)
  simpa [Fintype.card_prod, ZMod.card] using this

/- ### Data on `ZMod (a+1) × ZMod (b+1)` (used once, for order `4 · 81`) -/

def pafI (N q s1 s2 i : ℕ) (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => pafI N q s1 s2 i p j + sg N (q * i + j) * sg N (q * ((i + s1) % p) + (j + s2) % q)

def paf2 (N p q s1 s2 : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => paf2 N p q s1 s2 i + pafI N q s1 s2 i p q

lemma pafI_eq (N q s1 s2 i p k : ℕ) : pafI N q s1 s2 i p k =
    ∑ j ∈ Finset.range k, sg N (q * i + j) * sg N (q * ((i + s1) % p) + (j + s2) % q) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pafI, ih, Finset.sum_range_succ]

lemma paf2_eq (N p q s1 s2 k : ℕ) : paf2 N p q s1 s2 k = ∑ i ∈ Finset.range k,
    ∑ j ∈ Finset.range q, sg N (q * i + j) * sg N (q * ((i + s1) % p) + (j + s2) % q) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [paf2, ih, Finset.sum_range_succ, pafI_eq]

def tot2 (A B C D p q s1 s2 : ℕ) : ℤ :=
  paf2 A p q s1 s2 p + paf2 B p q s1 s2 p + paf2 C p q s1 s2 p + paf2 D p q s1 s2 p

def allZ2 (A B C D p q : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (tot2 A B C D p q ((k + 1) / q) ((k + 1) % q) == 0) && allZ2 A B C D p q k

lemma allZ2_spec {A B C D p q K : ℕ} (h : allZ2 A B C D p q K = true) :
    ∀ k, 1 ≤ k → k ≤ K → tot2 A B C D p q (k / q) (k % q) = 0 := by
  induction K with
  | zero => intro s h1 h2; omega
  | succ K ih =>
    intro s h1 h2
    simp only [allZ2, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_ge s (K + 1) with hs | hs
    · exact ih h.2 s h1 (by omega)
    · rw [show s = K + 1 by omega]; exact h.1

lemma corr_grid (N a b : ℕ) (s : ZMod (a + 1) × ZMod (b + 1)) :
    corr (fun x : ZMod (a + 1) × ZMod (b + 1) => sg N ((b + 1) * x.1.val + x.2.val))
      (fun x => sg N ((b + 1) * x.1.val + x.2.val)) s =
      paf2 N (a + 1) (b + 1) s.1.val s.2.val (a + 1) := by
  rw [paf2_eq, corr, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem grid_certificate (a b A B C D : ℕ)
    (h : allZ2 A B C D (a + 1) (b + 1) ((a + 1) * (b + 1) - 1) = true) :
    HasSignMatrix (4 * ((a + 1) * (b + 1))) := by
  have hq : Complementary (G := ZMod (a + 1) × ZMod (b + 1))
      (fun x => sg A ((b + 1) * x.1.val + x.2.val)) (fun x => sg B ((b + 1) * x.1.val + x.2.val))
      (fun x => sg C ((b + 1) * x.1.val + x.2.val)) (fun x => sg D ((b + 1) * x.1.val + x.2.val)) := by
    refine ⟨fun x => ⟨sg_sign _ _, sg_sign _ _, sg_sign _ _, sg_sign _ _⟩, fun s hs => ?_⟩
    rw [corr_grid, corr_grid, corr_grid, corr_grid]
    have h1 := ZMod.val_lt s.1
    have h2 := ZMod.val_lt s.2
    set k := (b + 1) * s.1.val + s.2.val with hk
    have hk1 : k / (b + 1) = s.1.val := by
      rw [hk, Nat.mul_add_div (Nat.succ_pos b), Nat.div_eq_of_lt h2, add_zero]
    have hk2 : k % (b + 1) = s.2.val := by
      rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    have hpos : 1 ≤ k := by
      by_contra hcon
      have h0 : k = 0 := by omega
      have e1 : s.1.val = 0 := by rw [← hk1, h0, Nat.zero_div]
      have e2 : s.2.val = 0 := by rw [← hk2, h0, Nat.zero_mod]
      apply hs
      exact Prod.ext ((ZMod.val_eq_zero _).mp e1) ((ZMod.val_eq_zero _).mp e2)
    have hle : k ≤ (a + 1) * (b + 1) - 1 := by
      have : k < (a + 1) * (b + 1) := by
        calc k = (b + 1) * s.1.val + s.2.val := hk
          _ < (b + 1) * s.1.val + (b + 1) := by omega
          _ = (b + 1) * (s.1.val + 1) := by ring
          _ ≤ (b + 1) * (a + 1) := Nat.mul_le_mul_left _ h1
          _ = (a + 1) * (b + 1) := by ring
      omega
    have := allZ2_spec h k hpos hle
    rw [hk1, hk2] at this
    exact this
  have := reindex_signs (goethals_seidel hq)
  simpa [Fintype.card_prod, ZMod.card] using this

/- ### A bordered Goethals–Seidel array (Spence 1975), for orders `4q` with `q = 101, 149` -/

section Spence

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The inner Goethals–Seidel-type array used in the bordered construction. -/
def gsV (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
    ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => -d (z + x), fun x z => c (z + x)],
    ![fun x z => -c (-z + -x), fun x z => d (z + x), fun x z => a (z + -x), fun x z => -b (z + x)],
    ![fun x z => -d (-z + -x), fun x z => -c (z + x), fun x z => b (z + x), fun x z => a (z + -x)]]

lemma gsV_prod (a b c d : G → ℤ) (i j : Fin 4) (x y : G) :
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

lemma sum_translate (f : G → ℤ) (u : G) : ∑ z, f (z + u) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

lemma sum_reflect (f : G → ℤ) (u : G) : ∑ z, f (-z + u) = ∑ z, f z :=
  Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun _ => rfl)

def TL : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 1; 1, 1, -1, 1; -1, 1, 1, 1; -1, -1, -1, 1]
def TR : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]
def BL : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, 1, -1; -1, -1, 1, 1; -1, -1, -1, -1; 1, -1, 1, -1]

/-- The bordered array. -/
def bordered (a b c d : G → ℤ) : Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ
  | .inl r, .inl l => TL r l
  | .inl r, .inr kz => TR r kz.1
  | .inr ix, .inl l => BL ix.1 l
  | .inr ix, .inr kz => gsV a b c d ix.1 kz.1 ix.2 kz.2

structure SpenceData (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = -4
  sa : ∑ x, a x = 0
  sb : ∑ x, b x = 0
  sc : ∑ x, c x = 0
  sd : ∑ x, d x = 2

theorem spence [DecidableEq G] {a b c d : G → ℤ} (h : SpenceData a b c d) : SignGram (bordered a b c d) := by
  refine ⟨?_, ?_⟩
  · rintro (r | ⟨i, x⟩) (l | ⟨k, z⟩)
    · fin_cases r <;> fin_cases l <;> simp [bordered, TL]
    · fin_cases r <;> fin_cases k <;> simp [bordered, TR]
    · fin_cases i <;> fin_cases l <;> simp [bordered, BL]
    · obtain ⟨ha, hb, hc, hd⟩ := h.pm (z + -x)
      obtain ⟨ha', hb', hc', hd'⟩ := h.pm (-z + -x)
      obtain ⟨_, hb'', hc'', hd''⟩ := h.pm (z + x)
      simp only [bordered]
      fin_cases i <;> fin_cases k <;> simp [gsV] <;> omega
  · have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 × G)) = 4 + 4 * Fintype.card G := by
      simp [Fintype.card_sum, Fintype.card_prod]
    have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
        if s = 0 then 4 * (Fintype.card G : ℤ) else -4 := by
      intro s
      split_ifs with hs
      · subst hs
        rw [corr_zero (fun x => (h.pm x).1), corr_zero (fun x => (h.pm x).2.1),
          corr_zero (fun x => (h.pm x).2.2.1), corr_zero (fun x => (h.pm x).2.2.2)]
        ring
      · exact h.paf s hs
    have hiff : ∀ x y : G, (-1 • y + x = 0) ↔ x = y := by
      intro x y
      constructor
      · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
      · rintro rfl; abel
    rw [hcard]
    ext (r | ⟨i, x⟩) (l | ⟨j, y⟩)
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq]
      fin_cases r <;> fin_cases l <;> simp [TL, TR] <;> ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.mul_sum]
      fin_cases r <;> fin_cases j <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_translate, sum_reflect, h.sa, h.sb, h.sc,
          h.sd] <;> norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.sum_mul]
      fin_cases i <;> fin_cases l <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_translate, sum_reflect, h.sa, h.sb, h.sc,
          h.sd, neg_mul, one_mul] <;> norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, bordered,
        Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, Prod.mk.injEq]
      rw [Fintype.sum_prod_type, gsV_prod]
      rw [Fin.sum_univ_four]
      by_cases hij : i = j
      · subst hij
        simp only [if_true, true_and]
        rw [tot]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos ((hiff x x).mpr rfl), if_pos rfl]
          fin_cases i <;> simp [BL]
        · rw [if_neg (fun h0 => hxy ((hiff x y).mp h0)), if_neg hxy]
          fin_cases i <;> simp [BL]
      · simp only [hij, if_false, false_and, smul_zero, add_zero]
        fin_cases i <;> fin_cases j <;> simp [BL] at hij ⊢

end Spence

def allZc (A B C D m : ℕ) (t : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => (tot4 A B C D m (k + 1) == t) && allZc A B C D m t k

lemma allZc_spec {A B C D m K : ℕ} {t : ℤ} (h : allZc A B C D m t K = true) :
    ∀ s, 1 ≤ s → s ≤ K → tot4 A B C D m s = t := by
  induction K with
  | zero => intro s h1 h2; omega
  | succ K ih =>
    intro s h1 h2
    simp only [allZc, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_ge s (K + 1) with hs | hs
    · exact ih h.2 s h1 (by omega)
    · rw [show s = K + 1 by omega]; exact h.1

def sumR (N : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => sumR N i + sg N i

lemma sumR_eq (N k : ℕ) : sumR N k = ∑ i ∈ Finset.range k, sg N i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumR, ih, Finset.sum_range_succ]

lemma sum_sg (N n : ℕ) : ∑ x : ZMod (n + 1), sg N x.val = sumR N (n + 1) := by
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem bordered_certificate (n A B C D : ℕ) (h : allZc A B C D (n + 1) (-4) n = true)
    (ha : sumR A (n + 1) = 0) (hb : sumR B (n + 1) = 0) (hc : sumR C (n + 1) = 0)
    (hd : sumR D (n + 1) = 2) : HasSignMatrix (4 + 4 * (n + 1)) := by
  have hq : SpenceData (G := ZMod (n + 1)) (fun x => sg A x.val) (fun x => sg B x.val)
      (fun x => sg C x.val) (fun x => sg D x.val) := by
    refine ⟨fun x => ⟨sg_sign _ _, sg_sign _ _, sg_sign _ _, sg_sign _ _⟩, fun s hs => ?_,
      by rw [sum_sg, ha], by rw [sum_sg, hb], by rw [sum_sg, hc], by rw [sum_sg, hd]⟩
    rw [corr_sg, corr_sg, corr_sg, corr_sg]
    have h1 : 1 ≤ s.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero s).mpr hs)
    have h2 : s.val ≤ n := Nat.lt_succ_iff.mp (ZMod.val_lt s)
    exact allZc_spec h s.val h1 h2
  have := reindex_signs (spence hq)
  simpa [Fintype.card_sum, Fintype.card_prod, ZMod.card] using this

/- Data for the 24 odd residual indices. Each numeric certificate is checked in Lean. -/

/-- Goethals–Seidel, data: will. -/
theorem order_23 : HasSignMatrix (4 * 23) := cast_order (by norm_num) (cyclic_certificate 22
  3909084
  4817298
  1877304
  1146504
  (by decide +kernel))

/-- Goethals–Seidel, data: will. -/
theorem order_29 : HasSignMatrix (4 * 29) := cast_order (by norm_num) (cyclic_certificate 28
  120974136
  389286714
  39587472
  228725100
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_39 : HasSignMatrix (4 * 39) := cast_order (by norm_num) (cyclic_certificate 38
  499333381584
  344751321154
  473212019336
  468701397222
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_43 : HasSignMatrix (4 * 43) := cast_order (by norm_num) (cyclic_certificate 42
  5117392458156
  5117392458156
  3755977809018
  1395688473793
  (by decide +kernel))

/-- Goethals–Seidel, data: tseq. -/
theorem order_47 : HasSignMatrix (4 * 47) := cast_order (by norm_num) (cyclic_certificate 46
  65168284714926
  52206268122953
  65168286021713
  88531205687113
  (by decide +kernel))

/-- Goethals–Seidel, data: tseq. -/
theorem order_59 : HasSignMatrix (4 * 59) := cast_order (by norm_num) (cyclic_certificate 58
  437091855667246112
  235746216561030177
  437091855960427487
  340714535449211937
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_65 : HasSignMatrix (4 * 65) := cast_order (by norm_num) (cyclic_certificate 64
  32374889200631854576
  12701519162707093890
  784179586197400812
  6709323671786651200
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_67 : HasSignMatrix (4 * 67) := cast_order (by norm_num) (cyclic_certificate 66
  61808106872519771730
  7860292854920327566
  114717466348671366736
  7339548030373285052
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_73 : HasSignMatrix (4 * 73) := cast_order (by norm_num) (cyclic_certificate 72
  9042599403342592790176
  1715294641098217138176
  8094605636775596943008
  23389805723951640927
  (by decide +kernel))

theorem order_81 : HasSignMatrix (4 * 81) := grid_certificate 8 8
  630468148537486398168526
  1226581758506390952120905
  232077170398846333815429
  2068856789973291790370563
  (by decide +kernel)

/-- Goethals–Seidel, data: tseq. -/
theorem order_89 : HasSignMatrix (4 * 89) := cast_order (by norm_num) (cyclic_certificate 88
  113974647585430478000108224
  421700132593588082370006335
  113974647201934702312279359
  197269887432597830407146815
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_93 : HasSignMatrix (4 * 93) := cast_order (by norm_num) (cyclic_certificate 92
  2598311555733345003793503866
  3997333041610256279656339788
  9791329286632119855180460524
  5606887207705569911202946152
  (by decide +kernel))

theorem order_101 : HasSignMatrix (4 * 101) := cast_order (by norm_num) (bordered_certificate 99
  410811836209302887598968423125
  24395363851291877618874379350
  24395363851294129418688064596
  55674014173602952415937886624
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_103 : HasSignMatrix (4 * 103) := cast_order (by norm_num) (cyclic_certificate 102
  7794179692703159759099620882872
  443043060329971472411804821444
  7882672018541227811069763415694
  9021438811519065711278011865630
  (by decide +kernel))

/-- Goethals–Seidel, data: tseq. -/
theorem order_107 : HasSignMatrix (4 * 107) := cast_order (by norm_num) (cyclic_certificate 106
  119248894060070021979558352815746
  63299323569783054129665832089981
  119248894061210615305632627521917
  98959953258289715935848051472765
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_109 : HasSignMatrix (4 * 109) := cast_order (by norm_num) (cyclic_certificate 108
  123459675551352000816092535023078
  133430319674679116411051224115224
  441819033027258125526959733944914
  230730465453557616443923388797274
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_113 : HasSignMatrix (4 * 113) := cast_order (by norm_num) (cyclic_certificate 112
  3344197861305871323060357997126506
  7986437295470406459173996972920784
  4990453293018079577299979729491238
  9291803127227728181044594075947476
  (by decide +kernel))

/-- Goethals–Seidel, data: cw7x17. -/
theorem order_119 : HasSignMatrix (4 * 119) := cast_order (by norm_num) (cyclic_certificate 118
  359802979893708438310212668804752794
  404230419027649635635704678547092151
  643261204488558214325666905744822693
  599442256243051743344440642480621193
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_127 : HasSignMatrix (4 * 127) := cast_order (by norm_num) (cyclic_certificate 126
  30790515292689894969866990722818747158
  164553985446118980021128635465599674774
  170031998885396078193270883716963993398
  144750698989741433121040559526395792544
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_133 : HasSignMatrix (4 * 133) := cast_order (by norm_num) (cyclic_certificate 132
  7942647804560016447713734847576855692612
  6380609705683622259289542672990016437768
  1403403954254707772143955877925547868370
  8097323306954330336317689630496586843542
  (by decide +kernel))

theorem order_149 : HasSignMatrix (4 * 149) := cast_order (by norm_num) (bordered_certificate 147
  353024592154045679079155997483901472280655105
  24758326043423676451150098424897699664054550
  24758326043423676451187877356760656825764116
  60230286346533571983165205272000523227290024
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_151 : HasSignMatrix (4 * 151) := cast_order (by norm_num) (cyclic_certificate 150
  1144267159190969317896070117456432421177003314
  720663383830420833255545847144864618580641812
  2486594102399190239895960764092477504680166398
  1846614654125591630493096650747539574244785736
  (by decide +kernel))

/-- Goethals–Seidel, data: cw9x17. -/
theorem order_153 : HasSignMatrix (4 * 153) := cast_order (by norm_num) (cyclic_certificate 152
  4099740666797090884077736836929091454289979290
  5011548844889436015451228469271824981868088395
  605884980572856658443354005787406617452730057
  1700890339459985114906209909947831493758352665
  (by decide +kernel))

/-- Goethals–Seidel, data: skew. -/
theorem order_163 : HasSignMatrix (4 * 163) := cast_order (by norm_num) (cyclic_certificate 162
  1664259177461776699951958694591402940219036787638
  6216067312173878904540994703258213788490468754946
  10385147151030179519217636758261853422182935052370
  3461422350741554151044530629799274536264528082016
  (by decide +kernel))

/-- Transposing turns the certified row products into the required column products.
Casting from integers preserves both signs and the finite dot products. -/
theorem real_of_sign_matrix {n : ℕ} (h : HasSignMatrix n) :
    ∃ M, Hadamard.IsHadamard' (n := n) M := by
  obtain ⟨H, signs, gram⟩ := h
  refine ⟨fun i j => (H j i : ℝ), ?_, ?_⟩
  · intro i j
    rcases signs j i with h | h <;> simp [h]
  · ext i j
    change (∑ l : Fin n, (H i l : ℝ) * (H j l : ℝ)) = (n : Matrix (Fin n) (Fin n) ℝ) i j
    have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => (A i j : ℝ)) gram
    by_cases h : i = j <;>
      simpa [Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.natCast_apply, h] using hij

def residualIndices : Finset ℕ :=
  {23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93,
   101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163}

/- Check both directions of the list of residual orders, including the endpoints. -/
set_option maxRecDepth 4096 in
theorem residual_iff : ∀ k : Fin 167,
    (Odd k.val ∧ 2 ≤ k.val ∧ ¬ IsPrimePow (4 * k.val - 1) ∧ ¬ IsPrimePow (2 * k.val - 1)) ↔
      k.val ∈ residualIndices := by
  decide +kernel

theorem residual_matrix {k : ℕ} (hk : k ∈ residualIndices) : HasSignMatrix (4 * k) := by
  simp only [residualIndices, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order_23
  · exact order_29
  · exact order_39
  · exact order_43
  · exact order_47
  · exact order_59
  · exact order_65
  · exact order_67
  · exact order_73
  · exact order_81
  · exact order_89
  · exact order_93
  · exact order_101
  · exact order_103
  · exact order_107
  · exact order_109
  · exact order_113
  · exact order_119
  · exact order_127
  · exact order_133
  · exact order_149
  · exact order_151
  · exact order_153
  · exact order_163

end ResidualHadamard

open ResidualHadamard

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1.H1 := by
  intro k hodd hlo hhi hfour htwo
  have hk : k ∈ residualIndices := (residual_iff ⟨k, hhi⟩).mp ⟨hodd, hlo, hfour, htwo⟩
  exact real_of_sign_matrix (residual_matrix hk)
