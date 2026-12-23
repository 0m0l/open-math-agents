import OMAReductions.R_oeis_a007299_R2_H1_R1

-- Uses the constructions and certificates from @AlexZander-666, #184863,
-- proofs/oeis-a007299.R2.H1.lean. Specialize the Miyamoto inputs separately
-- and certify only the residual indices for this interval.
-- Adapted from these merged open-math-agents main files, under Apache-2.0:
-- proofs/Hadamard.HadamardConjecture.variants.first_cases.lean, credit @koolkao;
-- proofs/Hadamard.HadamardConjecture.variants.167.lean;
-- reductions/Hadamard.HadamardConjecture.R2.lean, credit @RequirePants.
-- Main snapshot: 15a200a6aec853255730f276e1325bd6a72ac4db.
-- Numeric certificates: Hadamard Matrix Explorer v64, December 2026,
-- https://www.math74.com/Hadamard/Data/Hadamard-Data.zip
-- New orders: Claude, with Erisa Hasani, Abhinav Nellore and Rachel Ward,
-- https://hexagonmath.org/2611.00637v1, CC0 1.0.

-- Adapted from main proofs/Hadamard.HadamardConjecture.variants.first_cases.lean
-- Original credit: @koolkao. Licensed under Apache-2.0.

open Matrix Finset
namespace LTSHad
def IsHad {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

/-- There is an integer Hadamard matrix of order `n`. -/
def HexI (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHad H

lemma hexI_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (h : IsHad H) :
    HexI (Fintype.card ι) := by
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

lemma hexI_congr {m n : ℕ} (h : m = n) (hm : HexI m) : HexI n := h ▸ hm

section GS

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Periodic cross-correlation. -/
def corr (f g : G → ℤ) (s : G) : ℤ := ∑ w, f w * g (w + s)

/-- Convolution. -/
def conv (f g : G → ℤ) (t : G) : ℤ := ∑ w, f w * g (t - w)

lemma sumS1 (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

lemma sumS2 (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

lemma sumS3 (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

lemma sumS4 (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

lemma corr_swap (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun w => ?_)
  simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

lemma conv_comm (f g : G → ℤ) (t : G) : conv g f t = conv f g t := by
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
structure GSQuad (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = 0

lemma corr_self_zero {f : G → ℤ} (h : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = Fintype.card G := by
  have : ∀ w, f w * f w = 1 := by
    intro w; rcases h w with h1 | h1 <;> simp [h1]
  simp only [corr, add_zero, this]
  simp

lemma corr_self_neg (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
  rw [← corr_swap]

theorem gs_isHad {a b c d : G → ℤ} (h : GSQuad a b c d) : IsHad (gs a b c d) := by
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
        rw [corr_self_zero (fun x => (h.pm x).1), corr_self_zero (fun x => (h.pm x).2.1),
          corr_self_zero (fun x => (h.pm x).2.2.1), corr_self_zero (fun x => (h.pm x).2.2.2)]
        ring
      · exact h.paf s hs
    ext ⟨i, x⟩ ⟨j, y⟩
    have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
      rw [← corr_self_neg]; congr 1; abel
    have ht := tot (-1 • y + x)
    have hiff : (-1 • y + x = 0) ↔ x = y := by
      constructor
      · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
      · rintro rfl; abel
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      gs, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;>
      simp only [gsE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_neg, sumS1, sumS2, sumS3, sumS4] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
        corr_swap d c, conv_comm b a, conv_comm c a, conv_comm d a, conv_comm c b, conv_comm d b,
        conv_comm d c]) <;> abel_nf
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
def sg (N i : ℕ) : ℤ := if N.testBit i then -1 else 1

lemma sg_pm (N i : ℕ) : sg N i = 1 ∨ sg N i = -1 := by
  unfold sg; split_ifs <;> simp

section Spence

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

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
    rw [← corr_self_neg]; congr 1; abel
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [gsV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
      Finset.sum_neg_distrib, neg_neg, sumS1, sumS2, sumS3, sumS4] <;>
    (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
      corr_swap d c, conv_comm b a, conv_comm c a, conv_comm d a, conv_comm c b, conv_comm d b,
      conv_comm d c]) <;> abel_nf <;> (try simp only [key]) <;>
    (try simp only [Fin.isValue, if_true, if_false, ite_true, ite_false, ↓reduceIte]) <;> abel

lemma sum_comp_add (f : G → ℤ) (u : G) : ∑ z, f (z + u) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

lemma sum_comp_neg_add (f : G → ℤ) (u : G) : ∑ z, f (-z + u) = ∑ z, f z :=
  Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun _ => rfl)

def TL : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 1; 1, 1, -1, 1; -1, 1, 1, 1; -1, -1, -1, 1]
def TR : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]
def BL : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, 1, -1; -1, -1, 1, 1; -1, -1, -1, -1; 1, -1, 1, -1]

/-- The bordered array. -/
def spenceM (a b c d : G → ℤ) : Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ
  | .inl r, .inl l => TL r l
  | .inl r, .inr kz => TR r kz.1
  | .inr ix, .inl l => BL ix.1 l
  | .inr ix, .inr kz => gsV a b c d ix.1 kz.1 ix.2 kz.2

structure SpenceQuad (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = -4
  sa : ∑ x, a x = 0
  sb : ∑ x, b x = 0
  sc : ∑ x, c x = 0
  sd : ∑ x, d x = 2

theorem spence_isHad {a b c d : G → ℤ} (h : SpenceQuad a b c d) : IsHad (spenceM a b c d) := by
  refine ⟨?_, ?_⟩
  · rintro (r | ⟨i, x⟩) (l | ⟨k, z⟩)
    · fin_cases r <;> fin_cases l <;> simp [spenceM, TL]
    · fin_cases r <;> fin_cases k <;> simp [spenceM, TR]
    · fin_cases i <;> fin_cases l <;> simp [spenceM, BL]
    · obtain ⟨ha, hb, hc, hd⟩ := h.pm (z + -x)
      obtain ⟨ha', hb', hc', hd'⟩ := h.pm (-z + -x)
      obtain ⟨_, hb'', hc'', hd''⟩ := h.pm (z + x)
      simp only [spenceM]
      fin_cases i <;> fin_cases k <;> simp [gsV] <;> omega
  · have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 × G)) = 4 + 4 * Fintype.card G := by
      simp [Fintype.card_sum, Fintype.card_prod]
    have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
        if s = 0 then 4 * (Fintype.card G : ℤ) else -4 := by
      intro s
      split_ifs with hs
      · subst hs
        rw [corr_self_zero (fun x => (h.pm x).1), corr_self_zero (fun x => (h.pm x).2.1),
          corr_self_zero (fun x => (h.pm x).2.2.1), corr_self_zero (fun x => (h.pm x).2.2.2)]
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
        Fintype.sum_prod_type, spenceM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq]
      fin_cases r <;> fin_cases l <;> simp [TL, TR] <;> ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, spenceM, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.mul_sum]
      fin_cases r <;> fin_cases j <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_comp_add, sum_comp_neg_add, h.sa, h.sb, h.sc,
          h.sd] <;> norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, spenceM, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.sum_mul]
      fin_cases i <;> fin_cases l <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_comp_add, sum_comp_neg_add, h.sa, h.sb, h.sc,
          h.sd, neg_mul, one_mul] <;> norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, spenceM,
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

end LTSHad

-- Adapted from main proofs/Hadamard.HadamardConjecture.variants.167.lean
-- Licensed under Apache-2.0. Additional packed cyclic certificate lemmas by this task.

namespace LTSHad
open scoped BigOperators
open Finset
def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => 1024 * spread n (a / 2) + a % 2

def distBits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => distBits n (a / 2) (b / 2) + (if a % 2 = b % 2 then 0 else 1)

theorem dist_le (n a b : ℕ) : distBits n a b ≤ n := by
  induction n generalizing a b with
  | zero => simp [distBits]
  | succ n ih =>
    have := ih (a / 2) (b / 2)
    simp only [distBits]
    split <;> omega

theorem certificate (n a b : ℕ) (hn : n < 1023) :
    (spread n a ^^^ spread n b) % 1023 = distBits n a b := by
  induction n generalizing a b with
  | zero => simp [spread, distBits]
  | succ n ih =>
    let x := spread (n+1) a ^^^ spread (n+1) b
    let d := if a % 2 = b % 2 then 0 else 1
    have hq : x / 1024 = spread n (a/2) ^^^ spread n (b/2) := by
      change (_ ^^^ _) / 2^10 = _
      rw [Nat.xor_div_two_pow]
      change (1024 * _ + a % 2) / 1024 ^^^ (1024 * _ + b % 2) / 1024 = _
      rw [show (1024 * spread n (a/2) + a%2) / 1024 = spread n (a/2) by omega,
          show (1024 * spread n (b/2) + b%2) / 1024 = spread n (b/2) by omega]
    have hr : x % 1024 = d := by
      change (_ ^^^ _) % 2^10 = _
      rw [Nat.xor_mod_two_pow]
      change (1024 * _ + a % 2) % 1024 ^^^ (1024 * _ + b % 2) % 1024 = _
      rw [show (1024 * spread n (a/2) + a%2) % 1024 = a%2 by omega,
          show (1024 * spread n (b/2) + b%2) % 1024 = b%2 by omega]
      dsimp [d]
      rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> rw [ha,hb] <;> decide
    have hp := ih (a/2) (b/2) (by omega)
    have hle := dist_le n (a/2) (b/2)
    have hd : d ≤ 1 := by dsimp [d]; split <;> decide
    change x % 1023 = distBits n (a/2) (b/2) + d
    rw [← hq] at hp
    omega

def signAt (a : ℕ) (i : ℕ) : ℤ := if a.testBit i then -1 else 1

theorem dotBits (n a b : ℕ) :
    ∑ i : Fin n, signAt a i * signAt b i = (n : ℤ) - 2 * distBits n a b := by
  induction n generalizing a b with
  | zero => simp [distBits]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hstep (x i : ℕ) : signAt x (i+1) = signAt (x/2) i := by
      simp only [signAt, Nat.testBit_succ]
    simp only [Fin.val_succ, hstep, ih]
    simp only [distBits, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_succ]
    simp only [signAt, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> simp [ha,hb] <;> ring
def digitMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 1024*digitMask n + 1

theorem digitMask_formula (n : ℕ) : digitMask n = (1024^n - 1) / 1023 := by
  suffices h : 1023*digitMask n + 1 = 1024^n by omega
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih, digitMask]; ring

theorem binary_witness (n a : ℕ) (h : a &&& digitMask n = a) :
    ∃ b, spread n b = a := by
  induction n generalizing a with
  | zero =>
    simp only [digitMask, Nat.and_zero] at h
    exact ⟨0, h⟩
  | succ n ih =>
    have hq := congrArg (fun x : ℕ => x / 1024) h
    change (a &&& digitMask (n+1)) / 2^10 = a / 1024 at hq
    rw [Nat.and_div_two_pow] at hq
    have hm : digitMask (n+1) / 2^10 = digitMask n := by
      change (1024*digitMask n+1)/1024 = digitMask n
      omega
    rw [hm] at hq
    obtain ⟨b,hb⟩ := ih (a/1024) hq
    have hr := congrArg (fun x : ℕ => x % 1024) h
    change (a &&& digitMask (n+1)) % 2^10 = a % 1024 at hr
    rw [Nat.and_mod_two_pow] at hr
    have hrm : digitMask (n+1) % 2^10 = 1 := by
      change (1024*digitMask n+1)%1024 = 1
      omega
    rw [hrm, Nat.and_one_is_mod] at hr
    change (a%1024)%2 = a%1024 at hr
    refine ⟨2*b + a%1024, ?_⟩
    simp only [spread]
    rw [show (2*b+a%1024)/2=b by omega, hb]
    omega

def wideSign (a i : ℕ) : ℤ := if a.testBit (10 * i) then -1 else 1

def packStep (a k : ℕ) : ℕ :=
  (a ||| (a <<< (9 * k))) &&& (((2 ^ 5120 - 1) / (2 ^ (10 * k) - 1)) * (2 ^ k - 1))

def fastPack (a : ℕ) : ℕ :=
  let a := packStep a 256
  let a := packStep a 128
  let a := packStep a 64
  let a := packStep a 32
  let a := packStep a 16
  let a := packStep a 8
  let a := packStep a 4
  let a := packStep a 2
  packStep a 1

def packedMask (n : ℕ) : ℕ := (2 ^ (10 * n) - 1) / 1023

theorem packedMask_eq (n : ℕ) : packedMask n = digitMask n := by
  rw [digitMask_formula]
  simp only [packedMask, pow_mul]
  rfl

def packedValid (n a : ℕ) : Prop := a &&& packedMask n = a

theorem spread_testBit (n a i : ℕ) (hi : i < n) :
    (spread n a).testBit (10 * i) = a.testBit i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [spread, Nat.testBit_zero, Nat.add_mod, Nat.mul_mod]
    | succ i =>
      have hi' : i < n := by omega
      rw [show 10 * (i + 1) = 10 * i + 10 by omega, Nat.testBit_add]
      change ((1024 * spread n (a / 2) + a % 2) / 1024).testBit (10 * i) = _
      rw [show (1024 * spread n (a / 2) + a % 2) / 1024 = spread n (a / 2) by omega,
        ih (a / 2) i hi', Nat.testBit_succ]

theorem spread_bound (n a : ℕ) : spread n a < 1024 ^ n := by
  induction n generalizing a with
  | zero => simp [spread]
  | succ n ih =>
    have h := ih (a / 2)
    have hmod : a % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [spread, pow_succ]
    omega

theorem packed_bound (n a : ℕ) (h : a &&& digitMask n = a) : a < 2 ^ (10 * n) := by
  obtain ⟨b, hb⟩ := binary_witness n a h
  rw [← hb, pow_mul]
  exact spread_bound n b

theorem wide_dot (n a b : ℕ) (hn : n < 1023)
    (ha : a &&& digitMask n = a) (hb : b &&& digitMask n = b) :
    (∑ i : Fin n, wideSign a i.val * wideSign b i.val) =
      (n : ℤ) - 2 * (((a ^^^ b) % 1023 : ℕ) : ℤ) := by
  obtain ⟨x, hx⟩ := binary_witness n a ha
  obtain ⟨y, hy⟩ := binary_witness n b hb
  have hd := dotBits n x y
  have hs (z : ℕ) (i : Fin n) : wideSign (spread n z) i.val = signAt z i.val := by
    simp only [wideSign, signAt, spread_testBit n z i.val i.isLt]
  rw [← hx, ← hy]
  simp only [hs]
  rw [hd, certificate n x y hn]

def packedRot (n a s : ℕ) : ℕ :=
  (a >>> (10 * s)) ||| ((a % 2 ^ (10 * s)) <<< (10 * (n - s)))

theorem packedRot_testBit (n a s i : ℕ) (ha : a < 2 ^ (10 * n))
    (hs : s < n) (hi : i < n) :
    (packedRot n a s).testBit (10 * i) = a.testBit (10 * ((i + s) % n)) := by
  simp only [packedRot, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases h : i + s < n
  · have he : ¬10 * i ≥ 10 * (n - s) := by omega
    simp only [he, decide_false, Bool.false_and, Bool.or_false, Nat.mod_eq_of_lt h]
    congr 1
    omega
  · have hge : 10 * i ≥ 10 * (n - s) := by omega
    have hlt : 10 * i - 10 * (n - s) < 10 * s := by omega
    have ht : a.testBit (10 * s + 10 * i) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : (i + s) % n = i + s - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ht, hge, decide_true, Bool.true_and, hlt, Bool.false_or, hmod]
    congr 1
    omega

theorem wideSign_rot (n a s i : ℕ) (ha : a &&& digitMask n = a)
    (hs : s < n) (hi : i < n) :
    wideSign (packedRot n a s) i = wideSign a ((i + s) % n) := by
  unfold wideSign
  rw [packedRot_testBit n a s i (packed_bound n a ha) hs hi]

def packedDot (n a b : ℕ) : ℤ := (n : ℤ) - 2 * (((a ^^^ b) % 1023 : ℕ) : ℤ)

def cyclicCheck (n a b c d : ℕ) (target : ℤ) : Prop :=
  packedValid n a ∧ packedValid n b ∧ packedValid n c ∧ packedValid n d ∧
  ∀ s : Fin n, 0 < s.val →
    packedValid n (packedRot n a s.val) ∧ packedValid n (packedRot n b s.val) ∧
    packedValid n (packedRot n c s.val) ∧ packedValid n (packedRot n d s.val) ∧
    packedDot n a (packedRot n a s.val) + packedDot n b (packedRot n b s.val) +
      packedDot n c (packedRot n c s.val) + packedDot n d (packedRot n d s.val) = target

theorem wideSign_pm (a i : ℕ) : wideSign a i = 1 ∨ wideSign a i = -1 := by
  unfold wideSign
  split <;> simp

theorem wide_sum (n a : ℕ) (hn : n < 1023) (ha : packedValid n a) :
    (∑ i : Fin n, wideSign a i.val) = packedDot n a 0 := by
  have ha' : a &&& digitMask n = a := by simpa only [packedValid, packedMask_eq] using ha
  have h := wide_dot n a 0 hn ha' (by simp)
  simpa only [wideSign, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, mul_one,
    packedDot] using h

def packedRow (q a i : ℕ) : ℕ :=
  (a >>> (10 * (i * q))) % 2 ^ (10 * q)

theorem wideSign_row (q a i j : ℕ) (hj : j < q) :
    wideSign (packedRow q a i) j = wideSign a (i * q + j) := by
  unfold wideSign packedRow
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [show 10 * j < 10 * q by omega, decide_true, Bool.true_and]
  rw [show 10 * (i * q) + 10 * j = 10 * (i * q + j) by omega]

def gridCheck (p q a b c d : ℕ) : Prop :=
  (∀ i : Fin p,
    packedValid q (packedRow q a i.val) ∧ packedValid q (packedRow q b i.val) ∧
    packedValid q (packedRow q c i.val) ∧ packedValid q (packedRow q d i.val)) ∧
  (∀ s : Fin q, ∀ i : Fin p,
    packedValid q (packedRot q (packedRow q a i.val) s.val) ∧
    packedValid q (packedRot q (packedRow q b i.val) s.val) ∧
    packedValid q (packedRot q (packedRow q c i.val) s.val) ∧
    packedValid q (packedRot q (packedRow q d i.val) s.val)) ∧
  (∀ s : Fin p, ∀ t : Fin q, s.val ≠ 0 ∨ t.val ≠ 0 →
    (∑ i : Fin p,
      (packedDot q (packedRow q a i.val) (packedRot q (packedRow q a ((i.val + s.val) % p)) t.val) +
      packedDot q (packedRow q b i.val) (packedRot q (packedRow q b ((i.val + s.val) % p)) t.val) +
      packedDot q (packedRow q c i.val) (packedRot q (packedRow q c ((i.val + s.val) % p)) t.val) +
      packedDot q (packedRow q d i.val) (packedRot q (packedRow q d ((i.val + s.val) % p)) t.val))) = 0)

end LTSHad

namespace LTSHad
open Finset
open scoped BigOperators

theorem packed_correlation (n a : ℕ) (s : ZMod (n + 1)) (hn : n + 1 < 1023)
    (ha : packedValid (n + 1) a) (hr : packedValid (n + 1) (packedRot (n + 1) a s.val)) :
    corr (fun x : ZMod (n + 1) => wideSign a x.val) (fun x => wideSign a x.val) s =
      packedDot (n + 1) a (packedRot (n + 1) a s.val) := by
  have ha' : a &&& digitMask (n + 1) = a := by
    simpa only [packedValid, packedMask_eq] using ha
  have hr' : packedRot (n + 1) a s.val &&& digitMask (n + 1) = packedRot (n + 1) a s.val := by
    simpa only [packedValid, packedMask_eq] using hr
  unfold corr
  change (∑ x : Fin (n + 1), wideSign a x.val * wideSign a ((x.val + s.val) % (n + 1))) = _
  calc
    _ = ∑ x : Fin (n + 1), wideSign a x.val * wideSign (packedRot (n + 1) a s.val) x.val := by
      apply sum_congr rfl
      intro x _
      rw [wideSign_rot (n + 1) a s.val x.val ha' (ZMod.val_lt s) x.isLt]
    _ = _ := wide_dot (n + 1) a (packedRot (n + 1) a s.val) hn ha' hr'

theorem cyclicCheck_spec (n a b c d : ℕ) (target : ℤ) (hn : n + 1 < 1023)
    (h : cyclicCheck (n + 1) a b c d target) (s : ZMod (n + 1)) (hs : s ≠ 0) :
    corr (fun x : ZMod (n + 1) => wideSign a x.val) (fun x => wideSign a x.val) s +
    corr (fun x : ZMod (n + 1) => wideSign b x.val) (fun x => wideSign b x.val) s +
    corr (fun x : ZMod (n + 1) => wideSign c x.val) (fun x => wideSign c x.val) s +
    corr (fun x : ZMod (n + 1) => wideSign d x.val) (fun x => wideSign d x.val) s = target := by
  rcases h with ⟨ha, hb, hc, hd, hh⟩
  have hp : 0 < s.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero s).mpr hs)
  rcases hh ⟨s.val, ZMod.val_lt s⟩ hp with ⟨hra, hrb, hrc, hrd, he⟩
  rw [packed_correlation n a s hn ha hra, packed_correlation n b s hn hb hrb,
    packed_correlation n c s hn hc hrc, packed_correlation n d s hn hd hrd]
  exact he

theorem gs_packed (n a b c d : ℕ) (hn : n + 1 < 1023)
    (h : cyclicCheck (n + 1) (fastPack a) (fastPack b) (fastPack c) (fastPack d) 0) :
    HexI (4 * (n + 1)) := by
  have hq : GSQuad (G := ZMod (n + 1)) (fun x => wideSign (fastPack a) x.val)
      (fun x => wideSign (fastPack b) x.val) (fun x => wideSign (fastPack c) x.val)
      (fun x => wideSign (fastPack d) x.val) := by
    refine ⟨fun x => ⟨wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _⟩, ?_⟩
    exact cyclicCheck_spec n _ _ _ _ 0 hn h
  have hh := hexI_of_isHad (gs_isHad hq)
  simpa [Fintype.card_prod, ZMod.card] using hh

theorem spence_packed (n a b c d : ℕ) (hn : n + 1 < 1023)
    (h : cyclicCheck (n + 1) (fastPack a) (fastPack b) (fastPack c) (fastPack d) (-4))
    (ha : packedDot (n + 1) (fastPack a) 0 = 0)
    (hb : packedDot (n + 1) (fastPack b) 0 = 0)
    (hc : packedDot (n + 1) (fastPack c) 0 = 0)
    (hd : packedDot (n + 1) (fastPack d) 0 = 2) : HexI (4 + 4 * (n + 1)) := by
  have hq : SpenceQuad (G := ZMod (n + 1)) (fun x => wideSign (fastPack a) x.val)
      (fun x => wideSign (fastPack b) x.val) (fun x => wideSign (fastPack c) x.val)
      (fun x => wideSign (fastPack d) x.val) := by
    refine ⟨fun x => ⟨wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _⟩,
      cyclicCheck_spec n _ _ _ _ (-4) hn h, ?_, ?_, ?_, ?_⟩
    · exact (wide_sum (n + 1) (fastPack a) hn h.1).trans ha
    · exact (wide_sum (n + 1) (fastPack b) hn h.2.1).trans hb
    · exact (wide_sum (n + 1) (fastPack c) hn h.2.2.1).trans hc
    · exact (wide_sum (n + 1) (fastPack d) hn h.2.2.2.1).trans hd
  have hh := hexI_of_isHad (spence_isHad hq)
  simpa [Fintype.card_sum, Fintype.card_prod, ZMod.card] using hh

theorem packed_grid_correlation (p q a : ℕ) (s : ZMod (p + 1) × ZMod (q + 1))
    (hq : q + 1 < 1023)
    (ha : ∀ i : Fin (p + 1), packedValid (q + 1) (packedRow (q + 1) a i.val))
    (hr : ∀ t : Fin (q + 1), ∀ i : Fin (p + 1),
      packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) a i.val) t.val)) :
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) =>
      wideSign a (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign a (x.1.val * (q + 1) + x.2.val)) s =
      ∑ i : Fin (p + 1), packedDot (q + 1) (packedRow (q + 1) a i.val)
        (packedRot (q + 1) (packedRow (q + 1) a ((i.val + s.1.val) % (p + 1))) s.2.val) := by
  unfold corr
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
    wideSign a (i.val * (q + 1) + j.val) *
      wideSign a (((i.val + s.1.val) % (p + 1)) * (q + 1) + (j.val + s.2.val) % (q + 1))) = _
  apply sum_congr rfl
  intro i _
  let ri : Fin (p + 1) := ⟨(i.val + s.1.val) % (p + 1), Nat.mod_lt _ (by omega)⟩
  have hia : packedRow (q + 1) a i.val &&& digitMask (q + 1) = packedRow (q + 1) a i.val := by
    simpa only [packedValid, packedMask_eq] using ha i
  have hra : packedRow (q + 1) a ri.val &&& digitMask (q + 1) = packedRow (q + 1) a ri.val := by
    simpa only [packedValid, packedMask_eq] using ha ri
  have hrot : packedRot (q + 1) (packedRow (q + 1) a ri.val) s.2.val &&& digitMask (q + 1) =
      packedRot (q + 1) (packedRow (q + 1) a ri.val) s.2.val := by
    simpa only [packedValid, packedMask_eq] using hr ⟨s.2.val, ZMod.val_lt s.2⟩ ri
  calc
    _ = ∑ j : Fin (q + 1), wideSign (packedRow (q + 1) a i.val) j.val *
        wideSign (packedRot (q + 1) (packedRow (q + 1) a ri.val) s.2.val) j.val := by
      apply sum_congr rfl
      intro j _
      rw [wideSign_rot (q + 1) _ s.2.val j.val hra (ZMod.val_lt s.2) j.isLt,
        wideSign_row (q + 1) a i.val j.val j.isLt,
        wideSign_row (q + 1) a ri.val ((j.val + s.2.val) % (q + 1)) (Nat.mod_lt _ (by omega))]
    _ = _ := wide_dot (q + 1) _ _ hq hia hrot

theorem gridCheck_spec (p q a b c d : ℕ) (hq : q + 1 < 1023)
    (h : gridCheck (p + 1) (q + 1) a b c d)
    (s : ZMod (p + 1) × ZMod (q + 1)) (hs : s ≠ 0) :
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign a (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign a (x.1.val * (q + 1) + x.2.val)) s +
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign b (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign b (x.1.val * (q + 1) + x.2.val)) s +
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign c (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign c (x.1.val * (q + 1) + x.2.val)) s +
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign d (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign d (x.1.val * (q + 1) + x.2.val)) s = 0 := by
  rcases h with ⟨hv, hr, hh⟩
  have hp : s.1.val ≠ 0 ∨ s.2.val ≠ 0 := by
    by_contra! he
    exact hs (Prod.ext ((ZMod.val_eq_zero s.1).mp he.1) ((ZMod.val_eq_zero s.2).mp he.2))
  have he := hh ⟨s.1.val, ZMod.val_lt s.1⟩ ⟨s.2.val, ZMod.val_lt s.2⟩ hp
  rw [packed_grid_correlation p q a s hq (fun i => (hv i).1) (fun t i => (hr t i).1),
    packed_grid_correlation p q b s hq (fun i => (hv i).2.1) (fun t i => (hr t i).2.1),
    packed_grid_correlation p q c s hq (fun i => (hv i).2.2.1) (fun t i => (hr t i).2.2.1),
    packed_grid_correlation p q d s hq (fun i => (hv i).2.2.2) (fun t i => (hr t i).2.2.2)]
  simpa only [sum_add_distrib] using he

theorem gs2_packed (p q a b c d : ℕ) (hq : q + 1 < 1023)
    (h : gridCheck (p + 1) (q + 1) (fastPack a) (fastPack b) (fastPack c) (fastPack d)) :
    HexI (4 * ((p + 1) * (q + 1))) := by
  have hquad : GSQuad (G := ZMod (p + 1) × ZMod (q + 1))
      (fun x => wideSign (fastPack a) (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign (fastPack b) (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign (fastPack c) (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign (fastPack d) (x.1.val * (q + 1) + x.2.val)) := by
    refine ⟨fun x => ⟨wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _⟩, ?_⟩
    exact gridCheck_spec p q _ _ _ _ hq h
  have hh := hexI_of_isHad (gs_isHad hquad)
  simpa [Fintype.card_prod, ZMod.card] using hh

end LTSHad
-- Adapted from main reductions/Hadamard.HadamardConjecture.R2.lean.
-- Original credit: RequirePants; Apache-2.0.

namespace OMAHadMiyamoto

open Matrix

def IsHadR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)

def HadOrder (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, IsHadR M

lemma one_le_mul_self_of_odd {n : ℤ} (h : Odd n) : 1 ≤ n * n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have := mul_self_pos.mpr hn
  linarith

/-- **The gap is a parity condition.** A Hadamard matrix of order `n` is the same thing as an
integer matrix with `M Mᵀ = n·I` all of whose entries are odd. -/
theorem hadOrder_iff_int_odd {n : ℕ} :
    HadOrder n ↔ ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, Odd (M i j)) ∧
      M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  constructor
  · rintro ⟨M, h1, h2⟩
    have hc : ∀ i j, (if M i j = 1 then (1 : ℝ) else -1) = M i j := by
      intro i j
      rcases h1 i j with h | h
      · simp [h]
      · rw [h]; norm_num
    refine ⟨Matrix.of fun i j => if M i j = 1 then 1 else -1, fun i j => ?_, ?_⟩
    · show Odd (if M i j = 1 then (1 : ℤ) else -1)
      split_ifs
      · exact odd_one
      · exact ⟨-1, by ring⟩
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply] at this ⊢
      have key : ((∑ j, (if M i j = 1 then (1 : ℤ) else -1) * (if M k j = 1 then (1 : ℤ) else -1) :
          ℤ) : ℝ) = (((n : ℤ) * (if i = k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        push_cast
        simp only [hc]
        rw [this]
      exact_mod_cast key
  · rintro ⟨M, hodd, h2⟩
    have hrow : ∀ i, ∑ j, M i j * M i j = n := by
      intro i
      have := congrFun (congrFun h2 i) i
      simpa [Matrix.mul_apply] using this
    have hsq : ∀ i j, M i j * M i j = 1 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
        have := one_le_mul_self_of_odd (hodd i j); linarith
      have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hrow i]; simp
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
      linarith
    refine ⟨Matrix.of fun i j => (M i j : ℝ), fun i j => ?_, ?_⟩
    · rcases mul_self_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at this
      have h3 := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at h3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply]
      rw [h3]

lemma one_le_mul_self_of_ne_zero {m : ℤ} (h : m ≠ 0) : 1 ≤ m * m := by
  have h1 : 0 < m * m := mul_self_pos.mpr h
  omega

lemma four_le_mul_self_of_even {x : ℤ} (h2 : (2 : ℤ) ∣ x) (h0 : x ≠ 0) : 4 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h2
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

lemma sixteen_le_mul_self_of_four_dvd {x : ℤ} (h4 : (4 : ℤ) ∣ x) (h0 : x ≠ 0) : 16 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h4
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

/-- Classification of a column of `N`: even entries, pairwise congruent mod 4, squares summing to 16. -/
lemma four_types (w0 w1 w2 w3 : ℤ) (e0 : (2 : ℤ) ∣ w0) (e1 : (2 : ℤ) ∣ w1) (e2 : (2 : ℤ) ∣ w2)
    (e3 : (2 : ℤ) ∣ w3) (c1 : (4 : ℤ) ∣ w0 - w1) (c2 : (4 : ℤ) ∣ w0 - w2) (c3 : (4 : ℤ) ∣ w0 - w3)
    (hs : w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3 = 16) :
    (((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) ∨
    ((w0 = 2 ∨ w0 = -2) ∧ (w1 = 2 ∨ w1 = -2) ∧ (w2 = 2 ∨ w2 = -2) ∧ (w3 = 2 ∨ w3 = -2)) := by
  obtain ⟨v0, rfl⟩ := e0
  obtain ⟨v1, rfl⟩ := e1
  obtain ⟨v2, rfl⟩ := e2
  obtain ⟨v3, rfl⟩ := e3
  have hs' : v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 = 4 := by nlinarith
  have b0l : -2 ≤ v0 := by nlinarith [mul_self_nonneg (v0 + 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b0u : v0 ≤ 2 := by nlinarith [mul_self_nonneg (v0 - 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1l : -2 ≤ v1 := by nlinarith [mul_self_nonneg (v1 + 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1u : v1 ≤ 2 := by nlinarith [mul_self_nonneg (v1 - 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b2l : -2 ≤ v2 := by nlinarith [mul_self_nonneg (v2 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b2u : v2 ≤ 2 := by nlinarith [mul_self_nonneg (v2 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b3l : -2 ≤ v3 := by nlinarith [mul_self_nonneg (v3 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  have b3u : v3 ≤ 2 := by nlinarith [mul_self_nonneg (v3 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  clear hs
  interval_cases v0 <;> interval_cases v1 <;> interval_cases v2 <;> interval_cases v3 <;> omega

/-- Two columns of the second type whose inner product is divisible by 4 have the same parity. -/
lemma parity_same (w0 w1 w2 w3 x0 x1 x2 x3 p : ℤ)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (g0 : x0 = 2 ∨ x0 = -2) (g1 : x1 = 2 ∨ x1 = -2) (g2 : x2 = 2 ∨ x2 = -2) (g3 : x3 = 2 ∨ x3 = -2)
    (h : 4 * p = w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3) (hd : (4 : ℤ) ∣ p) :
    w0 * w1 * w2 * w3 = x0 * x1 * x2 * x3 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases g0 with rfl | rfl <;> rcases g1 with rfl | rfl <;>
    rcases g2 with rfl | rfl <;> rcases g3 with rfl | rfl <;> omega

lemma cubeB (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (hπ : w0 * w1 * w2 * w3 = -16 * σ) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

lemma cubeA (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : ((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;>
    rcases h with ⟨h0 | h0, h1, h2, h3⟩ | ⟨h0, h1 | h1, h2, h3⟩ | ⟨h0, h1, h2 | h2, h3⟩ |
      ⟨h0, h1, h2, h3 | h3⟩ <;>
    subst h0 h1 h2 h3 <;> omega

lemma hallHs_gram (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ * (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rcases hσ with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

section Abstract

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Extension step: fewer than four pairwise orthogonal columns can always be extended. -/
lemma extend_orth (P : Matrix κ κ ℤ) (n : ℤ) (hκ : (Fintype.card κ : ℤ) = n)
    (hdiag : ∀ a, P a a = 4) (hrow : ∀ c, ∑ j, P c j * P c j = 4 * n)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c)
    (T : Finset κ) (hT : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → P c c' = 0) (hne : T.Nonempty)
    (hcard : T.card < 4) : ∃ j, j ∉ T ∧ ∀ c ∈ T, P c j = 0 := by
  by_contra hcon
  push_neg at hcon
  have hcardZ : (T.card : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hcard
  have hposZ : (0 : ℤ) < T.card := by exact_mod_cast hne.card_pos
  have keyT : ∀ j ∈ T, 16 ≤ ∑ c ∈ T, P c j * P c j := by
    intro j hj
    calc (16 : ℤ) = P j j * P j j := by rw [hdiag]; norm_num
      _ ≤ ∑ c ∈ T, P c j * P c j :=
        Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hj
  have key : ∀ j, 4 * (T.card : ℤ) ≤ ∑ c ∈ T, P c j * P c j := by
    intro j
    by_cases hj : j ∈ T
    · linarith [keyT j hj]
    · obtain ⟨c0, hc0, hne0⟩ := hcon j hj
      by_cases h4 : (4 : ℤ) ∣ P c0 j
      · have : 16 ≤ P c0 j * P c0 j := sixteen_le_mul_self_of_four_dvd h4 hne0
        have h2 : P c0 j * P c0 j ≤ ∑ c ∈ T, P c j * P c j :=
          Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hc0
        linarith
      · have hall : ∀ c ∈ T, 4 ≤ P c j * P c j := by
          intro c hc
          apply four_le_mul_self_of_even (heven c j)
          intro h0
          by_cases hcc : c = c0
          · subst hcc; exact hne0 h0
          · have hcj : c ≠ j := fun h => hj (h ▸ hc)
            have hc0j : c0 ≠ j := fun h => hj (h ▸ hc0)
            have := htri c0 c j (Ne.symm hcc) hcj hc0j
            rw [hT c0 hc0 c hc (Ne.symm hcc), h0] at this
            simp at this
            exact h4 this
        calc 4 * (T.card : ℤ) = ∑ _c ∈ T, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ c ∈ T, P c j * P c j := Finset.sum_le_sum hall
  have total : ∑ j, ∑ c ∈ T, P c j * P c j = 4 * n * T.card := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, nsmul_eq_mul]
    ring
  have lower : ∑ j : κ, (4 * (T.card : ℤ) + if j ∈ T then 16 - 4 * (T.card : ℤ) else 0) ≤
      ∑ j, ∑ c ∈ T, P c j * P c j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · linarith [keyT j hj]
    · linarith [key j]
  rw [total, Finset.sum_add_distrib] at lower
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
    at lower
  rw [hκ] at lower
  nlinarith

end Abstract

lemma hallHs_row (σ : ℤ) (w : Fin 4 → ℤ) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 3 * w 3 =
      σ * w 0 + w 1 + w 2 + w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 3 * w 3 =
      σ * w 0 - w 1 + w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 3 * w 3 =
      σ * w 0 + w 1 - w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 3 * w 3 =
      σ * w 0 - w 1 - w 2 + w 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

section Abstract2

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Abstract completion: a matrix with the properties of `n I - Mᵀ M` factors as `Rᵀ R` with `R` a
`4 × n` matrix of ±1. -/
theorem exists_cube_factor (P : Matrix κ κ ℤ) (n : ℤ) (hn : 0 < n) (hκ : (Fintype.card κ : ℤ) = n)
    (hsym : ∀ a b, P a b = P b a) (hdiag : ∀ a, P a a = 4) (hsq : P * P = n • P)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c) :
    ∃ R : Matrix (Fin 4) κ ℤ, (∀ t j, R t j = 1 ∨ R t j = -1) ∧ Rᵀ * R = P := by
  have hrow : ∀ c, ∑ j, P c j * P c j = 4 * n := by
    intro c
    have h : ∑ j, P c j * P j c = n * 4 := by
      have := congrFun (congrFun hsq c) c
      simpa [Matrix.mul_apply, hdiag] using this
    calc ∑ j, P c j * P c j = ∑ j, P c j * P j c :=
          Finset.sum_congr rfl fun j _ => by rw [hsym j c]
      _ = 4 * n := by rw [h]; ring
  have hne : Nonempty κ := by
    rcases isEmpty_or_nonempty κ with h | h
    · exfalso
      have : (Fintype.card κ : ℤ) = 0 := by simp
      linarith
    · exact h
  obtain ⟨x0⟩ := hne
  have ext1 := extend_orth P n hκ hdiag hrow heven htri
  -- second column
  obtain ⟨x1, -, o1⟩ := ext1 {x0}
    (by intro c hc d hd hcd; simp at hc hd; exact absurd (hc.trans hd.symm) hcd)
    (by simp) (by simp)
  have e01 : P x0 x1 = 0 := o1 x0 (by simp)
  -- third column
  obtain ⟨x2, -, o2⟩ := ext1 {x0, x1}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  have e02 : P x0 x2 = 0 := o2 x0 (by simp)
  have e12 : P x1 x2 = 0 := o2 x1 (by simp)
  -- fourth column
  obtain ⟨x3, -, o3⟩ := ext1 {x0, x1, x2}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  have e03 : P x0 x3 = 0 := o3 x0 (by simp)
  have e13 : P x1 x3 = 0 := o3 x1 (by simp)
  have e23 : P x2 x3 = 0 := o3 x2 (by simp)
  set c : Fin 4 → κ := ![x0, x1, x2, x3] with hc
  have horth : ∀ a b, a ≠ b → P (c a) (c b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [hc, e01, e02, e12, e03, e13, e23, hsym x1 x0, hsym x2 x0, hsym x2 x1, hsym x3 x0,
          hsym x3 x1, hsym x3 x2]
  -- the matrix of the four chosen columns
  set N : Matrix κ (Fin 4) ℤ := Matrix.of fun j a => P j (c a) with hN
  have hPN : P * N = n • N := by
    ext j a
    have h := congrFun (congrFun hsq j) (c a)
    simpa [Matrix.mul_apply, hN] using h
  have hsymM : Pᵀ = P := by
    ext a b; exact hsym b a
  have hNP : Nᵀ * P = n • Nᵀ := by
    have := congrArg Matrix.transpose hPN
    rwa [Matrix.transpose_mul, hsymM, Matrix.transpose_smul] at this
  have hNN : Nᵀ * N = (4 * n) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext a b
    have h := congrFun (congrFun hsq (c a)) (c b)
    rw [Matrix.mul_apply] at h
    have e : ∀ j, P j (c a) * P j (c b) = P (c a) j * P j (c b) := fun j => by rw [hsym j (c a)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hN, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, h, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [hdiag, if_pos rfl]; ring
    · rw [horth a b hab, if_neg hab]; ring
  set Q : Matrix κ κ ℤ := (4 : ℤ) • P - N * Nᵀ with hQ
  have e1 : P * (N * Nᵀ) = n • (N * Nᵀ) := by
    rw [← Matrix.mul_assoc, hPN, Matrix.smul_mul]
  have e2 : N * Nᵀ * P = n • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, hNP, Matrix.mul_smul]
  have e3 : N * Nᵀ * (N * Nᵀ) = (4 * n) • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, hNN, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hQQ : Q * Q = (4 * n) • Q := by
    rw [hQ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsq, e1, e2, e3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQsym : ∀ j k, Q j k = Q k j := by
    intro j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [hsym j k]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hQnonneg : ∀ j, 0 ≤ Q j j := by
    intro j
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hpos : 0 ≤ ∑ k, Q j k * Q k j :=
      Finset.sum_nonneg fun k _ => by rw [hQsym k j]; exact mul_self_nonneg _
    rw [h] at hpos
    by_contra hneg
    push_neg at hneg
    nlinarith
  have htrace : ∑ j, Q j j = 0 := by
    have t1 : ∑ j, (N * Nᵀ) j j = 16 * n := by
      have := Matrix.trace_mul_comm N Nᵀ
      simp only [Matrix.trace, Matrix.diag_apply] at this
      rw [this, hNN]
      simp [Matrix.smul_apply, Fin.sum_univ_four]
      ring
    have t0 : ∀ j, Q j j = 16 - (N * Nᵀ) j j := by
      intro j
      rw [hQ, Matrix.sub_apply, Matrix.smul_apply, hdiag]
      norm_num
    rw [Finset.sum_congr rfl fun j _ => t0 j, Finset.sum_sub_distrib, t1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hκ]; ring
  have hQdiag0 : ∀ j, Q j j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQnonneg j).mp htrace j (Finset.mem_univ j)
  have hQ0 : ∀ j k, Q j k = 0 := by
    intro j k
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, hQdiag0, mul_zero] at h
    have hnn : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ Q j k * Q k j := fun k _ => by
      rw [hQsym k j]; exact mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h k (Finset.mem_univ k)
    rw [hQsym k j] at this
    exact mul_self_eq_zero.mp this
  have h4P : ∀ j k, 4 * P j k = ∑ a, N j a * N k a := by
    intro j k
    have := hQ0 j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    linarith
  -- arithmetic of a column of N
  have hNapp : ∀ j a, N j a = P j (c a) := fun j a => rfl
  have hNev : ∀ j a, (2 : ℤ) ∣ N j a := fun j a => heven j (c a)
  have hNcong : ∀ j a b, (4 : ℤ) ∣ N j a - N j b := by
    intro j a b
    rw [hNapp, hNapp]
    by_cases hab : a = b
    · subst hab; simp
    · have hcab : c a ≠ c b := fun h => by
        have := horth a b hab
        rw [h, hdiag] at this
        norm_num at this
      by_cases hja : j = c a
      · subst hja; rw [hdiag, horth a b hab]; norm_num
      · by_cases hjb : j = c b
        · subst hjb; rw [hdiag, hsym (c b) (c a), horth a b hab]; norm_num
        · have h := htri (c a) (c b) j hcab (Ne.symm hjb) (Ne.symm hja)
          rw [horth a b hab, hsym (c b) j, hsym (c a) j] at h
          have h2 := heven j (c b)
          omega
  have hNsq : ∀ j, N j 0 * N j 0 + N j 1 * N j 1 + N j 2 * N j 2 + N j 3 * N j 3 = 16 := by
    intro j
    have := h4P j j
    rw [hdiag, Fin.sum_univ_four] at this
    linarith
  have htype := fun j => four_types (N j 0) (N j 1) (N j 2) (N j 3) (hNev j 0) (hNev j 1)
    (hNev j 2) (hNev j 3) (hNcong j 0 1) (hNcong j 0 2) (hNcong j 0 3) (hNsq j)
  -- all columns of the second type have the same parity
  have hpar : ∀ j k,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) →
      ((N k 0 = 2 ∨ N k 0 = -2) ∧ (N k 1 = 2 ∨ N k 1 = -2) ∧ (N k 2 = 2 ∨ N k 2 = -2) ∧
        (N k 3 = 2 ∨ N k 3 = -2)) →
      N j 0 * N j 1 * N j 2 * N j 3 = N k 0 * N k 1 * N k 2 * N k 3 := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hc0 : ∀ i, (N i 0 = 2 ∨ N i 0 = -2) → i ≠ c 0 := by
        intro i hi h
        rw [h, hNapp, hdiag] at hi
        norm_num at hi
      have h := htri (c 0) j k (Ne.symm (hc0 j hj.1)) hjk (Ne.symm (hc0 k hk.1))
      rw [hsym (c 0) j, hsym (c 0) k, ← hNapp, ← hNapp] at h
      have hd : (4 : ℤ) ∣ P j k := by
        rcases hj.1 with e | e <;> rcases hk.1 with f | f <;> rw [e, f] at h <;> omega
      have h4 := h4P j k
      rw [Fin.sum_univ_four] at h4
      exact parity_same _ _ _ _ _ _ _ _ (P j k) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hk.1 hk.2.1
        hk.2.2.1 hk.2.2.2 h4 hd
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ j,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) → N j 0 * N j 1 * N j 2 * N j 3 = -16 * σ := by
    by_cases hex : ∃ j0, ((N j0 0 = 2 ∨ N j0 0 = -2) ∧ (N j0 1 = 2 ∨ N j0 1 = -2) ∧
        (N j0 2 = 2 ∨ N j0 2 = -2) ∧ (N j0 3 = 2 ∨ N j0 3 = -2))
    · obtain ⟨j0, hj0⟩ := hex
      have hprod : N j0 0 * N j0 1 * N j0 2 * N j0 3 = 16 ∨
          N j0 0 * N j0 1 * N j0 2 * N j0 3 = -16 := by
        obtain ⟨h0, h1, h2, h3⟩ := hj0
        rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
          rcases h3 with e3 | e3 <;> rw [e0, e1, e2, e3] <;> norm_num
      rcases hprod with hp | hp
      · exact ⟨-1, Or.inr rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
      · exact ⟨1, Or.inl rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
    · exact ⟨1, Or.inl rfl, fun j hj => absurd ⟨j, hj⟩ hex⟩
  have hcol : ∀ j,
      (σ * N j 0 + N j 1 + N j 2 + N j 3 = 4 ∨ σ * N j 0 + N j 1 + N j 2 + N j 3 = -4) ∧
      (σ * N j 0 - N j 1 + N j 2 - N j 3 = 4 ∨ σ * N j 0 - N j 1 + N j 2 - N j 3 = -4) ∧
      (σ * N j 0 + N j 1 - N j 2 - N j 3 = 4 ∨ σ * N j 0 + N j 1 - N j 2 - N j 3 = -4) ∧
      (σ * N j 0 - N j 1 - N j 2 + N j 3 = 4 ∨ σ * N j 0 - N j 1 - N j 2 + N j 3 = -4) := by
    intro j
    rcases htype j with hA | hB
    · exact cubeA σ _ _ _ _ hσ hA
    · exact cubeB σ _ _ _ _ hσ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (hσB j hB)
  -- the four new rows
  set R4 : Matrix (Fin 4) κ ℤ := (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) * Nᵀ with hR4
  have hR4app : ∀ t j, R4 t j = (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 0 * N j 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 1 * N j 1 +
      (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 2 * N j 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 3 * N j 3 := by
    intro t j
    rw [hR4, Matrix.mul_apply, Fin.sum_univ_four]
    rfl
  have hR4val : ∀ t j, R4 t j = 4 ∨ R4 t j = -4 := by
    intro t j
    obtain ⟨c0, c1, c2, c3⟩ := hcol j
    obtain ⟨r0, r1, r2, r3⟩ := hallHs_row σ (fun a => N j a)
    fin_cases t
    · change R4 0 j = 4 ∨ R4 0 j = -4
      rw [hR4app, r0]; exact c0
    · change R4 1 j = 4 ∨ R4 1 j = -4
      rw [hR4app, r1]; exact c1
    · change R4 2 j = 4 ∨ R4 2 j = -4
      rw [hR4app, r2]; exact c2
    · change R4 3 j = 4 ∨ R4 3 j = -4
      rw [hR4app, r3]; exact c3
  refine ⟨Matrix.of fun t j => R4 t j / 4, fun t j => ?_, ?_⟩
  · show R4 t j / 4 = 1 ∨ R4 t j / 4 = -1
    rcases hR4val t j with h | h <;> rw [h] <;> norm_num
  · have hR4R : ∀ t j, R4 t j = 4 * (R4 t j / 4) := by
      intro t j
      rcases hR4val t j with h | h <;> rw [h] <;> norm_num
    have hm : R4ᵀ * R4 = (4 : ℤ) • (N * Nᵀ) := by
      rw [hR4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ, hallHs_gram σ hσ, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    ext j k
    have h16 := congrFun (congrFun hm j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h16
    rw [← h4P j k] at h16
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have e2 : ∑ t, R4 t j * R4 t k = 16 * ∑ t, (R4 t j / 4) * (R4 t k / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [hR4R t j, hR4R t k]
      ring
    linarith

end Abstract2

/-- **Completion, four rows short (integer form).** -/
theorem hadOrder_of_int_partial_four {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) (hc : Fintype.card ι + 4 = n) (h4 : 4 ∣ n) :
    HadOrder n := by
  have hsq1 : ∀ i j, M i j * M i j = 1 := fun i j => by rcases h1 i j with h | h <;> simp [h]
  set P : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Mᵀ * M with hP
  have hPapp : ∀ a b, P a b = (if a = b then (n : ℤ) else 0) - ∑ r, M r a * M r b := by
    intro a b
    rw [hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcZ : (Fintype.card ι : ℤ) + 4 = n := by exact_mod_cast hc
  have h4Z : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h4
  have hn : (0 : ℤ) < n := by
    have : (0 : ℤ) ≤ Fintype.card ι := Int.natCast_nonneg _
    linarith
  have hsym : ∀ a b, P a b = P b a := by
    intro a b
    rw [hPapp, hPapp]
    congr 1
    · by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hdiag : ∀ a, P a a = 4 := by
    intro a
    rw [hPapp, if_pos rfl]
    simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hMM : Mᵀ * M * (Mᵀ * M) = (n : ℤ) • (Mᵀ * M) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hsq : P * P = (n : ℤ) • P := by
    rw [hP]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [hMM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heven : ∀ a b, (2 : ℤ) ∣ P a b := by
    intro a b
    have hs : (2 : ℤ) ∣ ∑ r, (M r a * M r b + 1) := Finset.dvd_sum fun r _ => by
      rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rw [h, g] <;> norm_num
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    rw [hPapp]
    have hn2 : (2 : ℤ) ∣ (n : ℤ) := Dvd.dvd.trans (by norm_num) h4Z
    split_ifs <;> omega
  have htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c := by
    intro a b c hab hbc hac
    have hs : (4 : ℤ) ∣ ∑ r, (M r a * M r b + M r b * M r c + M r a * M r c + 1) :=
      Finset.dvd_sum fun r _ => by
        rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rcases h1 r c with f | f <;>
          rw [h, g, f] <;> norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    rw [hPapp, hPapp, hPapp, if_neg hab, if_neg hbc, if_neg hac]
    omega
  obtain ⟨R, hR1, hR2⟩ := exists_cube_factor P n hn (by simp) hsym hdiag hsq heven htri
  -- assemble the square matrix
  set F : Matrix (ι ⊕ Fin 4) (Fin n) ℤ :=
    Matrix.of fun s j => Sum.elim (fun i => M i j) (fun t => R t j) s with hF
  have hFF : ∀ a b, ∑ s, F s a * F s b = if a = b then (n : ℤ) else 0 := by
    intro a b
    rw [Fintype.sum_sum_type]
    have hR := congrFun (congrFun hR2 a) b
    rw [Matrix.mul_apply] at hR
    simp only [Matrix.transpose_apply] at hR
    simp only [hF, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hR, hPapp]
    ring
  have hFentry : ∀ s a, F s a = 1 ∨ F s a = -1 := by
    intro s a
    rcases s with i | t
    · exact h1 i a
    · exact hR1 t a
  let e : ι ⊕ Fin 4 ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; exact hc)
  rw [hadOrder_iff_int_odd]
  refine ⟨Matrix.of fun a k => F (e.symm k) a, fun a k => ?_, ?_⟩
  · show Odd (F (e.symm k) a)
    rcases hFentry (e.symm k) a with h | h <;> rw [h]
    · exact odd_one
    · exact ⟨-1, by ring⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun s => F s a * F s b), hFF]
    split_ifs <;> simp

/-- Completion, four rows short, for an arbitrary finite column type. -/
theorem hadOrder_of_int_partial_four' {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (M : Matrix ρ κ ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ρ ρ ℤ)) (hρ : Fintype.card ρ + 4 = n)
    (hκ : Fintype.card κ = n) (h4 : 4 ∣ n) : HadOrder n := by
  let e := Fintype.equivFinOfCardEq hκ
  refine hadOrder_of_int_partial_four (M.submatrix id e.symm) (fun i j => h1 _ _) ?_ hρ h4
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h2]

theorem hadOrder_of_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (hs : Fintype.card ι = 2 * s) (U V : Matrix ι ι ℤ) (C0 : Matrix ι (Fin 4) ℤ)
    (hA : ∀ i j, U i j + V i j = 1 ∨ U i j + V i j = -1)
    (hB : ∀ i j, U i j - V i j = 1 ∨ U i j - V i j = -1)
    (hC : ∀ i t, C0 i t = 1 ∨ C0 i t = -1)
    (hV : V * Vᵀ = ((s : ℤ) + 1) • (1 : Matrix ι ι ℤ))
    (hU : (2 : ℤ) • (U * Uᵀ) + C0 * C0ᵀ = (2 * (s : ℤ) + 2) • (1 : Matrix ι ι ℤ)) :
    HadOrder (4 * s + 4) := by
  have hVe : ∀ i k, ∑ j, V i j * V k j = ((s : ℤ) + 1) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hV i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have hUe : ∀ i k, 2 * ∑ j, U i j * U k j + ∑ t, C0 i t * C0 k t =
      (2 * (s : ℤ) + 2) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hU i) k
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have same : ∀ i k, ∑ j, (U i j + V i j) * (U k j + V k j) + ∑ j, (U i j - V i j) * (U k j - V k j) =
      2 * ∑ j, U i j * U k j + 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have cross : ∀ i k, ∑ j, (U i j + V i j) * (U k j - V k j) + ∑ j, (U i j - V i j) * (U k j + V k j) =
      2 * ∑ j, U i j * U k j - 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set M : Matrix (ι ⊕ ι) (Fin 4 ⊕ (ι ⊕ ι)) ℤ := Matrix.of fun r c =>
    Sum.elim
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j + V i j) (fun j => U i j - V i j)) c)
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j - V i j) (fun j => U i j + V i j)) c) r with hM
  refine hadOrder_of_int_partial_four' M ?_ ?_ ?_ ?_ ⟨s + 1, by ring⟩
  · rintro (i | i) (t | j | j) <;> simp only [hM, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact hC i t
    · exact hA i j
    · exact hB i j
    · exact hC i t
    · exact hB i j
    · exact hA i j
  · ext r r'
    rcases r with i | i <;> rcases r' with k | k <;>
      simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero]
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
    · have h1 := cross i k
      have h2 := hUe i k
      have h3 := hVe i k
      linarith
    · have h1 := cross k i
      have h2 := hUe i k
      have h3 := hVe i k
      have e1 : ∑ j, (U i j - V i j) * (U k j + V k j) = ∑ j, (U k j + V k j) * (U i j - V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ∑ j, (U i j + V i j) * (U k j - V k j) = ∑ j, (U k j - V k j) * (U i j + V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e3 : ∑ j, U k j * U i j = ∑ j, U i j * U k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e4 : ∑ j, V k j * V i j = ∑ j, V i j * V k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
  · rw [Fintype.card_sum, hs]; ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hs]; ring

theorem exists_isHadZ_of_hadOrder {n : ℕ} (h : HadOrder n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a007299.IsHadamardMatrix H := by
  obtain ⟨M, hodd, h2⟩ := hadOrder_iff_int_odd.mp h
  refine ⟨M, ?_, h2⟩
  have hrow : ∀ i, ∑ j, M i j * M i j = n := fun i => by
    have := congrFun (congrFun h2 i) i
    simpa [Matrix.mul_apply] using this
  intro i j
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
    have := one_le_mul_self_of_odd (hodd i j); linarith
  have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hrow i]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_one_iff.mp (by linarith)

lemma int_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℤ) (n : ℤ)
    (hn : n ≠ 0) (h : K * Kᵀ = n • (1 : Matrix ι ι ℤ)) : Kᵀ * K = n • (1 : Matrix ι ι ℤ) := by
  set Kq : Matrix ι ι ℚ := K.map (Int.cast : ℤ → ℚ) with hKq
  have hq : Kq * Kqᵀ = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
    have h2 := congrArg (Int.cast : ℤ → ℚ) this
    push_cast at h2
    exact h2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h1 : Kq * (((n : ℚ)⁻¹) • Kqᵀ) = 1 := by
    rw [Matrix.mul_smul, hq, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have h2 : (((n : ℚ)⁻¹) • Kqᵀ) * Kq = 1 := mul_eq_one_comm.mp h1
  have h3 : Kqᵀ * Kq = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [Matrix.smul_mul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hnq, one_smul]
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
  have key : ((∑ k, K k i * K k j : ℤ) : ℚ) = ((n * (if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    push_cast
    exact this
  exact_mod_cast key

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section FieldChar

variable {chiZ : F → ℤ} (hchiZ : ∀ x : F, chiZ x = quadraticChar F x)

include hchiZ

lemma chiZ_cases {a : F} (ha : a ≠ 0) : chiZ a = 1 ∨ chiZ a = -1 := by
  rw [hchiZ]
  exact quadraticChar_dichotomy ha

lemma chiZ_mul_self {a : F} (ha : a ≠ 0) : chiZ a * chiZ a = 1 := by
  rcases chiZ_cases hchiZ ha with h | h <;> rw [h] <;> norm_num

lemma chiZ_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chiZ (a - y) * chiZ (b - y) = -1 := by
  simp_rw [hchiZ]
  have different : -a ≠ -b := by
    intro h
    apply hab
    simpa only [neg_neg] using congrArg (fun z : F => -z) h
  have h := OMA.R_oeis_a007299_R2.character_correlation hF (-a) (-b) different
  rw [← Equiv.sum_comp (Equiv.neg F)
    (fun y => quadraticChar F (y - -a) * quadraticChar F (y - -b))] at h
  simpa only [Equiv.neg_apply, neg_sub_neg] using h

lemma chiZ_corr_self (a : F) :
    ∑ y : F, chiZ (a - y) * chiZ (a - y) = (Fintype.card F : ℤ) - 1 := by
  simp_rw [hchiZ]
  calc
    _ = ∑ y : F, ((1 : ℤ) - if y = a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y = a
      · simp [h]
      · rw [if_neg h, sub_zero, ← sq]
        exact quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- Gram matrix of the core `𝒞 x y = χ(x - y)` on the nonzero elements. -/
lemma core_gram (hF : ringChar F ≠ 2) (x y : {x : F // x ≠ 0}) :
    ∑ z : {z : F // z ≠ 0}, chiZ (x.1 - z.1) * chiZ (y.1 - z.1) =
      if x = y then (Fintype.card F : ℤ) - 2 else -1 - chiZ x.1 * chiZ y.1 := by
  have key := Fintype.sum_eq_add_sum_subtype_ne (fun z : F => chiZ (x.1 - z) * chiZ (y.1 - z)) 0
  simp only [sub_zero] at key
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rw [chiZ_corr_self hchiZ, chiZ_mul_self hchiZ x.2] at key
    linarith
  · rw [if_neg hxy]
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [chiZ_corr hchiZ hF hne] at key
    linarith

end FieldChar

/-- **Miyamoto's theorem** (via the decoupled form): a finite field of odd order `q` and a Hadamard
matrix of order `q - 1` give a Hadamard matrix of order `4q`. -/
theorem hadOrder_miyamoto (hF : ringChar F ≠ 2) (hK : HadOrder (Fintype.card F - 1)) :
    HadOrder (4 * Fintype.card F) := by
  classical
  obtain ⟨chiZ, hchiZ⟩ : ∃ chiZ : F → ℤ, ∀ x : F, chiZ x = quadraticChar F x := ⟨_, fun _ => rfl⟩
  have hcard0 : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    simp [Fintype.card_subtype_compl]
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  set s := Fintype.card F - 1 with hs
  obtain ⟨K0, hK0e, hK0g⟩ := exists_isHadZ_of_hadOrder hK
  have hsq : (Fintype.card F : ℤ) = (s : ℤ) + 1 := by
    have : Fintype.card F = s + 1 := by omega
    exact_mod_cast this
  let e : {x : F // x ≠ 0} ≃ Fin s := Fintype.equivFinOfCardEq hcard0
  set K : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := K0.submatrix e e with hKdef
  have hKe : ∀ x y, K x y = 1 ∨ K x y = -1 := fun x y => hK0e _ _
  have hKK : K * Kᵀ = (s : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [hKdef, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hK0g]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
  -- the two matrices and the border
  set Cc : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := Matrix.of fun x y => chiZ (x.1 - y.1)
    with hCc
  have hCc_diag : ∀ x, Cc x x = 0 := fun x => by simp [hCc, hchiZ]
  have hCc_off : ∀ x y, x ≠ y → (Cc x y = 1 ∨ Cc x y = -1) := fun x y hxy => by
    have : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    simpa [hCc] using chiZ_cases hchiZ this
  have hCcG : ∀ x y, ∑ z, Cc x z * Cc y z =
      if x = y then (s : ℤ) - 1 else -1 - chiZ x.1 * chiZ y.1 := by
    intro x y
    have := core_gram hchiZ hF x y
    simp only [hCc, Matrix.of_apply]
    rw [this, hsq]
    split_ifs <;> ring
  have hs0 : s ≠ 0 := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hsZ : (s : ℤ) ≠ 0 := by exact_mod_cast hs0
  have hKtK : Kᵀ * K = (s : ℤ) • (1 : Matrix _ _ ℤ) := int_transpose_mul_self K s hsZ hKK
  set U : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks Cc 0 0 Cc with hU
  set V : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks 1 K (-Kᵀ) 1 with hV
  set C0 : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) (Fin 4) ℤ := Matrix.of fun r =>
    Sum.elim (fun x => ![1, 1, chiZ x.1, chiZ x.1]) (fun x => ![1, -1, chiZ x.1, -chiZ x.1]) r
    with hC0
  have hres := hadOrder_of_decoupled (ι := {x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) s
    (by rw [Fintype.card_sum, hcard0]; ring) U V C0 ?_ ?_ ?_ ?_ ?_
  · have e4 : 4 * s + 4 = 4 * Fintype.card F := by omega
    rwa [e4] at hres
  · -- U + V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · simpa [hU, hV] using hKe x y
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- U - V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · rcases hKe x y with h | h <;> simp [hU, hV, h]
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- C0 entries
    rintro (x | x) t <;> fin_cases t <;> rcases chiZ_cases hchiZ x.2 with h | h <;> simp [hC0, h]
  · -- V Vᵀ
    rw [hV, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hKK, hKtK, smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_smul, one_smul, add_comm]
    · abel
    · abel
    · rw [add_smul, one_smul]
  · -- 2 U Uᵀ + C0 C0ᵀ
    ext r r'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four]
    rcases r with x | x <;> rcases r' with y | y <;>
      simp only [hU, hC0, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        hCcG, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring
    · ring
    · ring
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring

end Field

theorem integer_miyamoto (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (hK : ∃ K : Matrix (Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1)) ℤ,
      OMA.S_oeis_a007299.IsHadamardMatrix K) :
    ∃ H : Matrix (Fin (4 * Fintype.card F)) (Fin (4 * Fintype.card F)) ℤ,
      OMA.S_oeis_a007299.IsHadamardMatrix H := by
  apply exists_isHadZ_of_hadOrder
  apply hadOrder_miyamoto hF
  rw [hadOrder_iff_int_odd]
  obtain ⟨K, hK⟩ := hK
  refine ⟨K, ?_, hK.2⟩
  intro i j
  rcases hK.1 i j with h | h <;> rw [h]
  · exact odd_one
  · exact ⟨-1, by ring⟩

end OMAHadMiyamoto
namespace LTSHad

lemma witness_of_hexI {n : ℕ} (h : HexI n) :
    ∃ table : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a007299.IsHadamardMatrix table := by
  simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix, Fintype.card_fin] using h

lemma hexI_of_witness {n : ℕ}
    (h : ∃ table : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a007299.IsHadamardMatrix table) : HexI n := by
  simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix, Fintype.card_fin] using h

lemma hex_double {n : ℕ} (h : HexI n) : HexI (2 * n) := by
  obtain ⟨table, good⟩ := witness_of_hexI h
  exact hexI_of_witness (OMA.R_oeis_a007299_R2.doubling good)

lemma hex_miyamoto (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1)
    (hK : HexI (p - 1)) : HexI (4 * p) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h
    rw [h] at hodd
    norm_num at hodd
  have base : ∃ K : Matrix (Fin (Fintype.card (ZMod p) - 1))
      (Fin (Fintype.card (ZMod p) - 1)) ℤ,
      OMA.S_oeis_a007299.IsHadamardMatrix K := by
    rw [ZMod.card]
    simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix,
      Fintype.card_fin] using hK
  have result := OMAHadMiyamoto.integer_miyamoto (ZMod p) hchar base
  rw [ZMod.card] at result
  simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix,
    Fintype.card_fin] using result

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_29 : HexI (4 * 29) :=
  gs_packed 28
    120974136
    389286714
    39587472
    228725100
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_67 : HexI (4 * 67) :=
  gs_packed 66
    61808106872519771730
    7860292854920327566
    114717466348671366736
    7339548030373285052
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_179 : HexI (4 * 179) :=
  spence_packed 177
    70121343773285108333462487176318804700381710047779896
    261303511196221403921739415382428216931229323465116414
    55320124410354030206159373192509677715719934210879487
    215823660436680236816673783187086220903059972184936134
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_183 : HexI (4 * 183) :=
  gs_packed 182
    394961617342555734720455866558867507645421688738956054
    2937944096392833968245530346797492448453107232366597699
    9322020228461114814052090165093119737363988860790314563
    394961623266533698867018478791086018743786747236564201
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_191 : HexI (4 * 191) :=
  gs_packed 190
    1203666881686036239012168173864534326272637116955684756095
    1204068618745118962553459981037476220550533042310869022071
    1592535961973934542986653847062891938746580424431679254453
    376521615286920314078152904388060206002623325146991728439
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 10000 in
theorem hex4_193 : HexI (4 * 193) := by
  letI : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact hex_miyamoto 193 (by decide) (hexI_of_witness ((OMA.R_oeis_a007299_R2.paley_orders (weight := 191) (by decide +kernel) (by decide)).1 (by decide)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_213 : HexI (4 * 213) :=
  gs_packed 212
    4433584779163388673084444813996285352632865124869471172363362084
    12664640968931209273182412231598632612690685310047774119879871853
    7088103624214802292385542288627598662415180172898213796142484845
    678970995606855775423232222931952849398587960579894391275883885
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_219 : HexI (4 * 219) :=
  gs_packed 218
    514759610664483811666756409172700926825779922160479094250379431344
    250176012615971712737828636123328887754958943221872318241694709075
    327741490778324162312431044317279685921982214923244858736869137905
    498297162667892457129472088125309553422101599023766668363832686427
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_223 : HexI (4 * 223) :=
  gs_packed 222
    8916724570579155077110666842105660028244990848581463788822324844623
    2916052755589051863350045800424854561430280138836619292200845939331
    10884228320601591478296170572356299945540231425806385190902352515371
    11918811349558735677907861509690129159444173043784480018466851573893
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 10000 in
theorem hex4_233 : HexI (4 * 233) := by
  letI : Fact (Nat.Prime 233) := ⟨by decide +kernel⟩
  exact hex_miyamoto 233 (by decide) (hex_double hex4_29)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_235 : HexI (4 * 235) :=
  gs_packed 234
    15041462276695261625632159682729315808793681318105972765533992606325110
    33936281492069465959705502711207586239748172801358693913888922965302615
    45099465982955015927432896823432151859806523459241633718112941940665563
    375224056353653484318276358020054787148436038126344101659442226982107
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_239 : HexI (4 * 239) :=
  gs_packed 238
    54171743450594789269406903594291623552839866842742621136508274116057825
    133484317932808687283788962711547896135366210275641409195549961020185469
    501290048617950821762032989427439972029147215195786980276291984259311507
    138338553476711886794439553016594290438041530202556139835048884743982025
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 10000 in
theorem hex4_241 : HexI (4 * 241) := by
  letI : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact hex_miyamoto 241 (by decide) (hexI_of_witness ((OMA.R_oeis_a007299_R2.paley_orders (weight := 239) (by decide +kernel) (by decide)).1 (by decide)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_245 : HexI (4 * 245) :=
  gs_packed 244
    17852641787187913700528325102194120328693886798170712758101445978007277192
    15918270512334418541986079988090204792917805156983275666967832348041511659
    31757664910356920698038301099425499407656189223187624028539395375228224673
    33360546685350511807750107505378401241662608189683921287251370688216697027
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_249 : HexI (4 * 249) :=
  gs_packed 248
    449979590138544086291113651154804175596543520849502122450232093329335425792
    630374644338191235962273160828477490459470484550472089024488123276626364745
    469001736558452223205587375310575496581317222662703280360661450309432379721
    385593093500409067211511753783639388463834946089108940658545630027608361289
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_251 : HexI (4 * 251) :=
  gs_packed 250
    52965280794425670650295047753720539011539139336143150074536049197340753652
    513636278905386120670303592511140215110739855352081860198522746139956938820
    291364460382070376106578412880107332958551128026588478568122920587815726678
    2844869184268789737870611245054648631008140836119737076387094450865481286060
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_257 : HexI (4 * 257) :=
  gs_packed 256
    167100338068144576075880666719835632936555779751004377774297332348720509401160
    64483840406487814771261303297540182769643907213355811841154461059673981667255
    167100338068144576075880666719835632936706561142632435272645437233682022090679
    167100338068144576075880666719835632937046843509553373736108811841113790302135
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_259 : HexI (4 * 259) :=
  gs_packed 258
    704551231693844975318114112196510948231515903317993892808776063909691210784212
    476667471697531626514466469709541901162459967421003722239839221948398757424885
    241829403534485276560928580409022714422992696060219374811974805629262545779853
    13950033818896835774018929310593871689042582047050608393729301196935226101677
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_267 : HexI (4 * 267) :=
  gs_packed 266
    91812289458268395555738782859004919389935003185960196775424225023197696925856768
    126224542791966342567817017173685730269487669752933625004429981508342070265767497
    175023341157511087790674652846424984006807601409217328919839826290882760801773129
    106748137247242517227256727737714684894177051923338102528695094086088764712019529
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 10000 in
theorem hex4_269 : HexI (4 * 269) := by
  letI : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact hex_miyamoto 269 (by decide) hex4_67

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_275 : HexI (4 * 275) :=
  gs2_packed 4 54
    46337294690346935260641706853832850178410087315845769452209523158043460960118659418
    14371108191707098205591477734402135093376400270025470404378505959991528288716564132
    17737431987316193142262433368160760595209542501691658567627489551602045399174532487
    17737431987316191457265766671245844822427808390831188827700000163469254265670782343
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 10000 in
theorem hex4_277 : HexI (4 * 277) := by
  letI : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
  exact hex_miyamoto 277 (by decide) (hexI_of_witness ((OMA.R_oeis_a007299_R2.paley_orders (weight := 137) (by decide +kernel) (by decide)).2 (by decide)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_283 : HexI (4 * 283) :=
  gs_packed 282
    325523446211326156419489625010620100589580396355361460567266188259971628731016655604
    13815120609604876628946879303572167607975877978985670830943649047939899633270793806156
    7391408481129092583893681762379826598131008293605376428521594411791869610080864596570
    2332659098970366560840405082930486699930118334777732504501459667152185784169727396750
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_287 : HexI (4 * 287) :=
  gs_packed 286
    173144581870147148109289583268504861310667229336200411459948176649515450633263134577316
    59612346123530115154530409213738655461244874849741539636265005088259468348917590618467
    205620342813808938713023352009901206868680645776883557267393196555653932653188787937523
    90024843963667179310617850065597769271733778512320654007081362096196610529317611029301
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_295 : HexI (4 * 295) :=
  gs_packed 294
    30148165379171484126859370345408424104012846325528646833868029948230450838311868301516148
    42426664344660521993204293600063759438469945540530562269132593782237551795571401752287573
    57154062912386230441855149573928204443273247040502265910889221280752724830796245295802585
    15472917165565701923367947739406562910876876720040550661855033419302773473809901079079129
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_303 : HexI (4 * 303) :=
  gs_packed 302
    6673281647200039271512601444135126847639334091000862104199869942877998968891087084277473000
    14801218749799729371270352633472800976725507996646329919611957429634866069194943738069683361
    9626548481844523560398119877798411379646632015784365512787987520003082789579344053549960353
    3309311997569924077405005728022737910257332966511264977841554881040750329127395514231852193
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_305 : HexI (4 * 305) :=
  gs_packed 304
    28253662512097746156310571465441135201135163766930715800410484867795657995867074080506918524
    30097544568203049919428938860612501071545164091519035176483934733814766394188282929485822495
    53459439263228662942078549520286365355713050026012402759704783678421823680956298668546296921
    51233356172375274507641230974490365135362006781130255810390863273312125635250924667330887739
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_311 : HexI (4 * 311) :=
  gs_packed 310
    2962545389073982306882253903886657930978505842644851938756742495994163040177247629499547655534
    3076493126144396427791963228533513964330183487554854496316333499610655919376843600349528528231
    4021006064919572570737604346468250024292656707774295692276414159304903275970850841597285537836
    6527898608208658567653924948333751863683205946315886724671031429215385486010816510497348668
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 10000 in
theorem hex4_317 : HexI (4 * 317) := by
  letI : Fact (Nat.Prime 317) := ⟨by decide +kernel⟩
  exact hex_miyamoto 317 (by decide) (hexI_of_witness ((OMA.R_oeis_a007299_R2.paley_orders (weight := 157) (by decide +kernel) (by decide)).2 (by decide)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_325 : HexI (4 * 325) :=
  gs_packed 324
    62292593233780201958972628310402906115907677966583382651031738670117978828522988039032137700015944
    49888580943566174482172331517892824432388440608581220886912238311713627679441466177583709195741685
    48242216316392316721323695440995289813027892219483031281054107235980063805225689238988011489537987
    61737038965097771567021651969349384071304973235412880889456511553788411129316856478546789268060543
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_329 : HexI (4 * 329) :=
  gs_packed 328
    954979145934886455793868234358905197481670685812821244076652424097106014232451820151806979172885730
    1070489319432166753551068052377743659915067114633845394498199847530435429771007229368305715923819293
    706921740051946816765143935093936495011785587934028829432813343167595269743853659711078286122976545
    556968257462848649591703321859099631542396227779245271506379585215843625031152716531474773517417055
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

private def residual : List ℕ := [179, 183, 191, 193, 213, 219, 223, 233, 235, 239, 241, 245, 249, 251, 257, 259, 267, 269, 275, 277, 283, 287, 295, 303, 305, 311, 317, 325, 329]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private lemma classify : ∀ index : Fin 334, 167 < index.val → Odd index.val →
  index.val ≠ 189 → index.val ≠ 209 → index.val ≠ 247 →
  index.val ≠ 253 → index.val ≠ 299 → index.val ≠ 319 →
  ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
  index.val ∈ residual := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma construct (k : ℕ) (hk : k ∈ residual) : HexI (4 * k) := by
  simp only [residual, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex4_179
  · exact hex4_183
  · exact hex4_191
  · exact hex4_193
  · exact hex4_213
  · exact hex4_219
  · exact hex4_223
  · exact hex4_233
  · exact hex4_235
  · exact hex4_239
  · exact hex4_241
  · exact hex4_245
  · exact hex4_249
  · exact hex4_251
  · exact hex4_257
  · exact hex4_259
  · exact hex4_267
  · exact hex4_269
  · exact hex4_275
  · exact hex4_277
  · exact hex4_283
  · exact hex4_287
  · exact hex4_295
  · exact hex4_303
  · exact hex4_305
  · exact hex4_311
  · exact hex4_317
  · exact hex4_325
  · exact hex4_329

end LTSHad

theorem OMA.solution : OMA.R_oeis_a007299_R2_H1_R1.H3 := by
  intro i hlo ho h1 h2 h3 h4 h5 h6 hlarge hsmall
  exact LTSHad.witness_of_hexI (LTSHad.construct i.val
    (LTSHad.classify i hlo ho h1 h2 h3 h4 h5 h6 hlarge hsmall))
