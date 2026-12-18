import OMAReductions.R_oeis_a007299_R1_H1_R1

-- The circulant constructions and certificates below are from proofs/oeis-a007299.R2.H1.lean
-- (Git blob 4e08fda311fed6d8534c230a5c67ec0091e41ddf). Only the 16 remaining orders are needed.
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_43 : HexI (4 * 43) :=
  gs_packed 42
    5117392458156
    5117392458156
    3755977809018
    1395688473793
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_47 : HexI (4 * 47) :=
  gs_packed 46
    65168284714926
    52206268122953
    65168286021713
    88531205687113
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_59 : HexI (4 * 59) :=
  gs_packed 58
    437091855667246112
    235746216561030177
    437091855960427487
    340714535449211937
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
theorem hex4_73 : HexI (4 * 73) :=
  gs_packed 72
    9042599403342592790176
    1715294641098217138176
    8094605636775596943008
    23389805723951640927
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_89 : HexI (4 * 89) :=
  gs_packed 88
    113974647585430478000108224
    421700132593588082370006335
    113974647201934702312279359
    197269887432597830407146815
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_93 : HexI (4 * 93) :=
  gs_packed 92
    2598311555733345003793503866
    3997333041610256279656339788
    9791329286632119855180460524
    5606887207705569911202946152
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_101 : HexI (4 * 101) :=
  spence_packed 99
    410811836209302887598968423125
    24395363851291877618874379350
    24395363851294129418688064596
    55674014173602952415937886624
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_103 : HexI (4 * 103) :=
  gs_packed 102
    7794179692703159759099620882872
    443043060329971472411804821444
    7882672018541227811069763415694
    9021438811519065711278011865630
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_107 : HexI (4 * 107) :=
  gs_packed 106
    119248894060070021979558352815746
    63299323569783054129665832089981
    119248894061210615305632627521917
    98959953258289715935848051472765
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_109 : HexI (4 * 109) :=
  gs_packed 108
    123459675551352000816092535023078
    133430319674679116411051224115224
    441819033027258125526959733944914
    230730465453557616443923388797274
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_113 : HexI (4 * 113) :=
  gs_packed 112
    3344197861305871323060357997126506
    7986437295470406459173996972920784
    4990453293018079577299979729491238
    9291803127227728181044594075947476
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_127 : HexI (4 * 127) :=
  gs_packed 126
    30790515292689894969866990722818747158
    164553985446118980021128635465599674774
    170031998885396078193270883716963993398
    144750698989741433121040559526395792544
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_149 : HexI (4 * 149) :=
  spence_packed 147
    353024592154045679079155997483901472280655105
    24758326043423676451150098424897699664054550
    24758326043423676451187877356760656825764116
    60230286346533571983165205272000523227290024
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_151 : HexI (4 * 151) :=
  gs_packed 150
    1144267159190969317896070117456432421177003314
    720663383830420833255545847144864618580641812
    2486594102399190239895960764092477504680166398
    1846614654125591630493096650747539574244785736
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_163 : HexI (4 * 163) :=
  gs_packed 162
    1664259177461776699951958694591402940219036787638
    6216067312173878904540994703258213788490468754946
    10385147151030179519217636758261853422182935052370
    3461422350741554151044530629799274536264528082016
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

private def residual : List ℕ := [43, 47, 59, 67, 73, 89, 93, 101, 103, 107, 109, 113, 127, 149, 151, 163]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma classify : ∀ i : Fin 167, 42 < i.val → Odd i.val →
    i.val ≠ 65 → i.val ≠ 81 → i.val ≠ 119 → i.val ≠ 133 → i.val ≠ 153 →
    ¬ IsPrimePow (4*i.val-1) → ¬ IsPrimePow (2*i.val-1) → i.val ∈ residual := by
  decide +kernel

private lemma construct (k : ℕ) (hk : k ∈ residual) : HexI (4 * k) := by
  simp only [residual, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex4_43
  · exact hex4_47
  · exact hex4_59
  · exact hex4_67
  · exact hex4_73
  · exact hex4_89
  · exact hex4_93
  · exact hex4_101
  · exact hex4_103
  · exact hex4_107
  · exact hex4_109
  · exact hex4_113
  · exact hex4_127
  · exact hex4_149
  · exact hex4_151
  · exact hex4_163

end LTSHad

theorem OMA.solution : OMA.R_oeis_a007299_R1_H1_R1.H1 := by
  intro i hlt ho h65 h81 h119 h133 h153 h4 h2
  have hi := LTSHad.classify i hlt ho h65 h81 h119 h133 h153 h4 h2
  simpa only [LTSHad.HexI, LTSHad.IsHad, OMA.S_oeis_a007299.IsHadamardMatrix,
    Fintype.card_fin] using LTSHad.construct i.val hi
