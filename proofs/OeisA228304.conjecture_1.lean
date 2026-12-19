import FormalConjectures.OEIS.«228304»
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Cleaner Hankel-matrix proof of A228304 Conjecture 1 via unified Lucas congruence
and Pascal's identity for `choose (p - 1) k ≡ (-1)^k (mod p)`. -/

open OeisA228304 Finset

theorem OMA.solution : type_of% @OeisA228304.conjecture_1 := by
  intro p hp h2
  let : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two h2
  have hp0 : 0 < p := hp.pos
  have hch (r j k : ℕ) (hr : r < p) (hj : j ≤ 1) (hk : k < p) :
      ((p + r).choose (p * j + k) : ZMod p) = (r.choose k : ZMod p) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p + r) (k := p * j + k))
    have hd : (p * j + k) / p = j := by rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hk, add_zero]
    have hm : (p * j + k) % p = k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have h1 : (p + r) / p = 1 := by rw [Nat.add_div_left _ hp0, Nat.div_eq_of_lt hr]
    have h2 : (p + r) % p = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    rw [hd, hm, h1, h2] at h
    have hj1 : Nat.choose 1 j = 1 := by interval_cases j <;> rfl
    simpa [hj1] using h
  have hzero (r : ℕ) (hr : r < p) : (a (p + r) : ZMod p) = 0 := by
    let t (k : ℕ) : ZMod p := (-1) ^ k * ((p + r).choose k : ZMod p) ^ 4
    unfold a; push_cast
    change ∑ k ∈ range (p + r + 1), t k = 0
    rw [show p + r + 1 = p + (r + 1) by omega, sum_range_add]
    have hsub : ∑ k ∈ range p, t k = ∑ k ∈ range (r + 1), t k :=
      (sum_subset (range_mono (by omega)) fun k hk hn => by
        have h0 := hch r 0 k hr (by omega) (mem_range.mp hk)
        have hcz : r.choose k = 0 := Nat.choose_eq_zero_of_lt (by simpa using hn)
        simp only [mul_zero, zero_add, hcz, Nat.cast_zero] at h0
        simp [t, h0]).symm
    rw [hsub, sum_congr rfl fun k hk => (by
      have hk' := mem_range.mp hk
      have h0 := hch r 0 k hr (by omega) (by omega)
      have h1 := hch r 1 k hr (by omega) (by omega)
      simp only [mul_zero, mul_one, zero_add] at h0 h1
      simp [t, pow_add, hodd.neg_one_pow, h0, h1] : t (p + k) = -t k),
      sum_neg_distrib, add_neg_cancel]
  have hone : (a (p - 1) : ZMod p) = 1 := by
    have hbc (k : ℕ) (hk : k < p) : ((p - 1).choose k : ZMod p) = (-1) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h0 : (p.choose (k + 1) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) hk)
        have h1 : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
          conv_lhs => rw [show p = p - 1 + 1 by omega]
          exact Nat.choose_succ_succ (p - 1) k
        rw [h1, Nat.cast_add, ih (by omega)] at h0
        rw [pow_succ, eq_neg_of_add_eq_zero_right h0]; ring
    unfold a; push_cast
    rw [show p - 1 + 1 = p by omega, sum_congr rfl fun k hk => (by
      rw [hbc k (mem_range.mp hk), ← pow_mul, mul_comm k 4, pow_mul]; norm_num :
      (-1 : ZMod p) ^ k * ((p - 1).choose k : ZMod p) ^ 4 = (-1) ^ k),
      ← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
    simp [Nat.not_even_iff_odd.mpr hodd]
  let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
  let B : Matrix (Fin p) (Fin p) (ZMod p) := A.map (Int.castRingHom (ZMod p))
  have hdet : (B.submatrix id Fin.revPerm).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => by
      change (a (i.val + (Fin.rev j).val) : ZMod p) = 0
      rw [Fin.val_rev, show i.val + (p - (j.val + 1)) = p + (i.val - j.val - 1) by
        have := i.isLt; have := j.isLt; have : j.val < i.val := hij; omega]
      exact hzero _ (by have := i.isLt; omega)]
    exact prod_eq_one fun i _ => by
      change (a (i.val + (Fin.rev i).val) : ZMod p) = 1
      rw [Fin.val_rev, show i.val + (p - (i.val + 1)) = p - 1 by have := i.isLt; omega]
      exact hone
  have hsig : Equiv.Perm.sign (Fin.revPerm (n := p)) = (-1) ^ ((p - 1) / 2) := by
    have hfix : Function.fixedPoints (Fin.revPerm (n := p)) = {⟨p / 2, by omega⟩} := by
      ext i; change Fin.rev i = i ↔ i = ⟨p / 2, by omega⟩
      rw [← Fin.val_inj, ← Fin.val_inj, Fin.val_rev]; dsimp only
      have := Nat.odd_iff.mp hodd; omega
    rw [Equiv.Perm.sign_of_pow_two_eq_one (by ext i; simp [pow_two, Equiv.Perm.mul_apply]),
      Fintype.card_fin, ← Nat.card_eq_fintype_card, hfix]; simp
  rw [Matrix.det_permute', hsig] at hdet
  change A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  change B.det = _
  have hB : ((-1 : ZMod p) ^ ((p - 1) / 2)) * B.det = 1 := by simpa using hdet
  calc B.det = (-1 : ZMod p) ^ ((p - 1) / 2) * (((-1 : ZMod p) ^ ((p - 1) / 2)) * B.det) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ZMod p) ^ ((p - 1) / 2) := by rw [hB, mul_one]
