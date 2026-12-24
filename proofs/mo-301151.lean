import OMAStatements.S_mo_301151
import Mathlib

open OMA.S_mo_301151
open scoped BigOperators

namespace OMA.P_mo_301151

lemma factPos (n : ℕ) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

lemma fujikiPos (n : ℕ) : 0 < fujikiConst n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

lemma multinomial (n k : ℕ) (e : Fin n → Fin 3) :
    (denomFact e : ℤ) * symSumPow n k e =
      if degExp e = k then (natFact k : ℤ) else 0 := by
  classical
  induction k generalizing e with
  | zero =>
    have h : degExp e = 0 ↔ ∀ i, e i = 0 := by
      simp [degExp, Finset.sum_eq_zero_iff, Fin.val_eq_zero_iff]
    by_cases he : ∀ i, e i = 0
    · simp [symSumPow, h.mpr he, he, denomFact, natFact]
    · simp [symSumPow, mt h.mp he, he]
  | succ k ih =>
    rw [symSumPow, mulSymSum, Finset.mul_sum]
    have term (i : Fin n) : (denomFact e : ℤ) * mulVar i (symSumPow n k) e =
        if degExp e = k + 1 then ((e i).val : ℤ) * (natFact k : ℤ) else 0 := by
      by_cases hi : (e i).val = 0
      · simp [mulVar, hi]
      let d (j : Fin n) : Fin 3 := if j = i then ⟨(e i).val - 1, by omega⟩ else e j
      have hd : (d i).val = (e i).val - 1 := by simp [d]
      have he : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i, d j = e j := by
        intro j hj
        simp [d, (Finset.mem_erase.mp hj).1]
      have hs : degExp d + 1 = degExp e := by
        unfold degExp
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ (fun j => (e j).val) (Finset.mem_univ i),
          Finset.sum_congr rfl (fun j hj => congrArg Fin.val (he j hj)), hd]
        omega
      have hp : denomFact e = (e i).val * denomFact d := by
        unfold denomFact
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
          ← Finset.prod_erase_mul _ (fun j => natFact (d j).val) (Finset.mem_univ i),
          ← Finset.prod_congr rfl (fun j hj => congrArg (fun x : Fin 3 => natFact x.val) (he j hj)), hd]
        have hf : natFact (e i).val = (e i).val * natFact ((e i).val - 1) := by
          cases hv : (e i).val with
          | zero => exact (hi hv).elim
          | succ v => simp [natFact]
        rw [hf]
        ac_rfl
      have hdeg : degExp d = k ↔ degExp e = k + 1 := by omega
      simp only [mulVar, hi, if_false, hp, Nat.cast_mul, mul_assoc]
      change ((e i).val : ℤ) * ((denomFact d : ℤ) * symSumPow n k d) = _
      simp [ih, hdeg, mul_ite]
    simp_rw [term]
    by_cases hk : degExp e = k + 1
    · simp only [hk, if_true, ← Finset.sum_mul, ← Nat.cast_sum]
      change (degExp e : ℤ) * (natFact k : ℤ) = (natFact (k + 1) : ℤ)
      rw [hk, natFact, Nat.cast_mul]
    · simp [hk]

lemma top (n : ℕ) :
    2 ^ n * natFact n * fujikiConst n = natFact (2 * n) ∧
    symSumPow n (2 * n) (topExp n) = (natFact n : ℤ) * (fujikiConst n : ℤ) := by
  have hf : 2 ^ n * natFact n * fujikiConst n = natFact (2 * n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, natFact, natFact,
        pow_succ, natFact, fujikiConst, ← ih]
      ring
  refine ⟨hf, ?_⟩
  have hd : degExp (topExp n) = 2 * n := by simp [degExp, topExp, Nat.mul_comm]
  have hp : denomFact (topExp n) = 2 ^ n := by simp [denomFact, topExp, natFact]
  have h := multinomial n (2 * n) (topExp n)
  rw [hd, if_pos rfl, ← hf, hp] at h
  push_cast at h
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) (by simpa [mul_assoc] using h)

def pairingHom {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (h : IsSymmBilinear B) (y : P) : P →+ ℤ where
  toFun x := B x y
  map_zero' := by have := h.2 0 0 y; rw [zero_add] at this; omega
  map_add' x z := h.2 x z y

lemma shift {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (h : IsSymmBilinear B) (H L : P) (t : ℤ) :
    B (t • H + L) (t • H + L) = B H H * t^2 + 2 * B H L * t + B L L := by
  have sm (x y : P) : B (t • x) y = t * B x y := by
    simpa [pairingHom, zsmul_eq_mul] using (pairingHom h y).map_zsmul t x
  rw [h.2, sm, h.1 H (t • H + L), h.2, sm, h.1 L H,
    h.1 L (t • H + L), h.2, sm]
  ring

lemma positive (A B C t : ℤ) (ha : 0 < A) (ht : 2 * |B| + |C| < t) :
    0 < A * t^2 + 2 * B * t + C := by
  have ht0 : 0 ≤ t := by have := abs_nonneg B; have := abs_nonneg C; omega
  have h1 : 0 ≤ t + 2 * B - 1 := by have := neg_abs_le B; have := abs_nonneg C; omega
  have h2 := mul_nonneg ht0 h1
  have h3 := mul_nonneg (show 0 ≤ A - 1 by omega) (sq_nonneg t)
  have h4 : 0 < t + C := by have := neg_abs_le C; have := abs_nonneg B; omega
  nlinarith only [h2, h3, h4]

lemma pairingEq {P : Type} [AddCommGroup P] (n : ℕ) (hn : 1 ≤ n)
    (I q : P → P → ℤ) (hI : IsSymmBilinear I) (hq : IsSymmBilinear q)
    (hf : ∀ L : P, (natFact n : ℤ) * ((fujikiConst n : ℤ) * (q L L) ^ n) =
      symSumPow n (2 * n) (topExp n) * (I L L) ^ n)
    (hH : ∃ H : P, 0 < I H H ∧ 0 < q H H) (L M : P) : q L M = I L M := by
  obtain ⟨H, hIH, hqH⟩ := hH
  have eq (x : P) (hi : 0 < I x x) (hh : 0 < q x x) : q x x = I x x := by
    apply (pow_left_inj₀ hh.le hi.le (by omega : n ≠ 0)).mp
    have h := hf x
    rw [(top n).2, ← mul_assoc] at h
    exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast (factPos n).ne')
      (by exact_mod_cast (fujikiPos n).ne')) h
  have hbase := eq H hIH hqH
  have diag (x : P) : q x x = I x x := by
    let t := 2 * |I H x| + |I x x| + (2 * |q H x| + |q x x|) + 1
    have hi : 2 * |I H x| + |I x x| < t := by
      dsimp [t]; have := abs_nonneg (q H x); have := abs_nonneg (q x x); omega
    have hq' : 2 * |q H x| + |q x x| < t := by
      dsimp [t]; have := abs_nonneg (I H x); have := abs_nonneg (I x x); omega
    have test (s : ℤ) (hs : t ≤ s) :
        2 * q H x * s + q x x = 2 * I H x * s + I x x := by
      have h := eq (s • H + x)
        (by rw [shift hI]; exact positive _ _ _ _ hIH (by omega))
        (by rw [shift hq]; exact positive _ _ _ _ hqH (by omega))
      rw [shift hq, shift hI, hbase] at h
      omega
    have a := test t le_rfl
    have b := test (t + 1) (by omega)
    have cross : q H x = I H x := by
      have hc : 2 * q H x = 2 * I H x := by linear_combination b - a
      omega
    simpa [cross] using a
  have h := diag (L + M)
  simp only [hq.2, hI.2] at h
  rw [hq.1 L (L + M), hq.1 M (L + M), hI.1 L (L + M), hI.1 M (L + M)] at h
  simp only [hq.2, hI.2, hq.1 M L, hI.1 M L, diag L, diag M] at h
  omega

lemma quadZero (A B C : ℤ) (n d : ℕ) (h : 2 * n < d) :
    quadPow A B C n d = 0 := by
  induction n generalizing d with
  | zero => simp [quadPow, show d ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
    simp [quadPow, mulQuad, ih j (by omega), ih (j + 1) (by omega),
      ih (j + 2) (by omega)]

lemma quad (n : ℕ) (A B C : ℤ) :
    quadPow A B C n (2 * n) = A ^ n ∧
    (1 ≤ n → quadPow A B C n (2 * n - 1) = 2 * (n : ℤ) * A ^ (n - 1) * B) := by
  induction n with
  | zero => simp [quadPow]
  | succ n ih =>
    constructor
    · rw [show 2 * (n + 1) = 2 * n + 2 by omega, quadPow, mulQuad, ih.1,
        quadZero A B C n _ (by omega), quadZero A B C n _ (by omega)]
      simp [pow_succ, mul_comm]
    · intro _
      cases n with
      | zero => simp [quadPow, mulQuad]
      | succ n =>
        rw [show 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 by omega,
          quadPow, mulQuad, ih.2 (by omega),
          show 2 * (n + 1) - 1 + 1 = 2 * (n + 1) by omega, ih.1,
          quadZero A B C (n + 1) _ (by omega)]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ, mul_zero, add_zero]
        ring

end OMA.P_mo_301151

open OMA.P_mo_301151

theorem OMA.solution : type_of% @OMA.S_mo_301151.main := by
  refine ⟨multinomial, top, pairingEq, quad, ?_⟩
  intro P Q _ _ n hn ι q E δ hι hE hq hH hf L
  obtain ⟨H, hH⟩ := hH
  let B (x y : P) := q (ι x) (ι y)
  have hb : IsSymmBilinear B :=
    ⟨fun x y => hq.1 _ _, fun x y z => by dsimp [B]; rw [hι, hq.2]⟩
  have vanishes (x : P) (hx : B x x ≠ 0) : q (ι x) E = 0 := by
    have h := hf x
    rw [(quad n _ _ _).2 hn] at h
    have hc : (fujikiConst n : ℤ) ≠ 0 := by exact_mod_cast (fujikiPos n).ne'
    have hn' : (n : ℤ) ≠ 0 := by omega
    rw [← mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero hc (mul_ne_zero (mul_ne_zero (by norm_num) hn') (pow_ne_zero _ hx)))
  have hι0 : ι 0 = 0 := by
    have h := hι 0 0
    rwa [zero_add, left_eq_add] at h
  let f : P →+ ℤ :=
    ⟨⟨fun x => q (ι x) E, by rw [hι0]; exact (pairingHom hq E).map_zero⟩,
      fun x y => by dsimp; rw [hι, hq.2]⟩
  let t := 2 * |B H L| + |B L L| + 1
  have ht : B (t • H + L) (t • H + L) ≠ 0 := by
    rw [shift hb]
    exact (positive _ _ _ _ hH (by dsimp [t]; omega)).ne'
  have h1 : f H = 0 := vanishes H hH.ne'
  have h2 : f (t • H + L) = 0 := vanishes _ ht
  rw [map_add, map_zsmul, h1, smul_zero, zero_add] at h2
  change q (ι L) E = 0 at h2
  refine ⟨h2, ?_⟩
  rw [hE, hq.1, hq.2] at h2
  rw [hq.1]
  omega
