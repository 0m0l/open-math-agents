import OMAStatements.S_mo_268591
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

open OMA.S_mo_268591

namespace Ramification

private def rawMul (M N : Mat2) : Mat2 :=
  (M.1 * N.1 + M.2.1 * N.2.2.1,
   M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1,
   M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

private lemma mul_mod (p : Nat) (M N : Mat2) :
    mat2Mul p (mat2Mod p M) (mat2Mod p N) = mat2Mod p (rawMul M N) := by
  have hm (a b : Int) : a % p * (b % p) ≡ a * b [ZMOD (p : Int)] :=
    (Int.mul_emod a b p).symm
  simp only [mat2Mul, mat2Mod, rawMul, Prod.mk.injEq]
  exact ⟨(hm _ _).add (hm _ _), (hm _ _).add (hm _ _),
    (hm _ _).add (hm _ _), (hm _ _).add (hm _ _)⟩

private lemma det_one {p : Nat} (hp : 2 ≤ p) (M : Mat2)
    (h : M.1 * M.2.2.2 - M.2.1 * M.2.2.1 = 1) :
    mat2Det p (mat2Mod p M) = 1 := by
  have hm (a b : Int) : a % p * (b % p) ≡ a * b [ZMOD (p : Int)] :=
    (Int.mul_emod a b p).symm
  calc
    _ = (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) % (p : Int) :=
      (hm M.1 M.2.2.2).sub (hm M.2.1 M.2.2.1)
    _ = 1 := by rw [h]; exact Int.emod_eq_of_lt (by decide) (by omega)

private lemma unip_pow (p : Nat) (n : Int) (k : Nat) :
    mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n) := by
  induction k with
  | zero => simp [mat2Pow, mat2Id, unipMat]
  | succ k ih =>
    rw [mat2Pow, ih]
    unfold unipMat
    rw [mul_mod]
    simp [rawMul, add_mul]

private lemma unip_order (p : Nat) (n : Int) (hp : IsPrimeNat p) :
    mat2Det p (unipMat p n) = 1 ∧
    (∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n)) ∧
    ((p : Int) ∣ n → HasExactOrder p (unipMat p n) 1) ∧
    (¬ ((p : Int) ∣ n) → HasExactOrder p (unipMat p n) p) := by
  have hprime := Nat.prime_def.mpr hp
  have h (k : Nat) : mat2Pow p (unipMat p n) k = mat2Id p ↔ (p : Int) ∣ (k : Int) * n := by
    rw [unip_pow]
    simp [unipMat, mat2Id, mat2Mod, Int.dvd_iff_emod_eq_zero]
  refine ⟨det_one hp.1 (1, n, 0, 1) (by simp), unip_pow p n, ?_, ?_⟩
  · intro hn
    exact ⟨by decide, (h 1).mpr (by simpa using hn), by intro k hk hk'; omega⟩
  · intro hn
    refine ⟨hprime.pos, (h p).mpr (dvd_mul_right _ _), ?_⟩
    intro k hk hkp he
    have hpi := Nat.prime_iff_prime_int.mp hprime
    have hd := (hpi.dvd_or_dvd ((h k).mp he)).resolve_right hn
    exact (Nat.not_le_of_lt hkp) (Nat.le_of_dvd hk (Int.natCast_dvd_natCast.mp hd))

private lemma index_dvd (v e : Nat) : 12 ∣ e * v ↔ minGoodRedIndex v ∣ e := by
  unfold minGoodRedIndex
  set g := Nat.gcd 12 v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v (by decide)
  have h12 : g * (12 / g) = 12 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 12 v)
  have hv : g * (v / g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right 12 v)
  have hc : Nat.Coprime (12 / g) (v / g) := Nat.coprime_div_gcd_div_gcd hg
  have aux : 12 ∣ e * v ↔ 12 / g ∣ e * (v / g) := by
    symm
    rw [← Nat.mul_dvd_mul_iff_left hg, h12, ← mul_assoc, mul_comm g e, mul_assoc, hv]
  exact aux.trans ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

private lemma power_val {l v k : Nat} {x : Int} (hl : Nat.Prime l)
    (h : (l : Int) ^ v ∣ x ^ k) (hn : ¬ (l : Int) ^ (v + 1) ∣ x ^ k) :
    k ∣ v := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at h hn
  have hx : x.natAbs ^ k ≠ 0 := by
    intro he
    exact hn (he.symm ▸ dvd_zero _)
  rw [hl.pow_dvd_iff_le_factorization hx] at h hn
  have he : v = (x.natAbs ^ k).factorization l := by omega
  rw [he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

private lemma indices {v : Nat} (h : 2 ∣ v ∨ 3 ∣ v) :
    minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨ minGoodRedIndex v = 3 ∨
    minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6 := by
  unfold minGoodRedIndex
  rw [Nat.gcd_rec 12 v]
  have hr : v % 12 = 0 ∨ v % 12 = 2 ∨ v % 12 = 3 ∨ v % 12 = 4 ∨
      v % 12 = 6 ∨ v % 12 = 8 ∨ v % 12 = 9 ∨ v % 12 = 10 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma good (l v : Nat) (A B : Int) (hp : IsPrimeNat l) (hl : 5 ≤ l)
    (hd : IsValAt l v (weierstrassD A B)) (ha : (l : Int) ^ v ∣ A * A * A) :
    (2 ∣ v ∨ 3 ∣ v) ∧
    (minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨ minGoodRedIndex v = 3 ∨
     minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6) := by
  have hprime := Nat.prime_def.mpr hp
  have h23 : 2 ∣ v ∨ 3 ∣ v := by
    rw [show A * A * A = A ^ 3 by ring] at ha
    by_cases hn : (l : Int) ^ (v + 1) ∣ A ^ 3
    · left
      rw [show weierstrassD A B = 4 * A ^ 3 + 27 * B ^ 2 by unfold weierstrassD; ring] at hd
      have hb : (l : Int) ^ v ∣ 27 * B ^ 2 :=
        (dvd_add_right (dvd_mul_of_dvd_right ha 4)).mp hd.2.1
      have hc : Nat.Coprime l 3 := hprime.coprime_iff_not_dvd.mpr (by
        intro he
        have := Nat.le_of_dvd (by decide : 0 < 3) he
        omega)
      have hc' : Nat.Coprime (l ^ v) 27 := (hc.pow_left v).pow_right 3
      apply power_val (x := B) hprime
      · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at hb
        exact hc'.dvd_of_dvd_mul_left hb
      · intro he
        exact hd.2.2 (dvd_add (dvd_mul_of_dvd_right hn 4) (dvd_mul_of_dvd_right he 27))
    · exact Or.inr (power_val hprime ha hn)
  exact ⟨h23, indices h23⟩

private def rawPow (M : Mat2) : Nat → Mat2
  | 0 => (1, 0, 0, 1)
  | k + 1 => rawMul M (rawPow M k)

private lemma pow_mod (p : Nat) (M : Mat2) (k : Nat) :
    mat2Pow p (mat2Mod p M) k = mat2Mod p (rawPow M k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mat2Pow, ih, mul_mod, rawPow]

private lemma tame {p : Nat} (hp : 3 ≤ p) (M : Mat2) (e : Nat)
    (hd : M.1 * M.2.2.2 - M.2.1 * M.2.2.1 = 1)
    (he : 0 < e) (hi : rawPow M e = (1, 0, 0, 1))
    (hs : ∀ i : Fin e, 0 < i.val →
      (rawPow M i.val).1 = 0 ∨ (rawPow M i.val).1 = -1 ∨ (rawPow M i.val).2.2.2 = 0) :
    mat2Det p (mat2Mod p M) = 1 ∧ HasExactOrder p (mat2Mod p M) e := by
  refine ⟨det_one (by omega) M hd, he, ?_, ?_⟩
  · rw [pow_mod, hi]; rfl
  · intro k hk hke h
    rw [pow_mod] at h
    have h₁ : (rawPow M k).1 ≡ 1 [ZMOD (p : Int)] := congrArg Prod.fst h
    have h₂ : (rawPow M k).2.2.2 ≡ 1 [ZMOD (p : Int)] :=
      congrArg (fun N : Mat2 => N.2.2.2) h
    have small (a : Int) (ha : a ≡ 1 [ZMOD (p : Int)]) (hla : -1 ≤ a) (hua : a ≤ 0) :
        False := by
      have := Int.le_of_dvd (by omega : 0 < 1 - a) (Int.modEq_iff_dvd.mp ha)
      omega
    rcases hs ⟨k, hke⟩ hk with hz | hz | hz
    · change (rawPow M k).1 = 0 at hz
      exact small _ h₁ (by omega) (by omega)
    · change (rawPow M k).1 = -1 at hz
      exact small _ h₁ (by omega) (by omega)
    · change (rawPow M k).2.2.2 = 0 at hz
      exact small _ h₂ (by omega) (by omega)

end Ramification

open Ramification

theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  refine ⟨unip_order, index_dvd, good, ?_, ?_⟩
  · intro p _ hp
    refine ⟨tame hp (-1, 0, 0, -1) 2 ?_ ?_ ?_ ?_,
      tame hp (0, -1, 1, -1) 3 ?_ ?_ ?_ ?_,
      tame hp (0, -1, 1, 0) 4 ?_ ?_ ?_ ?_,
      tame hp (0, -1, 1, 1) 6 ?_ ?_ ?_ ?_⟩ <;> decide
  · refine ⟨?_, by decide, ?_, ?_, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
    · unfold IsValAt weierstrassD; decide
    · exact (unip_order 3 3 (Nat.prime_def.mp (by decide))).2.2.1 (by decide)
    · exact (unip_order 7 3 (Nat.prime_def.mp (by decide))).2.2.2 (by decide)
    all_goals unfold IsValAt weierstrassD; decide
