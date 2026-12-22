import OMAStatements.S_oeis_a385678
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Reduction oeis-a385678.R1 of A385678: for every n > 5 there exists a prime
-- p <= n^2 - 2*n + 4 modulo which totientPoly n p = sum_{k=1..n} phi(k) * X^(n-k)
-- is irreducible over ZMod p.
-- Credit: @vmancier
-- Proves the lossless Rabin/Frobenius irreducibility criterion via AdjoinRoot and closes
-- n = 6 (p = 7), n = 7 (p = 31), n = 8 (p = 13), n = 9 (p = 67), and n = 10 (p = 7)
-- using explicit kernel-checked Frobenius power-chain and Bezout certificates over List Nat,
-- splitting the remaining cases into H1 (11 <= n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a385678_R1

open OMA.S_oeis_a385678 Polynomial

/-- Reduced conjecture for 11 <= n <= 100 via Frobenius coprimality. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 →
        IsCoprime (totientPoly n p) (X ^ (p ^ k) - X)

/-- Reduced conjecture for n > 100 via Frobenius coprimality. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 →
        IsCoprime (totientPoly n p) (X ^ (p ^ k) - X)

section Helpers

private noncomputable def toPoly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * toPoly p cs

private theorem toPoly_zero_cons (p : ℕ) (cs : List ℕ) :
    toPoly p (0 :: cs) = X * toPoly p cs := by
  simp [toPoly]

private theorem toPoly_map_mod (p : ℕ) (l : List ℕ) :
    toPoly p (l.map (fun a => a % p)) = toPoly p l := by
  induction l with
  | nil => simp [toPoly]
  | cons a as ih =>
    simp only [List.map_cons, toPoly, ZMod.natCast_mod, ih]

private def pAdd (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map (fun b => b % p)
  | as, [] => as.map (fun a => a % p)
  | a :: as, b :: bs => ((a + b) % p) :: pAdd p as bs

private theorem toPoly_pAdd (p : ℕ) : ∀ as bs,
    toPoly p (pAdd p as bs) = toPoly p as + toPoly p bs
  | [], bs => by simp [pAdd, toPoly, toPoly_map_mod]
  | a :: as, [] => by
    change toPoly p ((a :: as).map (fun x => x % p)) = toPoly p (a :: as) + 0
    rw [toPoly_map_mod, add_zero]
  | a :: as, b :: bs => by
    simp only [pAdd, toPoly, ZMod.natCast_mod, Nat.cast_add, map_add, toPoly_pAdd p as bs]
    ring

private def pSub (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map (fun b => (p - b % p) % p)
  | as, [] => as.map (fun a => a % p)
  | a :: as, b :: bs => ((a % p + p - b % p) % p) :: pSub p as bs

private theorem natCast_sub_mod {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (((a % p + p - b % p) % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  cases p with
  | zero => omega
  | succ p' =>
    have hb : b % (p' + 1) ≤ p' + 1 := (Nat.mod_lt b (Nat.succ_pos p')).le
    rw [ZMod.natCast_mod]
    have hle : b % (p' + 1) ≤ a % (p' + 1) + (p' + 1) := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod]

private theorem natCast_neg_mod {p : ℕ} (hp : 0 < p) (b : ℕ) :
    (((p - b % p) % p : ℕ) : ZMod p) = -(b : ZMod p) := by
  have := natCast_sub_mod hp 0 b
  simpa using this

private theorem toPoly_pSub {p : ℕ} (hp : 0 < p) : ∀ as bs,
    toPoly p (pSub p as bs) = toPoly p as - toPoly p bs
  | [], bs => by
    induction bs with
    | nil => simp [pSub, toPoly]
    | cons b bs ih =>
      simp only [pSub, List.map_cons, toPoly, natCast_neg_mod hp] at ih ⊢
      rw [show toPoly p (List.map (fun b => (p - b % p) % p) bs) = -toPoly p bs by
        simpa [pSub, toPoly] using ih]
      simp [map_neg]
      ring
  | a :: as, [] => by
    change toPoly p ((a :: as).map (fun x => x % p)) = toPoly p (a :: as) - 0
    rw [toPoly_map_mod, sub_zero]
  | a :: as, b :: bs => by
    simp only [pSub, toPoly, natCast_sub_mod hp, toPoly_pSub hp as bs, map_sub]
    ring

private def pScale (p c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => ((c * a) % p) :: pScale p c as

private theorem toPoly_pScale (p c : ℕ) : ∀ as,
    toPoly p (pScale p c as) = C (c : ZMod p) * toPoly p as
  | [] => by simp [pScale, toPoly]
  | a :: as => by
    simp only [pScale, toPoly, ZMod.natCast_mod, Nat.cast_mul, map_mul, toPoly_pScale p c as]
    ring

private def pMul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => pAdd p (pScale p a bs) (0 :: pMul p as bs)

private theorem toPoly_pMul (p : ℕ) : ∀ as bs,
    toPoly p (pMul p as bs) = toPoly p as * toPoly p bs
  | [], _ => by simp [pMul, toPoly]
  | a :: as, bs => by
    simp only [pMul, toPoly_pAdd, toPoly_pScale, toPoly_pMul p as bs, toPoly,
      Nat.cast_zero, map_zero, zero_add]
    ring

private def pAllZero (p : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => (a % p == 0) && pAllZero p as

private theorem toPoly_eq_zero_of_pAllZero (p : ℕ) : ∀ as,
    pAllZero p as = true → toPoly p as = 0
  | [], _ => by simp [toPoly]
  | a :: as, h => by
    simp only [pAllZero, Bool.and_eq_true, beq_iff_eq] at h
    have ha : (a : ZMod p) = 0 := by rw [← ZMod.natCast_mod, h.1, Nat.cast_zero]
    simp [toPoly, ha, toPoly_eq_zero_of_pAllZero p as h.2]

private def pIsOne (p : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => (a % p == 1) && pAllZero p as

private theorem toPoly_eq_one_of_pIsOne (p : ℕ) : ∀ as,
    pIsOne p as = true → toPoly p as = 1
  | [], h => by simp [pIsOne] at h
  | a :: as, h => by
    simp only [pIsOne, Bool.and_eq_true, beq_iff_eq] at h
    have ha : (a : ZMod p) = 1 := by rw [← ZMod.natCast_mod, h.1, Nat.cast_one]
    simp [toPoly, ha, toPoly_eq_zero_of_pAllZero p as h.2]

private def pEqual (p : ℕ) (a b : List ℕ) : Bool :=
  pAllZero p (pSub p a b)

private theorem toPoly_eq_of_pEqual {p : ℕ} (hp : 0 < p) {a b : List ℕ} (h : pEqual p a b = true) :
    toPoly p a = toPoly p b := by
  have hz := toPoly_eq_zero_of_pAllZero p _ h
  rw [toPoly_pSub hp] at hz
  exact sub_eq_zero.mp hz

private def checkStep (p : ℕ) (f a b r q : List ℕ) : Bool :=
  pEqual p (pMul p a b) (pAdd p (pMul p q f) r)

private theorem checkStep_dvd {p : ℕ} (hp : 0 < p) {f a b r q : List ℕ} (h : checkStep p f a b r q = true) :
    toPoly p f ∣ toPoly p a * toPoly p b - toPoly p r := by
  have heq := toPoly_eq_of_pEqual hp h
  rw [toPoly_pMul, toPoly_pAdd, toPoly_pMul] at heq
  refine ⟨toPoly p q, ?_⟩
  rw [heq]; ring

private theorem dvd_sub_mul {R : Type*} [CommRing R] {f a b c d : R}
    (h1 : f ∣ a - b) (h2 : f ∣ c - d) : f ∣ a * c - b * d := by
  have heq : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left h1 c) (dvd_mul_of_dvd_right h2 b)

private theorem pow_step_sq {R : Type*} [CommRing R] {f b a r : R} {e e' : ℕ}
    (he : e * 2 = e') (hpow : f ∣ b ^ e - a) (hsq : f ∣ a * a - r) : f ∣ b ^ e' - r := by
  rw [← he]
  have h1 : f ∣ b ^ e * b ^ e - a * a := dvd_sub_mul hpow hpow
  have h2 := dvd_add h1 hsq
  have hp : b ^ (e * 2) = b ^ e * b ^ e := by rw [mul_two, pow_add]
  rw [hp]
  have heq : (b ^ e * b ^ e - a * a) + (a * a - r) = b ^ e * b ^ e - r := by ring
  rwa [heq] at h2

private theorem pow_step_mul {R : Type*} [CommRing R] {f b a r : R} {e e' : ℕ}
    (he : e + 1 = e') (hpow : f ∣ b ^ e - a) (hmul : f ∣ a * b - r) : f ∣ b ^ e' - r := by
  rw [← he]
  have h1 : f ∣ b ^ e * b - a * b := dvd_sub_mul hpow (by simp)
  have h2 := dvd_add h1 hmul
  rw [pow_succ]
  have heq : (b ^ e * b - a * b) + (a * b - r) = b ^ e * b - r := by ring
  rwa [heq] at h2

private theorem frob_dvd_0 (p : ℕ) (f : List ℕ) :
    toPoly p f ∣ X ^ (p ^ 0) - toPoly p [0, 1] := by
  simp [toPoly]

private theorem frob_step_done (p k k' : ℕ) {f a r : (ZMod p)[X]}
    (hk : k + 1 = k') (hbase : f ∣ X ^ (p ^ k) - a) (hpow : f ∣ a ^ p - r) :
    f ∣ X ^ (p ^ k') - r := by
  rw [← hk]
  have hp : f ∣ (X ^ (p ^ k)) ^ p - a ^ p := dvd_trans hbase (sub_dvd_pow_sub_pow _ _ p)
  have hsum := dvd_add hp hpow
  rw [pow_succ, pow_mul]
  have heq : ((X ^ (p ^ k)) ^ p - a ^ p) + (a ^ p - r) = (X ^ (p ^ k)) ^ p - r := by ring
  rwa [heq] at hsum

private def checkBezout (p : ℕ) (f r u v : List ℕ) : Bool :=
  pIsOne p (pAdd p (pMul p u f) (pMul p v (pSub p r [0, 1])))

private theorem isCoprime_of_bezout {p : ℕ} (hp : 0 < p) {f r u v : List ℕ} {k : ℕ}
    (hfrob : toPoly p f ∣ X ^ (p ^ k) - toPoly p r)
    (h : checkBezout p f r u v = true) :
    IsCoprime (toPoly p f) (X ^ (p ^ k) - X) := by
  have h1 := toPoly_eq_one_of_pIsOne p _ h
  rw [toPoly_pAdd, toPoly_pMul, toPoly_pMul, toPoly_pSub hp] at h1
  have hx : toPoly p [0, 1] = X := by simp [toPoly]
  rw [hx] at h1
  obtain ⟨w, hw⟩ := hfrob
  have hr : toPoly p r - X = (X ^ (p ^ k) - X) - toPoly p f * w := by
    have hxk : X ^ (p ^ k) = toPoly p f * w + toPoly p r := by rw [← hw]; ring
    rw [hxk]; ring
  rw [hr] at h1
  refine ⟨toPoly p u - toPoly p v * w, toPoly p v, ?_⟩
  rw [← h1]; ring

private theorem totient_val_1 : Nat.totient 1 = 1 := by decide
private theorem totient_val_2 : Nat.totient 2 = 1 := by decide
private theorem totient_val_3 : Nat.totient 3 = 2 := by decide
private theorem totient_val_4 : Nat.totient 4 = 2 := by decide
private theorem totient_val_5 : Nat.totient 5 = 4 := by decide
private theorem totient_val_6 : Nat.totient 6 = 2 := by decide
private theorem totient_val_7 : Nat.totient 7 = 6 := by decide
private theorem totient_val_8 : Nat.totient 8 = 4 := by decide
private theorem totient_val_9 : Nat.totient 9 = 6 := by decide
private theorem totient_val_10 : Nat.totient 10 = 4 := by decide

private theorem totientPoly_eq_toPoly_6 (p : ℕ) :
    totientPoly 6 p = toPoly p [2, 4, 2, 2, 1, 1] := by
  unfold totientPoly
  rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [totient_val_1, totient_val_2, totient_val_3, totient_val_4, totient_val_5, totient_val_6]
  simp only [toPoly, show (6 - 1 : ℕ) = 5 by decide, show (6 - 2 : ℕ) = 4 by decide,
    show (6 - 3 : ℕ) = 3 by decide, show (6 - 4 : ℕ) = 2 by decide,
    show (6 - 5 : ℕ) = 1 by decide, show (6 - 6 : ℕ) = 0 by decide,
    Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem totientPoly_eq_toPoly_7 (p : ℕ) :
    totientPoly 7 p = toPoly p [6, 2, 4, 2, 2, 1, 1] := by
  unfold totientPoly
  rw [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [totient_val_1, totient_val_2, totient_val_3, totient_val_4, totient_val_5, totient_val_6,
    totient_val_7]
  simp only [toPoly, show (7 - 1 : ℕ) = 6 by decide, show (7 - 2 : ℕ) = 5 by decide,
    show (7 - 3 : ℕ) = 4 by decide, show (7 - 4 : ℕ) = 3 by decide,
    show (7 - 5 : ℕ) = 2 by decide, show (7 - 6 : ℕ) = 1 by decide,
    show (7 - 7 : ℕ) = 0 by decide,
    Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem totientPoly_eq_toPoly_8 (p : ℕ) :
    totientPoly 8 p = toPoly p [4, 6, 2, 4, 2, 2, 1, 1] := by
  unfold totientPoly
  rw [show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [totient_val_1, totient_val_2, totient_val_3, totient_val_4, totient_val_5, totient_val_6,
    totient_val_7, totient_val_8]
  simp only [toPoly, show (8 - 1 : ℕ) = 7 by decide, show (8 - 2 : ℕ) = 6 by decide,
    show (8 - 3 : ℕ) = 5 by decide, show (8 - 4 : ℕ) = 4 by decide,
    show (8 - 5 : ℕ) = 3 by decide, show (8 - 6 : ℕ) = 2 by decide,
    show (8 - 7 : ℕ) = 1 by decide, show (8 - 8 : ℕ) = 0 by decide,
    Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem totientPoly_eq_toPoly_9 (p : ℕ) :
    totientPoly 9 p = toPoly p [6, 4, 6, 2, 4, 2, 2, 1, 1] := by
  unfold totientPoly
  rw [show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [totient_val_1, totient_val_2, totient_val_3, totient_val_4, totient_val_5, totient_val_6,
    totient_val_7, totient_val_8, totient_val_9]
  simp only [toPoly, show (9 - 1 : ℕ) = 8 by decide, show (9 - 2 : ℕ) = 7 by decide,
    show (9 - 3 : ℕ) = 6 by decide, show (9 - 4 : ℕ) = 5 by decide,
    show (9 - 5 : ℕ) = 4 by decide, show (9 - 6 : ℕ) = 3 by decide,
    show (9 - 7 : ℕ) = 2 by decide, show (9 - 8 : ℕ) = 1 by decide,
    show (9 - 9 : ℕ) = 0 by decide,
    Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem totientPoly_eq_toPoly_10 (p : ℕ) :
    totientPoly 10 p = toPoly p [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] := by
  unfold totientPoly
  rw [show Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [totient_val_1, totient_val_2, totient_val_3, totient_val_4, totient_val_5, totient_val_6,
    totient_val_7, totient_val_8, totient_val_9, totient_val_10]
  simp only [toPoly, show (10 - 1 : ℕ) = 9 by decide, show (10 - 2 : ℕ) = 8 by decide,
    show (10 - 3 : ℕ) = 7 by decide, show (10 - 4 : ℕ) = 6 by decide,
    show (10 - 5 : ℕ) = 5 by decide, show (10 - 6 : ℕ) = 4 by decide,
    show (10 - 7 : ℕ) = 3 by decide, show (10 - 8 : ℕ) = 2 by decide,
    show (10 - 9 : ℕ) = 1 by decide, show (10 - 10 : ℕ) = 0 by decide,
    Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem totientPoly_monic_and_deg {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (totientPoly n p).Monic ∧ (totientPoly n p).natDegree = n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold totientPoly
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hlead : C ((Nat.totient 1 : ℕ) : ZMod p) * X ^ (n - 1) = X ^ (n - 1) := by
    simp
  rw [hlead]
  set tail := ∑ k ∈ (Finset.Icc 1 n).erase 1, C ((Nat.totient k : ℕ) : ZMod p) * X ^ (n - k)
  have hlt : tail.degree < (X ^ (n - 1) : (ZMod p)[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hkmem := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact Nat.cast_lt.mpr (by have := hkmem.1; have := hkmem.2; omega)
  have hmon : (X ^ (n - 1) + tail).Monic := (monic_X_pow (n - 1)).add_of_left hlt
  have hdeg : (X ^ (n - 1) + tail).natDegree = n - 1 := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  exact ⟨hmon, hdeg⟩

private theorem dvd_frob_of_irreducible {p : ℕ} [Fact p.Prime] {r : (ZMod p)[X]}
    (hr : Irreducible r) : r ∣ X ^ (p ^ r.natDegree) - X := by
  have : Fact (Irreducible r) := ⟨hr⟩
  let pb := AdjoinRoot.powerBasis hr.ne_zero
  letI : Fintype (AdjoinRoot r) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.toEquiv.symm
  have hfc : Fintype.card (AdjoinRoot r) = p ^ r.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      ZMod.card p, AdjoinRoot.powerBasis_dim]
  have hpow : (AdjoinRoot.root r) ^ (p ^ r.natDegree) = AdjoinRoot.root r := by
    simpa [hfc] using FiniteField.pow_card (AdjoinRoot.root r)
  have hmk : AdjoinRoot.mk r (X ^ (p ^ r.natDegree) - X) = 0 := by
    rw [← AdjoinRoot.aeval_eq]
    simp [hpow]
  exact AdjoinRoot.mk_eq_zero.mp hmk

private theorem irreducible_of_coprime_frob {p : ℕ} (hp : p.Prime) {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : 2 ≤ f.natDegree)
    (hcop : ∀ k : ℕ, 1 ≤ k → k ≤ f.natDegree / 2 → IsCoprime f (X ^ (p ^ k) - X)) :
    Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff]
  refine ⟨hnu, ?_⟩
  intro a b hfab
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hua, hub⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at hfab; exact hf.ne_zero hfab
  have hb0 : b ≠ 0 := by rintro rfl; simp at hfab; exact hf.ne_zero hfab
  have hda : 1 ≤ a.natDegree := by
    by_contra h0
    have hz : a.natDegree = 0 := by omega
    have heq := eq_C_of_natDegree_eq_zero hz
    have hc : a.coeff 0 ≠ 0 := by
      intro hcz; rw [heq, hcz, map_zero] at ha0; exact ha0 rfl
    exact hua (by rw [heq]; exact (isUnit_iff_ne_zero.mpr hc).map C)
  have hdb : 1 ≤ b.natDegree := by
    by_contra h0
    have hz : b.natDegree = 0 := by omega
    have heq := eq_C_of_natDegree_eq_zero hz
    have hc : b.coeff 0 ≠ 0 := by
      intro hcz; rw [heq, hcz, map_zero] at hb0; exact hb0 rfl
    exact hub (by rw [heq]; exact (isUnit_iff_ne_zero.mpr hc).map C)
  have hsum : a.natDegree + b.natDegree = f.natDegree := by
    rw [hfab, natDegree_mul ha0 hb0]
  have hpick : ∃ c : (ZMod p)[X], c ∣ f ∧ ¬ IsUnit c ∧ c.natDegree ≤ f.natDegree / 2 := by
    by_cases hle : a.natDegree ≤ b.natDegree
    · exact ⟨a, ⟨b, hfab⟩, hua, by omega⟩
    · exact ⟨b, ⟨a, by rw [hfab, mul_comm]⟩, hub, by omega⟩
  obtain ⟨c, hcf, hcu, hcd⟩ := hpick
  obtain ⟨r, hr, hrc⟩ := WfDvdMonoid.exists_irreducible_factor hcu
    (by rintro rfl; exact hf.ne_zero (zero_dvd_iff.mp hcf))
  have hrf : r ∣ f := dvd_trans hrc hcf
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrc_le : r.natDegree ≤ c.natDegree := by
    obtain ⟨q, hq⟩ := hrc
    have hc0 : c ≠ 0 := by rintro rfl; exact hf.ne_zero (zero_dvd_iff.mp hcf)
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hc0 hq
    rw [hq, natDegree_mul hr0 hq0]
    omega
  have hr1 : 1 ≤ r.natDegree := by
    by_contra h0
    have hz : r.natDegree = 0 := by omega
    have heq := eq_C_of_natDegree_eq_zero hz
    have hc : r.coeff 0 ≠ 0 := by
      intro hcz; rw [heq, hcz, map_zero] at hr0; exact hr0 rfl
    exact hr.not_isUnit (by rw [heq]; exact (isUnit_iff_ne_zero.mpr hc).map C)
  have hfrob := dvd_frob_of_irreducible hr
  have hcop_r := hcop r.natDegree hr1 (le_trans hrc_le hcd)
  exact hr.not_isUnit (hcop_r.isUnit_of_dvd' hrf hfrob)

-- Case n=6, p=7
private theorem frob_6_1 :
    toPoly 7 [2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 1) - toPoly 7 [2, 6, 4, 0, 1] := by
  have hbase : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 0) - toPoly 7 [0, 1] := frob_dvd_0 7 [2, 4, 2, 2, 1, 1]
  have hpow : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 1 - toPoly 7 [0, 1] := by simp
  have hs0 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 2 - toPoly 7 [0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [0, 1] [0, 1] [0, 0, 1] [] = true))
  have hm0 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 3 - toPoly 7 [0, 0, 0, 1] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [0, 0, 1] [0, 1] [0, 0, 0, 1] [] = true))
  have hpow : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 3 - toPoly 7 [0, 0, 0, 1] := hm0
  have hs1 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 6 - toPoly 7 [2, 2, 5, 0, 6] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [0, 0, 0, 1] [0, 0, 0, 1] [2, 2, 5, 0, 6] [6, 1] = true))
  have hm1 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 7 - toPoly 7 [2, 6, 4, 0, 1] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [2, 2, 5, 0, 6] [0, 1] [2, 6, 4, 0, 1] [6] = true))
  have hpow : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 7 - toPoly 7 [2, 6, 4, 0, 1] := hm1
  exact frob_step_done 7 0 1 rfl hbase hpow
private theorem bez_6_1 :
    IsCoprime (toPoly 7 [2, 4, 2, 2, 1, 1]) (X ^ (7 ^ 1) - X) :=
  isCoprime_of_bezout (by norm_num) frob_6_1 (by decide : checkBezout 7 [2, 4, 2, 2, 1, 1] [2, 6, 4, 0, 1] [3, 3, 6, 6] [1, 6, 3, 2, 1] = true)

private theorem frob_6_2 :
    toPoly 7 [2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 2) - toPoly 7 [1, 6, 6, 3] := by
  have hbase : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 1) - toPoly 7 [2, 6, 4, 0, 1] := frob_6_1
  have hpow : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 1 - toPoly 7 [2, 6, 4, 0, 1] := by simp
  have hs0 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 2 - toPoly 7 [1, 4, 2, 5, 6] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [2, 6, 4, 0, 1] [2, 6, 4, 0, 1] [1, 4, 2, 5, 6] [5, 0, 6, 1] = true))
  have hm0 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 3 - toPoly 7 [2, 5, 2, 0, 6] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [1, 4, 2, 5, 6] [2, 6, 4, 0, 1] [2, 5, 2, 0, 6] [0, 1, 6, 6] = true))
  have hpow : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 3 - toPoly 7 [2, 5, 2, 0, 6] := hm0
  have hs1 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 6 - toPoly 7 [0, 1, 2, 0, 6] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [2, 5, 2, 0, 6] [2, 5, 2, 0, 6] [0, 1, 2, 0, 6] [2, 2, 6, 1] = true))
  have hm1 : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 7 - toPoly 7 [1, 6, 6, 3] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [2, 4, 2, 2, 1, 1] [0, 1, 2, 0, 6] [2, 6, 4, 0, 1] [1, 6, 6, 3] [3, 6, 1, 6] = true))
  have hpow : toPoly 7 [2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [2, 6, 4, 0, 1]) ^ 7 - toPoly 7 [1, 6, 6, 3] := hm1
  exact frob_step_done 7 1 2 rfl hbase hpow
private theorem bez_6_2 :
    IsCoprime (toPoly 7 [2, 4, 2, 2, 1, 1]) (X ^ (7 ^ 2) - X) :=
  isCoprime_of_bezout (by norm_num) frob_6_2 (by decide : checkBezout 7 [2, 4, 2, 2, 1, 1] [1, 6, 6, 3] [3, 1, 5] [2, 4, 4, 6, 3] = true)

-- Case n=7, p=31
private theorem frob_7_1 :
    toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ X ^ (31 ^ 1) - toPoly 31 [9, 10, 25, 5, 0, 28] := by
  have hbase : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ X ^ (31 ^ 0) - toPoly 31 [0, 1] := frob_dvd_0 31 [6, 2, 4, 2, 2, 1, 1]
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 1 - toPoly 31 [0, 1] := by simp
  have hs0 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 2 - toPoly 31 [0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [0, 1] [0, 1] [0, 0, 1] [] = true))
  have hm0 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 3 - toPoly 31 [0, 0, 0, 1] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [0, 0, 1] [0, 1] [0, 0, 0, 1] [] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 3 - toPoly 31 [0, 0, 0, 1] := hm0
  have hs1 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 6 - toPoly 31 [25, 29, 27, 29, 29, 30] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 1] [0, 0, 0, 1] [25, 29, 27, 29, 29, 30] [1] = true))
  have hm1 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 7 - toPoly 31 [6, 27, 2, 29, 0, 30] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [25, 29, 27, 29, 29, 30] [0, 1] [6, 27, 2, 29, 0, 30] [30] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 7 - toPoly 31 [6, 27, 2, 29, 0, 30] := hm1
  have hs2 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 14 - toPoly 31 [1, 3, 23, 28, 27, 10] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [6, 27, 2, 29, 0, 30] [6, 27, 2, 29, 0, 30] [1, 3, 23, 28, 27, 10] [11, 24, 3, 30, 1] = true))
  have hm2 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 15 - toPoly 31 [2, 12, 25, 3, 8, 17] :=
    pow_step_mul rfl hs2 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [1, 3, 23, 28, 27, 10] [0, 1] [2, 12, 25, 3, 8, 17] [10] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 15 - toPoly 31 [2, 12, 25, 3, 8, 17] := hm2
  have hs3 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 30 - toPoly 31 [7, 19, 2, 28, 11, 14] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [2, 12, 25, 3, 8, 17] [2, 12, 25, 3, 8, 17] [7, 19, 2, 28, 11, 14] [15, 5, 8, 14, 10] = true))
  have hm3 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 31 - toPoly 31 [9, 10, 25, 5, 0, 28] :=
    pow_step_mul rfl hs3 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [7, 19, 2, 28, 11, 14] [0, 1] [9, 10, 25, 5, 0, 28] [14] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [0, 1]) ^ 31 - toPoly 31 [9, 10, 25, 5, 0, 28] := hm3
  exact frob_step_done 31 0 1 rfl hbase hpow
private theorem bez_7_1 :
    IsCoprime (toPoly 31 [6, 2, 4, 2, 2, 1, 1]) (X ^ (31 ^ 1) - X) :=
  isCoprime_of_bezout (by norm_num) frob_7_1 (by decide : checkBezout 31 [6, 2, 4, 2, 2, 1, 1] [9, 10, 25, 5, 0, 28] [4, 17, 3, 18, 7] [25, 11, 5, 19, 29, 23] = true)

private theorem frob_7_2 :
    toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ X ^ (31 ^ 2) - toPoly 31 [27, 15, 22, 11, 25, 15] := by
  have hbase : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ X ^ (31 ^ 1) - toPoly 31 [9, 10, 25, 5, 0, 28] := frob_7_1
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 1 - toPoly 31 [9, 10, 25, 5, 0, 28] := by simp
  have hs0 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 2 - toPoly 31 [9, 16, 28, 26, 20, 6] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [9, 10, 25, 5, 0, 28] [9, 10, 25, 5, 0, 28] [9, 16, 28, 26, 20, 6] [12, 13, 23, 22, 9] = true))
  have hm0 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 3 - toPoly 31 [10, 28, 1, 0, 2, 12] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [9, 16, 28, 26, 20, 6] [9, 10, 25, 5, 0, 28] [10, 28, 1, 0, 2, 12] [17, 8, 30, 20, 13] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 3 - toPoly 31 [10, 28, 1, 0, 2, 12] := hm0
  have hs1 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 6 - toPoly 31 [12, 0, 19, 29, 25, 9] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [10, 28, 1, 0, 2, 12] [10, 28, 1, 0, 2, 12] [12, 0, 19, 29, 25, 9] [25, 23, 29, 28, 20] = true))
  have hm1 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 7 - toPoly 31 [28, 17, 15, 9, 19, 7] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [12, 0, 19, 29, 25, 9] [9, 10, 25, 5, 0, 28] [28, 17, 15, 9, 19, 7] [3, 11, 29, 14, 4] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 7 - toPoly 31 [28, 17, 15, 9, 19, 7] := hm1
  have hs2 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 14 - toPoly 31 [10, 25, 9, 28, 8, 18] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [28, 17, 15, 9, 19, 7] [28, 17, 15, 9, 19, 7] [10, 25, 9, 28, 8, 18] [5, 3, 17, 0, 18] = true))
  have hm2 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 15 - toPoly 31 [23, 14, 5, 3, 12, 10] :=
    pow_step_mul rfl hs2 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [10, 25, 9, 28, 8, 18] [9, 10, 25, 5, 0, 28] [23, 14, 5, 3, 12, 10] [6, 24, 22, 30, 8] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 15 - toPoly 31 [23, 14, 5, 3, 12, 10] := hm2
  have hs3 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 30 - toPoly 31 [18, 28, 26, 21, 13, 13] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [23, 14, 5, 3, 12, 10] [23, 14, 5, 3, 12, 10] [18, 28, 26, 21, 13, 13] [18, 14, 19, 16, 7] = true))
  have hm3 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 31 - toPoly 31 [27, 15, 22, 11, 25, 15] :=
    pow_step_mul rfl hs3 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [18, 28, 26, 21, 13, 13] [9, 10, 25, 5, 0, 28] [27, 15, 22, 11, 25, 15] [7, 0, 18, 0, 23] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [9, 10, 25, 5, 0, 28]) ^ 31 - toPoly 31 [27, 15, 22, 11, 25, 15] := hm3
  exact frob_step_done 31 1 2 rfl hbase hpow
private theorem bez_7_2 :
    IsCoprime (toPoly 31 [6, 2, 4, 2, 2, 1, 1]) (X ^ (31 ^ 2) - X) :=
  isCoprime_of_bezout (by norm_num) frob_7_2 (by decide : checkBezout 31 [6, 2, 4, 2, 2, 1, 1] [27, 15, 22, 11, 25, 15] [30, 23, 28, 14, 18] [6, 24, 30, 1, 4, 5] = true)

private theorem frob_7_3 :
    toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ X ^ (31 ^ 3) - toPoly 31 [7, 20, 19, 2, 10, 29] := by
  have hbase : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ X ^ (31 ^ 2) - toPoly 31 [27, 15, 22, 11, 25, 15] := frob_7_2
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 1 - toPoly 31 [27, 15, 22, 11, 25, 15] := by simp
  have hs0 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 2 - toPoly 31 [16, 12, 27, 30, 12, 12] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [27, 15, 22, 11, 25, 15] [27, 15, 22, 11, 25, 15] [16, 12, 27, 30, 12, 12] [0, 9, 11, 29, 8] = true))
  have hm0 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 3 - toPoly 31 [15, 9, 29, 28, 5, 11] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [16, 12, 27, 30, 12, 12] [27, 15, 22, 11, 25, 15] [15, 9, 29, 28, 5, 11] [23, 28, 5, 21, 25] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 3 - toPoly 31 [15, 9, 29, 28, 5, 11] := hm0
  have hs1 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 6 - toPoly 31 [29, 6, 6, 21, 8, 4] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [15, 9, 29, 28, 5, 11] [15, 9, 29, 28, 5, 11] [29, 6, 6, 21, 8, 4] [12, 9, 7, 20, 28] = true))
  have hm1 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 7 - toPoly 31 [23, 15, 12, 20, 15, 21] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [29, 6, 6, 21, 8, 4] [27, 15, 22, 11, 25, 15] [23, 15, 12, 20, 15, 21] [13, 10, 0, 5, 29] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 7 - toPoly 31 [23, 15, 12, 20, 15, 21] := hm1
  have hs2 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 14 - toPoly 31 [8, 11, 1, 16, 7, 13] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [23, 15, 12, 20, 15, 21] [23, 15, 12, 20, 15, 21] [8, 11, 1, 16, 7, 13] [30, 5, 25, 3, 7] = true))
  have hm2 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 15 - toPoly 31 [21, 8, 19, 23, 16] :=
    pow_step_mul rfl hs2 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [8, 11, 1, 16, 7, 13] [27, 15, 22, 11, 25, 15] [21, 8, 19, 23, 16] [17, 16, 26, 18, 9] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 15 - toPoly 31 [21, 8, 19, 23, 16] := hm2
  have hs3 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 30 - toPoly 31 [5, 18, 18, 5, 26, 9] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [21, 8, 19, 23, 16] [21, 8, 19, 23, 16] [5, 18, 18, 5, 26, 9] [21, 15, 8] = true))
  have hm3 : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 31 - toPoly 31 [7, 20, 19, 2, 10, 29] :=
    pow_step_mul rfl hs3 (checkStep_dvd (by norm_num) (by decide : checkStep 31 [6, 2, 4, 2, 2, 1, 1] [5, 18, 18, 5, 26, 9] [27, 15, 22, 11, 25, 15] [7, 20, 19, 2, 10, 29] [11, 9, 12, 15, 11] = true))
  have hpow : toPoly 31 [6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 31 [27, 15, 22, 11, 25, 15]) ^ 31 - toPoly 31 [7, 20, 19, 2, 10, 29] := hm3
  exact frob_step_done 31 2 3 rfl hbase hpow
private theorem bez_7_3 :
    IsCoprime (toPoly 31 [6, 2, 4, 2, 2, 1, 1]) (X ^ (31 ^ 3) - X) :=
  isCoprime_of_bezout (by norm_num) frob_7_3 (by decide : checkBezout 31 [6, 2, 4, 2, 2, 1, 1] [7, 20, 19, 2, 10, 29] [2, 14, 30, 25, 19] [25, 17, 19, 16, 23, 25] = true)

-- Case n=8, p=13
private theorem frob_8_1 :
    toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (13 ^ 1) - toPoly 13 [12, 6, 5, 8, 7, 12, 12] := by
  have hbase : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (13 ^ 0) - toPoly 13 [0, 1] := frob_dvd_0 13 [4, 6, 2, 4, 2, 2, 1, 1]
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 1 - toPoly 13 [0, 1] := by simp
  have hs0 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 2 - toPoly 13 [0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [0, 1] [0, 1] [0, 0, 1] [] = true))
  have hm0 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 3 - toPoly 13 [0, 0, 0, 1] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 1] [0, 1] [0, 0, 0, 1] [] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 3 - toPoly 13 [0, 0, 0, 1] := hm0
  have hs1 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 6 - toPoly 13 [0, 0, 0, 0, 0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 1] [0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 1] [] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 6 - toPoly 13 [0, 0, 0, 0, 0, 0, 1] := hs1
  have hs2 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 12 - toPoly 13 [1, 12, 9, 1, 6, 9, 10] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 1] [1, 12, 9, 1, 6, 9, 10] [3, 12, 1, 12, 12, 1] = true))
  have hm2 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 13 - toPoly 13 [12, 6, 5, 8, 7, 12, 12] :=
    pow_step_mul rfl hs2 (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [1, 12, 9, 1, 6, 9, 10] [0, 1] [12, 6, 5, 8, 7, 12, 12] [10] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [0, 1]) ^ 13 - toPoly 13 [12, 6, 5, 8, 7, 12, 12] := hm2
  exact frob_step_done 13 0 1 rfl hbase hpow
private theorem bez_8_1 :
    IsCoprime (toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (13 ^ 1) - X) :=
  isCoprime_of_bezout (by norm_num) frob_8_1 (by decide : checkBezout 13 [4, 6, 2, 4, 2, 2, 1, 1] [12, 6, 5, 8, 7, 12, 12] [5, 5, 7, 8, 5] [6, 2, 4, 0, 8, 5] = true)

private theorem frob_8_2 :
    toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (13 ^ 2) - toPoly 13 [11, 8, 8, 7, 11, 7, 6] := by
  have hbase : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (13 ^ 1) - toPoly 13 [12, 6, 5, 8, 7, 12, 12] := frob_8_1
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 1 - toPoly 13 [12, 6, 5, 8, 7, 12, 12] := by simp
  have hs0 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 2 - toPoly 13 [12, 3, 7, 2, 5, 8, 10] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [12, 6, 5, 8, 7, 12, 12] [12, 6, 5, 8, 7, 12, 12] [12, 3, 7, 2, 5, 8, 10] [7, 2, 8, 10, 1, 1] = true))
  have hm0 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 3 - toPoly 13 [9, 11, 1, 6, 5, 2, 7] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [12, 3, 7, 2, 5, 8, 10] [12, 6, 5, 8, 7, 12, 12] [9, 11, 1, 6, 5, 2, 7] [11, 11, 2, 7, 5, 3] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 3 - toPoly 13 [9, 11, 1, 6, 5, 2, 7] := hm0
  have hs1 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 6 - toPoly 13 [2, 6, 3, 3, 6, 12, 6] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [9, 11, 1, 6, 5, 2, 7] [9, 11, 1, 6, 5, 2, 7] [2, 6, 3, 3, 6, 12, 6] [10, 7, 12, 10, 5, 10] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 6 - toPoly 13 [2, 6, 3, 3, 6, 12, 6] := hs1
  have hs2 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 12 - toPoly 13 [3, 7, 12, 2, 5, 1, 8] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [2, 6, 3, 3, 6, 12, 6] [2, 6, 3, 3, 6, 12, 6] [3, 7, 12, 2, 5, 1, 8] [10, 12, 12, 10, 4, 10] = true))
  have hm2 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 13 - toPoly 13 [11, 8, 8, 7, 11, 7, 6] :=
    pow_step_mul rfl hs2 (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [3, 7, 12, 2, 5, 1, 8] [12, 6, 5, 8, 7, 12, 12] [11, 8, 8, 7, 11, 7, 6] [3, 6, 2, 2, 12, 5] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [12, 6, 5, 8, 7, 12, 12]) ^ 13 - toPoly 13 [11, 8, 8, 7, 11, 7, 6] := hm2
  exact frob_step_done 13 1 2 rfl hbase hpow
private theorem bez_8_2 :
    IsCoprime (toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (13 ^ 2) - X) :=
  isCoprime_of_bezout (by norm_num) frob_8_2 (by decide : checkBezout 13 [4, 6, 2, 4, 2, 2, 1, 1] [11, 8, 8, 7, 11, 7, 6] [11, 8, 12, 6, 7, 6] [2, 4, 3, 1, 1, 12, 12] = true)

private theorem frob_8_3 :
    toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (13 ^ 3) - toPoly 13 [9, 5, 0, 10, 8, 11, 7] := by
  have hbase : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (13 ^ 2) - toPoly 13 [11, 8, 8, 7, 11, 7, 6] := frob_8_2
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 1 - toPoly 13 [11, 8, 8, 7, 11, 7, 6] := by simp
  have hs0 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 2 - toPoly 13 [0, 4, 5, 1, 12, 1, 6] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [11, 8, 8, 7, 11, 7, 6] [11, 8, 8, 7, 11, 7, 6] [0, 4, 5, 1, 12, 1, 6] [1, 9, 9, 9, 9, 10] = true))
  have hm0 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 3 - toPoly 13 [3, 3, 8, 4, 12, 11, 3] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [0, 4, 5, 1, 12, 1, 6] [11, 8, 8, 7, 11, 7, 6] [3, 3, 8, 4, 12, 11, 3] [9, 0, 12, 9, 12, 10] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 3 - toPoly 13 [3, 3, 8, 4, 12, 11, 3] := hm0
  have hs1 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 6 - toPoly 13 [11, 12, 3, 0, 11, 11, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [3, 3, 8, 4, 12, 11, 3] [3, 3, 8, 4, 12, 11, 3] [11, 12, 3, 0, 11, 11, 1] [6, 12, 12, 1, 5, 9] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 6 - toPoly 13 [11, 12, 3, 0, 11, 11, 1] := hs1
  have hs2 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 12 - toPoly 13 [0, 10, 5, 10, 3, 10, 11] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [11, 12, 3, 0, 11, 11, 1] [11, 12, 3, 0, 11, 11, 1] [0, 10, 5, 10, 3, 10, 11] [1, 10, 0, 3, 8, 1] = true))
  have hm2 : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 13 - toPoly 13 [9, 5, 0, 10, 8, 11, 7] :=
    pow_step_mul rfl hs2 (checkStep_dvd (by norm_num) (by decide : checkStep 13 [4, 6, 2, 4, 2, 2, 1, 1] [0, 10, 5, 10, 3, 10, 11] [11, 8, 8, 7, 11, 7, 6] [9, 5, 0, 10, 8, 11, 7] [1, 2, 1, 6, 6, 1] = true))
  have hpow : toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 13 [11, 8, 8, 7, 11, 7, 6]) ^ 13 - toPoly 13 [9, 5, 0, 10, 8, 11, 7] := hm2
  exact frob_step_done 13 2 3 rfl hbase hpow
private theorem bez_8_3 :
    IsCoprime (toPoly 13 [4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (13 ^ 3) - X) :=
  isCoprime_of_bezout (by norm_num) frob_8_3 (by decide : checkBezout 13 [4, 6, 2, 4, 2, 2, 1, 1] [9, 5, 0, 10, 8, 11, 7] [4, 1, 12, 11, 3, 2] [7, 1, 10, 9, 2, 0, 9] = true)

-- Case n=9, p=67
private theorem frob_9_1 :
    toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 1) - toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41] := by
  have hbase : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 0) - toPoly 67 [0, 1] := frob_dvd_0 67 [6, 4, 6, 2, 4, 2, 2, 1, 1]
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 1 - toPoly 67 [0, 1] := by simp
  have hs0 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 2 - toPoly 67 [0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 1] [0, 1] [0, 0, 1] [] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 2 - toPoly 67 [0, 0, 1] := hs0
  have hs1 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 4 - toPoly 67 [0, 0, 0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 4 - toPoly 67 [0, 0, 0, 0, 1] := hs1
  have hs2 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 8 - toPoly 67 [61, 63, 61, 65, 63, 65, 65, 66] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 0, 1] [0, 0, 0, 0, 1] [61, 63, 61, 65, 63, 65, 65, 66] [1] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 8 - toPoly 67 [61, 63, 61, 65, 63, 65, 65, 66] := hs2
  have hs3 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 16 - toPoly 67 [25, 45, 47, 53, 53, 43, 2, 62] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [61, 63, 61, 65, 63, 65, 65, 66] [61, 63, 61, 65, 63, 65, 65, 66] [25, 45, 47, 53, 53, 43, 2, 62] [13, 3, 3, 5, 3, 3, 1] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 16 - toPoly 67 [25, 45, 47, 53, 53, 43, 2, 62] := hs3
  have hs4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 32 - toPoly 67 [16, 9, 0, 42, 51, 38, 13, 37] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [25, 45, 47, 53, 53, 43, 2, 62] [25, 45, 47, 53, 53, 43, 2, 62] [16, 9, 0, 42, 51, 38, 13, 37] [1, 49, 59, 46, 38, 22, 25] = true))
  have hm4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 33 - toPoly 67 [46, 2, 55, 60, 28, 44, 31, 43] :=
    pow_step_mul rfl hs4 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [16, 9, 0, 42, 51, 38, 13, 37] [0, 1] [46, 2, 55, 60, 28, 44, 31, 43] [37] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 33 - toPoly 67 [46, 2, 55, 60, 28, 44, 31, 43] := hm4
  have hs5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 66 - toPoly 67 [37, 42, 25, 60, 42, 32, 46, 5] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [46, 2, 55, 60, 28, 44, 31, 43] [46, 2, 55, 60, 28, 44, 31, 43] [37, 42, 25, 60, 42, 32, 46, 5] [45, 16, 36, 43, 29, 13, 40] = true))
  have hm5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 67 - toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41] :=
    pow_step_mul rfl hs5 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [37, 42, 25, 60, 42, 32, 46, 5] [0, 1] [37, 17, 12, 15, 40, 32, 22, 41] [5] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [0, 1]) ^ 67 - toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41] := hm5
  exact frob_step_done 67 0 1 rfl hbase hpow
private theorem bez_9_1 :
    IsCoprime (toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (67 ^ 1) - X) :=
  isCoprime_of_bezout (by norm_num) frob_9_1 (by decide : checkBezout 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [37, 17, 12, 15, 40, 32, 22, 41] [0, 38, 10, 51, 57, 13, 24] [29, 32, 0, 4, 17, 30, 25, 37] = true)

private theorem frob_9_2 :
    toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 2) - toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66] := by
  have hbase : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 1) - toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41] := frob_9_1
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 1 - toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41] := by simp
  have hs0 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 2 - toPoly 67 [31, 59, 59, 26, 59, 14, 14, 28] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [37, 17, 12, 15, 40, 32, 22, 41] [37, 17, 12, 15, 40, 32, 22, 41] [31, 59, 59, 26, 59, 14, 14, 28] [22, 40, 26, 50, 25, 56, 6] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 2 - toPoly 67 [31, 59, 59, 26, 59, 14, 14, 28] := hs0
  have hs1 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 4 - toPoly 67 [18, 37, 53, 65, 15, 39, 51, 41] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [31, 59, 59, 26, 59, 14, 14, 28] [31, 59, 59, 26, 59, 14, 14, 28] [18, 37, 53, 65, 15, 39, 51, 41] [12, 26, 35, 36, 15, 0, 47] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 4 - toPoly 67 [18, 37, 53, 65, 15, 39, 51, 41] := hs1
  have hs2 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 8 - toPoly 67 [6, 35, 60, 3, 27, 53, 40, 37] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [18, 37, 53, 65, 15, 39, 51, 41] [18, 37, 53, 65, 15, 39, 51, 41] [6, 35, 60, 3, 27, 53, 40, 37] [53, 58, 9, 57, 3, 22, 6] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 8 - toPoly 67 [6, 35, 60, 3, 27, 53, 40, 37] := hs2
  have hs3 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 16 - toPoly 67 [47, 61, 60, 2, 42, 42, 18, 62] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [6, 35, 60, 3, 27, 53, 40, 37] [6, 35, 60, 3, 27, 53, 40, 37] [47, 61, 60, 2, 42, 42, 18, 62] [54, 35, 47, 63, 54, 50, 29] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 16 - toPoly 67 [47, 61, 60, 2, 42, 42, 18, 62] := hs3
  have hs4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 32 - toPoly 67 [5, 31, 52, 54, 48, 28, 44, 29] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [47, 61, 60, 2, 42, 42, 18, 62] [47, 61, 60, 2, 42, 42, 18, 62] [5, 31, 52, 54, 48, 28, 44, 29] [10, 17, 45, 53, 59, 63, 25] = true))
  have hm4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 33 - toPoly 67 [29, 5, 51, 22, 19, 14, 4, 18] :=
    pow_step_mul rfl hs4 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [5, 31, 52, 54, 48, 28, 44, 29] [37, 17, 12, 15, 40, 32, 22, 41] [29, 5, 51, 22, 19, 14, 4, 18] [26, 42, 21, 51, 16, 47, 50] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 33 - toPoly 67 [29, 5, 51, 22, 19, 14, 4, 18] := hm4
  have hs5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 66 - toPoly 67 [64, 29, 2, 3, 29, 41, 11, 52] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [29, 5, 51, 22, 19, 14, 4, 18] [29, 5, 51, 22, 19, 14, 4, 18] [64, 29, 2, 3, 29, 41, 11, 52] [29, 13, 46, 54, 52, 21, 56] = true))
  have hm5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 67 - toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66] :=
    pow_step_mul rfl hs5 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [64, 29, 2, 3, 29, 41, 11, 52] [37, 17, 12, 15, 40, 32, 22, 41] [41, 22, 17, 27, 25, 61, 9, 66] [64, 57, 6, 66, 61, 66, 55] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [37, 17, 12, 15, 40, 32, 22, 41]) ^ 67 - toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66] := hm5
  exact frob_step_done 67 1 2 rfl hbase hpow
private theorem bez_9_2 :
    IsCoprime (toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (67 ^ 2) - X) :=
  isCoprime_of_bezout (by norm_num) frob_9_2 (by decide : checkBezout 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [41, 22, 17, 27, 25, 61, 9, 66] [0, 22, 15, 3, 29, 15, 16] [18, 66, 41, 18, 39, 14, 41, 16] = true)

private theorem frob_9_3 :
    toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 3) - toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36] := by
  have hbase : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 2) - toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66] := frob_9_2
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 1 - toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66] := by simp
  have hs0 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 2 - toPoly 67 [37, 19, 11, 66, 48, 48, 19, 59] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [41, 22, 17, 27, 25, 61, 9, 66] [41, 22, 17, 27, 25, 61, 9, 66] [37, 19, 11, 66, 48, 48, 19, 59] [6, 59, 9, 36, 43, 48, 1] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 2 - toPoly 67 [37, 19, 11, 66, 48, 48, 19, 59] := hs0
  have hs1 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 4 - toPoly 67 [63, 58, 55, 35, 63, 11, 5, 37] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [37, 19, 11, 66, 48, 48, 19, 59] [37, 19, 11, 66, 48, 48, 19, 59] [63, 58, 55, 35, 63, 11, 5, 37] [39, 20, 45, 22, 34, 34, 64] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 4 - toPoly 67 [63, 58, 55, 35, 63, 11, 5, 37] := hs1
  have hs2 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 8 - toPoly 67 [37, 6, 16, 30, 40, 65, 8, 45] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [63, 58, 55, 35, 63, 11, 5, 37] [63, 58, 55, 35, 63, 11, 5, 37] [37, 6, 16, 30, 40, 65, 8, 45] [30, 58, 14, 41, 38, 6, 29] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 8 - toPoly 67 [37, 6, 16, 30, 40, 65, 8, 45] := hs2
  have hs3 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 16 - toPoly 67 [25, 31, 33, 7, 20, 32, 63, 51] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [37, 6, 16, 30, 40, 65, 8, 45] [37, 6, 16, 30, 40, 65, 8, 45] [25, 31, 33, 7, 20, 32, 63, 51] [23, 20, 61, 31, 20, 35, 15] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 16 - toPoly 67 [25, 31, 33, 7, 20, 32, 63, 51] := hs3
  have hs4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 32 - toPoly 67 [39, 64, 35, 29, 53, 21, 52, 59] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [25, 31, 33, 7, 20, 32, 63, 51] [25, 31, 33, 7, 20, 32, 63, 51] [39, 64, 35, 29, 53, 21, 52, 59] [53, 56, 4, 39, 15, 6, 55] = true))
  have hm4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 33 - toPoly 67 [56, 41, 28, 27, 16, 24, 27, 28] :=
    pow_step_mul rfl hs4 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [39, 64, 35, 29, 53, 21, 52, 59] [41, 22, 17, 27, 25, 61, 9, 66] [56, 41, 28, 27, 16, 24, 27, 28] [45, 41, 16, 65, 8, 2, 8] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 33 - toPoly 67 [56, 41, 28, 27, 16, 24, 27, 28] := hm4
  have hs5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 66 - toPoly 67 [46, 55, 57, 35, 54, 47, 9, 63] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [56, 41, 28, 27, 16, 24, 27, 28] [56, 41, 28, 27, 16, 24, 27, 28] [46, 55, 57, 35, 54, 47, 9, 63] [46, 22, 18, 61, 45, 58, 47] = true))
  have hm5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 67 - toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36] :=
    pow_step_mul rfl hs5 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [46, 55, 57, 35, 54, 47, 9, 63] [41, 22, 17, 27, 25, 61, 9, 66] [19, 29, 24, 64, 45, 19, 14, 36] [32, 27, 31, 5, 32, 18, 4] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [41, 22, 17, 27, 25, 61, 9, 66]) ^ 67 - toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36] := hm5
  exact frob_step_done 67 2 3 rfl hbase hpow
private theorem bez_9_3 :
    IsCoprime (toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (67 ^ 3) - X) :=
  isCoprime_of_bezout (by norm_num) frob_9_3 (by decide : checkBezout 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [19, 29, 24, 64, 45, 19, 14, 36] [18, 10, 12, 28, 50, 49, 50] [12, 60, 40, 20, 40, 10, 59, 47] = true)

private theorem frob_9_4 :
    toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 4) - toPoly 67 [0, 57, 32, 43, 33, 17, 52, 19] := by
  have hbase : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (67 ^ 3) - toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36] := frob_9_3
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 1 - toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36] := by simp
  have hs0 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 2 - toPoly 67 [61, 50, 2, 15, 25, 0, 54, 38] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [19, 29, 24, 64, 45, 19, 14, 36] [19, 29, 24, 64, 45, 19, 14, 36] [61, 50, 2, 15, 25, 0, 54, 38] [50, 8, 2, 17, 64, 47, 23] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 2 - toPoly 67 [61, 50, 2, 15, 25, 0, 54, 38] := hs0
  have hs1 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 4 - toPoly 67 [57, 3, 44, 57, 9, 24, 44, 32] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [61, 50, 2, 15, 25, 0, 54, 38] [61, 50, 2, 15, 25, 0, 54, 38] [57, 3, 44, 57, 9, 24, 44, 32] [30, 47, 9, 9, 48, 47, 37] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 4 - toPoly 67 [57, 3, 44, 57, 9, 24, 44, 32] := hs1
  have hs2 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 8 - toPoly 67 [21, 66, 53, 58, 61, 19, 50, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [57, 3, 44, 57, 9, 24, 44, 32] [57, 3, 44, 57, 9, 24, 44, 32] [21, 66, 53, 58, 61, 19, 50, 1] [2, 0, 45, 37, 34, 50, 19] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 8 - toPoly 67 [21, 66, 53, 58, 61, 19, 50, 1] := hs2
  have hs3 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 16 - toPoly 67 [41, 3, 29, 57, 29, 27, 64, 46] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [21, 66, 53, 58, 61, 19, 50, 1] [21, 66, 53, 58, 61, 19, 50, 1] [41, 3, 29, 57, 29, 27, 64, 46] [22, 56, 39, 55, 25, 32, 1] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 16 - toPoly 67 [41, 3, 29, 57, 29, 27, 64, 46] := hs3
  have hs4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 32 - toPoly 67 [21, 38, 39, 57, 26, 40, 6, 13] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [41, 3, 29, 57, 29, 27, 64, 46] [41, 3, 29, 57, 29, 27, 64, 46] [21, 38, 39, 57, 26, 40, 6, 13] [31, 14, 16, 60, 50, 20, 39] = true))
  have hm4 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 33 - toPoly 67 [52, 52, 58, 0, 29, 10, 30, 62] :=
    pow_step_mul rfl hs4 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [21, 38, 39, 57, 26, 40, 6, 13] [19, 29, 24, 64, 45, 19, 14, 36] [52, 52, 58, 0, 29, 10, 30, 62] [2, 22, 41, 25, 34, 64, 66] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 33 - toPoly 67 [52, 52, 58, 0, 29, 10, 30, 62] := hm4
  have hs5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 66 - toPoly 67 [63, 28, 61, 9, 2, 37, 16, 7] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [52, 52, 58, 0, 29, 10, 30, 62] [52, 52, 58, 0, 29, 10, 30, 62] [63, 28, 61, 9, 2, 37, 16, 7] [27, 30, 3, 36, 3, 10, 25] = true))
  have hm5 : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 67 - toPoly 67 [0, 57, 32, 43, 33, 17, 52, 19] :=
    pow_step_mul rfl hs5 (checkStep_dvd (by norm_num) (by decide : checkStep 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [63, 28, 61, 9, 2, 37, 16, 7] [19, 29, 24, 64, 45, 19, 14, 36] [0, 57, 32, 43, 33, 17, 52, 19] [32, 5, 15, 36, 26, 20, 51] = true))
  have hpow : toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 67 [19, 29, 24, 64, 45, 19, 14, 36]) ^ 67 - toPoly 67 [0, 57, 32, 43, 33, 17, 52, 19] := hm5
  exact frob_step_done 67 3 4 rfl hbase hpow
private theorem bez_9_4 :
    IsCoprime (toPoly 67 [6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (67 ^ 4) - X) :=
  isCoprime_of_bezout (by norm_num) frob_9_4 (by decide : checkBezout 67 [6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 57, 32, 43, 33, 17, 52, 19] [56, 29, 2, 10, 57, 36, 11] [24, 45, 62, 39, 4, 47, 16, 10] = true)

-- Case n=10, p=7
private theorem frob_10_1 :
    toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 1) - toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1] := by
  have hbase : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 0) - toPoly 7 [0, 1] := frob_dvd_0 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1]
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 1 - toPoly 7 [0, 1] := by simp
  have hs0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 2 - toPoly 7 [0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 1] [0, 1] [0, 0, 1] [] = true))
  have hm0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 3 - toPoly 7 [0, 0, 0, 1] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 1] [0, 1] [0, 0, 0, 1] [] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 3 - toPoly 7 [0, 0, 0, 1] := hm0
  have hs1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 6 - toPoly 7 [0, 0, 0, 0, 0, 0, 1] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 1] [0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 1] [] = true))
  have hm1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 7 - toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 0, 0, 0, 1] [0, 1] [0, 0, 0, 0, 0, 0, 0, 1] [] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 1]) ^ 7 - toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1] := hm1
  exact frob_step_done 7 0 1 rfl hbase hpow
private theorem bez_10_1 :
    IsCoprime (toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (7 ^ 1) - X) :=
  isCoprime_of_bezout (by norm_num) frob_10_1 (by decide : checkBezout 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 0, 0, 0, 0, 1] [2, 5, 5, 5, 2, 1, 3] [4, 2, 5, 1, 0, 6, 5, 3, 4] = true)

private theorem frob_10_2 :
    toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 2) - toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4] := by
  have hbase : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 1) - toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1] := frob_10_1
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 1 - toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1] := by simp
  have hs0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 2 - toPoly 7 [2, 0, 4, 5, 6, 4, 0, 3, 4] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 1] [2, 0, 4, 5, 6, 4, 0, 3, 4] [3, 6, 1, 6, 6, 1] = true))
  have hm0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 3 - toPoly 7 [3, 6, 3, 1, 3, 1, 3, 0, 1] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [2, 0, 4, 5, 6, 4, 0, 3, 4] [0, 0, 0, 0, 0, 0, 0, 1] [3, 6, 3, 1, 3, 1, 3, 0, 1] [1, 4, 1, 5, 0, 6, 4] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 3 - toPoly 7 [3, 6, 3, 1, 3, 1, 3, 0, 1] := hm0
  have hs1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 6 - toPoly 7 [2, 0, 0, 3, 3, 4, 5, 4, 2] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [3, 6, 3, 1, 3, 1, 3, 0, 1] [3, 6, 3, 1, 3, 1, 3, 0, 1] [2, 0, 0, 3, 3, 4, 5, 4, 2] [0, 2, 0, 6, 4, 5, 6, 1] = true))
  have hm1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 7 - toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [2, 0, 0, 3, 3, 4, 5, 4, 2] [0, 0, 0, 0, 0, 0, 0, 1] [4, 1, 2, 2, 1, 4, 0, 6, 4] [6, 3, 3, 4, 6, 2, 2] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [0, 0, 0, 0, 0, 0, 0, 1]) ^ 7 - toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4] := hm1
  exact frob_step_done 7 1 2 rfl hbase hpow
private theorem bez_10_2 :
    IsCoprime (toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (7 ^ 2) - X) :=
  isCoprime_of_bezout (by norm_num) frob_10_2 (by decide : checkBezout 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [4, 1, 2, 2, 1, 4, 0, 6, 4] [6, 4, 2, 2, 5, 0, 1, 6] [3, 1, 2, 1, 5, 1, 3, 4, 2] = true)

private theorem frob_10_3 :
    toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 3) - toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4] := by
  have hbase : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 2) - toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4] := frob_10_2
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 1 - toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4] := by simp
  have hs0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 2 - toPoly 7 [3, 2, 3, 1, 1, 6, 2, 2, 3] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [4, 1, 2, 2, 1, 4, 0, 6, 4] [4, 1, 2, 2, 1, 4, 0, 6, 4] [3, 2, 3, 1, 1, 6, 2, 2, 3] [5, 1, 4, 6, 6, 0, 4, 2] = true))
  have hm0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 3 - toPoly 7 [0, 1, 3, 4, 4, 3, 5, 3, 5] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [3, 2, 3, 1, 1, 6, 2, 2, 3] [4, 1, 2, 2, 1, 4, 0, 6, 4] [0, 1, 3, 4, 4, 3, 5, 3, 5] [3, 5, 6, 4, 0, 3, 0, 5] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 3 - toPoly 7 [0, 1, 3, 4, 4, 3, 5, 3, 5] := hm0
  have hs1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 6 - toPoly 7 [3, 2, 6, 5, 2, 2, 2, 6, 5] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 1, 3, 4, 4, 3, 5, 3, 5] [0, 1, 3, 4, 4, 3, 5, 3, 5] [3, 2, 6, 5, 2, 2, 2, 6, 5] [1, 5, 6, 4, 3, 4, 5, 4] = true))
  have hm1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 7 - toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [3, 2, 6, 5, 2, 2, 2, 6, 5] [4, 1, 2, 2, 1, 4, 0, 6, 4] [3, 0, 6, 4, 4, 3, 1, 4] [4, 2, 3, 6, 4, 5, 6, 6] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [4, 1, 2, 2, 1, 4, 0, 6, 4]) ^ 7 - toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4] := hm1
  exact frob_step_done 7 2 3 rfl hbase hpow
private theorem bez_10_3 :
    IsCoprime (toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (7 ^ 3) - X) :=
  isCoprime_of_bezout (by norm_num) frob_10_3 (by decide : checkBezout 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [3, 0, 6, 4, 4, 3, 1, 4] [5, 6, 3, 1, 6, 2, 2] [3, 4, 3, 1, 0, 2, 0, 0, 3] = true)

private theorem frob_10_4 :
    toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 4) - toPoly 7 [0, 0, 4, 0, 3, 3, 0, 2] := by
  have hbase : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ X ^ (7 ^ 3) - toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4] := frob_10_3
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 1 - toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4] := by simp
  have hs0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 2 - toPoly 7 [1, 6, 6, 5, 4, 5, 0, 2, 3] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [3, 0, 6, 4, 4, 3, 1, 4] [3, 0, 6, 4, 4, 3, 1, 4] [1, 6, 6, 5, 4, 5, 0, 2, 3] [2, 6, 0, 1, 6, 2] = true))
  have hm0 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 3 - toPoly 7 [4, 5, 6, 5, 4, 1, 6, 2, 6] :=
    pow_step_mul rfl hs0 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [1, 6, 6, 5, 4, 5, 0, 2, 3] [3, 0, 6, 4, 4, 3, 1, 4] [4, 5, 6, 5, 4, 1, 6, 2, 6] [5, 1, 5, 0, 2, 6, 5] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 3 - toPoly 7 [4, 5, 6, 5, 4, 1, 6, 2, 6] := hm0
  have hs1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 6 - toPoly 7 [0, 5, 3, 4, 6, 0, 4, 6, 2] :=
    pow_step_sq rfl hpow (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [4, 5, 6, 5, 4, 1, 6, 2, 6] [4, 5, 6, 5, 4, 1, 6, 2, 6] [0, 5, 3, 4, 6, 0, 4, 6, 2] [4, 1, 5, 6, 0, 2, 2, 1] = true))
  have hm1 : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 7 - toPoly 7 [0, 0, 4, 0, 3, 3, 0, 2] :=
    pow_step_mul rfl hs1 (checkStep_dvd (by norm_num) (by decide : checkStep 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 5, 3, 4, 6, 0, 4, 6, 2] [3, 0, 6, 4, 4, 3, 1, 4] [0, 0, 4, 0, 3, 3, 0, 2] [0, 2, 0, 5, 1, 4, 1] = true))
  have hpow : toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] ∣ (toPoly 7 [3, 0, 6, 4, 4, 3, 1, 4]) ^ 7 - toPoly 7 [0, 0, 4, 0, 3, 3, 0, 2] := hm1
  exact frob_step_done 7 3 4 rfl hbase hpow
private theorem bez_10_4 :
    IsCoprime (toPoly 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1]) (X ^ (7 ^ 4) - X) :=
  isCoprime_of_bezout (by norm_num) frob_10_4 (by decide : checkBezout 7 [4, 6, 4, 6, 2, 4, 2, 2, 1, 1] [0, 0, 4, 0, 3, 3, 0, 2] [2, 5, 3, 4, 1, 3] [4, 3, 1, 6, 3, 2, 5, 2] = true)

private theorem case_n6 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 6 ^ 2 - 2 * 6 + 4 ∧ Irreducible (totientPoly 6 p) := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := 6) (p := 7) (by norm_num) (by norm_num)
  refine irreducible_of_coprime_frob (by norm_num) hmon (by omega) ?_
  intro k hk1 hk2
  rw [hdeg] at hk2
  rw [totientPoly_eq_toPoly_6]
  interval_cases k
  · exact bez_6_1
  · exact bez_6_2

private theorem case_n7 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 7 ^ 2 - 2 * 7 + 4 ∧ Irreducible (totientPoly 7 p) := by
  refine ⟨31, by norm_num, by norm_num, ?_⟩
  obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := 7) (p := 31) (by norm_num) (by norm_num)
  refine irreducible_of_coprime_frob (by norm_num) hmon (by omega) ?_
  intro k hk1 hk2
  rw [hdeg] at hk2
  rw [totientPoly_eq_toPoly_7]
  interval_cases k
  · exact bez_7_1
  · exact bez_7_2
  · exact bez_7_3

private theorem case_n8 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 8 ^ 2 - 2 * 8 + 4 ∧ Irreducible (totientPoly 8 p) := by
  refine ⟨13, by norm_num, by norm_num, ?_⟩
  obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := 8) (p := 13) (by norm_num) (by norm_num)
  refine irreducible_of_coprime_frob (by norm_num) hmon (by omega) ?_
  intro k hk1 hk2
  rw [hdeg] at hk2
  rw [totientPoly_eq_toPoly_8]
  interval_cases k
  · exact bez_8_1
  · exact bez_8_2
  · exact bez_8_3

private theorem case_n9 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 9 ^ 2 - 2 * 9 + 4 ∧ Irreducible (totientPoly 9 p) := by
  refine ⟨67, by norm_num, by norm_num, ?_⟩
  obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := 9) (p := 67) (by norm_num) (by norm_num)
  refine irreducible_of_coprime_frob (by norm_num) hmon (by omega) ?_
  intro k hk1 hk2
  rw [hdeg] at hk2
  rw [totientPoly_eq_toPoly_9]
  interval_cases k
  · exact bez_9_1
  · exact bez_9_2
  · exact bez_9_3
  · exact bez_9_4

private theorem case_n10 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 10 ^ 2 - 2 * 10 + 4 ∧ Irreducible (totientPoly 10 p) := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := 10) (p := 7) (by norm_num) (by norm_num)
  refine irreducible_of_coprime_frob (by norm_num) hmon (by omega) ?_
  intro k hk1 hk2
  rw [hdeg] at hk2
  rw [totientPoly_eq_toPoly_10]
  interval_cases k
  · exact bez_10_1
  · exact bez_10_2
  · exact bez_10_3
  · exact bez_10_4

private theorem small_cases (n : ℕ) (h6 : 5 < n) (h10 : n ≤ 10) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧ Irreducible (totientPoly n p) := by
  interval_cases n
  · exact case_n6
  · exact case_n7
  · exact case_n8
  · exact case_n9
  · exact case_n10

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385678.main := by
  intro h1 h2 n hn
  by_cases h10 : n ≤ 10
  · exact small_cases n hn h10
  by_cases h100 : n ≤ 100
  · obtain ⟨p, hp, hle, hcop⟩ := h1 n (by omega) h100
    obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := n) (p := p) hp (by omega)
    exact ⟨p, hp, hle, irreducible_of_coprime_frob hp hmon (by omega) (by rw [hdeg]; exact hcop)⟩
  · obtain ⟨p, hp, hle, hcop⟩ := h2 n (by omega)
    obtain ⟨hmon, hdeg⟩ := totientPoly_monic_and_deg (n := n) (p := p) hp (by omega)
    exact ⟨p, hp, hle, irreducible_of_coprime_frob hp hmon (by omega) (by rw [hdeg]; exact hcop)⟩

end OMA.R_oeis_a385678_R1
