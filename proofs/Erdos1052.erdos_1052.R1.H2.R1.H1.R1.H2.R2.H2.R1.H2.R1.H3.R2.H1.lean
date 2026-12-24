import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H3.R2
-- Credit: @NathanNT
namespace Reachable41

private def Reach (d p : ℕ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 41 ∧ r ∣ 5 * (1 + 41 ^ d) ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 41 ∧ y ∣ x + 1) r p

private def Clash (d : ℕ) : Prop := ∃ p, Reach d p ∧ ((p ≠ 5 ∧ 3 ∣ p + 1) ∨ 5 ∣ p + 1)

private lemma root {d r : ℕ} (hr : r.Prime) (r2 : r ≠ 2) (r41 : r ≠ 41)
    (hd : r ∣ 1 + 41 ^ d) : Reach d r :=
  ⟨r, hr, r2, r41, dvd_mul_of_dvd_right hd _, .refl⟩

private lemma step {d x y : ℕ} (hx : Reach d x) (hy : y.Prime) (y2 : y ≠ 2)
    (y41 : y ≠ 41) (hd : y ∣ x + 1) : Reach d y := by
  obtain ⟨r, hr, r2, r41, hrd, h⟩ := hx
  exact ⟨r, hr, r2, r41, hrd, h.tail ⟨hy, y2, y41, hd⟩⟩

-- A composite divisor with residue two is sufficient.
private lemma direct {d t : ℕ} (h : t ∣ 1 + 41 ^ d) (ht : t % 3 = 2)
    (h2 : ¬2 ∣ t) (h5 : ¬5 ∣ t) (h41 : ¬41 ∣ t) : Clash d := by
  obtain ⟨p,hp,hpt,hmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 t ht
  exact ⟨p, root hp (by rintro rfl; exact h2 hpt) (by rintro rfl; exact h41 hpt) (hpt.trans h),
    Or.inl ⟨by rintro rfl; exact h5 hpt, by omega⟩⟩

private def Clean (a e : ℕ) : Prop :=
  ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 41 ∧ r ∣ (b * (1 + 41 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 41 ∧ y ∣ x + 1) r p) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 →
      ¬ q * q ∣ b * (1 + 41 ^ d) * ∏ p ∈ F, (p + 1)

-- A collision at 3 uses two successors. A collision at 5 uses just
-- one successor, since the divisor b = 5 supplies a second copy.
private lemma liftDvd {a e d : ℕ} (ha : a % 4 = 2) (clean : Clean a e)
    (hd : 0 < d) (he : d ∣ e) (clash : Clash d) : 2*d ∣ e := by
  obtain ⟨w, hw⟩ := he
  rcases Nat.even_or_odd w with ⟨k, hk⟩ | odd
  · exact ⟨k, by rw [hw, hk]; ring⟩
  obtain ⟨p,hp,hp'⟩ := clash
  have hb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  rcases hp' with ⟨ne,h3⟩ | h5
  case inr =>
    exfalso
    apply clean d w hd odd hw 5 hb {p} (by simpa only [Finset.mem_singleton,
      forall_eq, Reach] using hp) 5 (by norm_num) (by decide) (by decide)
    rw [Finset.prod_singleton]
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) h5
  have h5 : Reach d 5 :=
    ⟨5, by norm_num, by decide, by decide, dvd_mul_right _ _, .refl⟩
  have good : ∀ q ∈ ({p,5} : Finset ℕ), Reach d q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hp
    · exact h5
  exfalso
  apply clean d w hd odd hw 5 hb
    {p,5} good 3 (by norm_num) (by decide) (by decide)
  apply dvd_mul_of_dvd_right
  rw [Finset.prod_pair ne]
  exact Nat.mul_dvd_mul h3 (by decide)


-- Adapted from my abstract base 53 argument, PR #274749. For 41,
-- successors contributing a second factor of 5 must also be considered.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3c97ee7bfb197209eb7c188426abeac6c09c656/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.lean
-- Lucas checker and the certificates for the first two primes at d = 16
-- (including auxiliary prime certificates) by @radmickey.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 20000 in
private theorem prime10313 : Nat.Prime 10313 := by
  apply prime_of_cert 10313 3 [2, 2, 2, 1289] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem prime30707471 : Nat.Prime 30707471 := by
  apply prime_of_cert 30707471 7 [2, 5, 353, 8699] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem prime61414943 : Nat.Prime 61414943 := by
  apply prime_of_cert 61414943 5 [2, 30707471] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl <;> first
    | exact prime30707471
    | norm_num

set_option maxRecDepth 20000 in
private theorem prime234850742033 : Nat.Prime 234850742033 := by
  apply prime_of_cert 234850742033 3 [2, 2, 2, 2, 239, 61414943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime61414943
    | norm_num

set_option maxRecDepth 20000 in
private theorem prime31879515457326527173216321 : Nat.Prime 31879515457326527173216321 := by
  apply prime_of_cert 31879515457326527173216321 26 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 29, 29, 137, 10313, 234850742033] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime10313
    | exact prime234850742033
    | norm_num

set_option maxRecDepth 20000 in
private theorem prime15939757728663263586608161 : Nat.Prime 15939757728663263586608161 := by
  apply prime_of_cert 15939757728663263586608161 26 [2, 2, 2, 2, 2, 3, 5, 7, 17, 29, 29, 137, 10313, 234850742033] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime10313
    | exact prime234850742033
    | norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3c97ee7bfb197209eb7c188426abeac6c09c656/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.lean
-- Certificate for 1085276161 and several seed choices by @7fff-zip.
set_option maxRecDepth 25000 in
private theorem prime_1085276161 : Nat.Prime 1085276161 := by
  apply prime_of_cert 1085276161 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3c97ee7bfb197209eb7c188426abeac6c09c656/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.lean
-- Seed divisors for the intermediate exponents also follow @stubbi.
-- The d = 65536 divisor was found via FactorDB.
-- https://factordb.com/index.php?query=41%5E65536%2B1
-- Only the divisibility and residue of that odd divisor are needed.
set_option maxHeartbeats 1300000 in
private theorem clash8 : Clash 8 := by
  have h : 17 ∣ 1 + 41^8 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash16 : Clash 16 := by
  have h : 31879515457326527173216321 ∣ 1 + 41^16 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

  have p := root prime31879515457326527173216321 (by decide) (by decide) h
  have p' := step p prime15939757728663263586608161 (by decide) (by decide) (by decide)
  have p'' := step p' (by norm_num : Nat.Prime 67) (by decide) (by decide) (by decide)
  have p17 := step p'' (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide)
  exact ⟨17, p17, Or.inl ⟨by decide, by decide⟩⟩

set_option maxHeartbeats 1300000 in
private theorem clash32 : Clash 32 := by
  have h : 31468795771145892353 ∣ 1 + 41^32 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash64 : Clash 64 := by
  have h : 93040814849 ∣ 1 + 41^64 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash128 : Clash 128 := by
  have h : 257 ∣ 1 + 41^128 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash256 : Clash 256 := by
  have h : 59393 ∣ 1 + 41^256 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash512 : Clash 512 := by
  have h : 218416129 ∣ 1 + 41^512 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p := root (by norm_num : Nat.Prime 218416129) (by decide) (by decide) h
  exact ⟨218416129,p,Or.inr (by decide)⟩

set_option maxHeartbeats 1300000 in
private theorem clash1024 : Clash 1024 := by
  have h : 133121 ∣ 1 + 41^1024 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash2048 : Clash 2048 := by
  have h : 12289 ∣ 1 + 41^2048 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p := root (by norm_num : Nat.Prime 12289) (by decide) (by decide) h
  exact ⟨12289,p,Or.inr (by decide)⟩

set_option maxHeartbeats 1300000 in
private theorem clash4096 : Clash 4096 := by
  have h : 3391489 ∣ 1 + 41^4096 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p := root (by norm_num : Nat.Prime 3391489) (by decide) (by decide) h
  exact ⟨3391489,p,Or.inr (by decide)⟩

set_option maxHeartbeats 1300000 in
private theorem clash8192 : Clash 8192 := by
  have h : 30668259329 ∣ 1 + 41^8192 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash16384 : Clash 16384 := by
  have h : 110135738369 ∣ 1 + 41^16384 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash32768 : Clash 32768 := by
  have h : 65537 ∣ 1 + 41^32768 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash65536 : Clash 65536 := by
  have h : 132287621890049 ∣ 1 + 41^65536 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash131072 : Clash 131072 := by
  have h : 21342453761 ∣ 1 + 41^131072 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash262144 : Clash 262144 := by
  have h : 7340033 ∣ 1 + 41^262144 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash524288 : Clash 524288 := by
  have h : 1085276161 ∣ 1 + 41^524288 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

  have p := root prime_1085276161 (by decide) (by decide) h
  have p19 := step p (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)
  exact ⟨19, p19, Or.inr (by decide)⟩

end Reachable41

open Reachable41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H3_R2.H1 := by
  intro a e _ h8 ha clean
  have h16 : 16 ∣ e := liftDvd ha clean (by decide : 0 < 8) h8 clash8
  have h32 : 32 ∣ e := liftDvd ha clean (by decide : 0 < 16) h16 clash16
  have h64 : 64 ∣ e := liftDvd ha clean (by decide : 0 < 32) h32 clash32
  have h128 : 128 ∣ e := liftDvd ha clean (by decide : 0 < 64) h64 clash64
  have h256 : 256 ∣ e := liftDvd ha clean (by decide : 0 < 128) h128 clash128
  have h512 : 512 ∣ e := liftDvd ha clean (by decide : 0 < 256) h256 clash256
  have h1024 : 1024 ∣ e := liftDvd ha clean (by decide : 0 < 512) h512 clash512
  have h2048 : 2048 ∣ e := liftDvd ha clean (by decide : 0 < 1024) h1024 clash1024
  have h4096 : 4096 ∣ e := liftDvd ha clean (by decide : 0 < 2048) h2048 clash2048
  have h8192 : 8192 ∣ e := liftDvd ha clean (by decide : 0 < 4096) h4096 clash4096
  have h16384 : 16384 ∣ e := liftDvd ha clean (by decide : 0 < 8192) h8192 clash8192
  have h32768 : 32768 ∣ e := liftDvd ha clean (by decide : 0 < 16384) h16384 clash16384
  have h65536 : 65536 ∣ e := liftDvd ha clean (by decide : 0 < 32768) h32768 clash32768
  have h131072 : 131072 ∣ e := liftDvd ha clean (by decide : 0 < 65536) h65536 clash65536
  have h262144 : 262144 ∣ e := liftDvd ha clean (by decide : 0 < 131072) h131072 clash131072
  have h524288 : 524288 ∣ e := liftDvd ha clean (by decide : 0 < 262144) h262144 clash262144
  have h1048576 : 1048576 ∣ e := liftDvd ha clean (by decide : 0 < 524288) h524288 clash524288
  exact h1048576
