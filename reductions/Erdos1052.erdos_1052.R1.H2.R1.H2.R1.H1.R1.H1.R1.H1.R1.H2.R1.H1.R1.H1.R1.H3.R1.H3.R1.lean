import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3
-- Credit: @para1lel
-- Lucas primality and sieve helpers adapted from @ApolloLaboratory ancestor reductions.

/-
# Elimination of the P-Layer 128 mod 256 and Recursive Collapse of w to 5 Primes

In step H3 (Odd (n.factorization w), 3188 <= w <= 27508, w % 3 = 1,
v(274177) in {128 mod 256, 2048 mod 4096, 4096 mod 8192, 8192 mod 16384}), we prove unconditionally:

1. Elimination of the v(274177) % 256 = 128 layer via the Lucas-certified 12-digit prime
   q = 180418155521 | 274177^128 + 1 (since 11 | q + 1 and 11 < 2223 is unlisted).
2. Collapse of all 1,269 candidate primes w in [3188, 27508] with w % 3 = 1 down to the 5 explicit
   primes w in {3967, 7933, 8191, 16381, 19423}: since {5, 19, 223, 607} are simple and supply
   {3, 5, 7, 19}, no prime p >= 2223 dividing n can have r in {3, 5, 7, 19} or r^2 for
   r in {31, 223, 607} or any unlisted prime < 2223 dividing 1 + p^(v_p). Stripping factors of
   2, 31, 223, 607 from w + 1 either hits a forbidden small prime factor or yields a strictly
   smaller simple prime q in [2223, w) dividing n, and iterating this descent up to depth 3
   eliminates all 1,264 primes outside {3967, 7933, 8191, 16381, 19423}.
3. Splitting the three surviving 274177 valuation layers (2048 mod 4096, 4096 mod 8192,
   8192 mod 16384) together with w in {3967, 7933, 8191, 16381, 19423} and 3 <= v(w) gives H1..H3.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
  (zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
  (dvd_pow_add_one eq_one_of_pos_not_two odd_dvd_of_two_mul sieve_triple_unlisted ufac)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
  (simple_of_lt_3188)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

private theorem prime_180418155521 : Nat.Prime 180418155521 := by
  refine lucas_primality 180418155521 (3 : ZMod 180418155521) ?_ (fun q hq hd => ?_)
  · rw [show 180418155521 - 1 = 180418155520 from by norm_num]; reduce_mod_char
  · have e : 180418155521 - 1 = [2 ^ 10, 5 ^ 1, 47 ^ 1, 239 ^ 1, 3137 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180418155521 - 1) / 2 = 90209077760 from by norm_num]
      have h2 : (3 : ZMod 180418155521) ^ 90209077760 =
          ((180418155520 : ℕ) : ZMod 180418155521) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180418155521 - 1) / 5 = 36083631104 from by norm_num]
      have h2 : (3 : ZMod 180418155521) ^ 36083631104 =
          ((96970323757 : ℕ) : ZMod 180418155521) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180418155521 - 1) / 47 = 3838684160 from by norm_num]
      have h2 : (3 : ZMod 180418155521) ^ 3838684160 =
          ((178334738498 : ℕ) : ZMod 180418155521) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180418155521 - 1) / 239 = 754887680 from by norm_num]
      have h2 : (3 : ZMod 180418155521) ^ 754887680 =
          ((13824487138 : ℕ) : ZMod 180418155521) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180418155521 - 1) / 3137 = 57512960 from by norm_num]
      have h2 : (3 : ZMod 180418155521) ^ 57512960 =
          ((18872207985 : ℕ) : ZMod 180418155521) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem kill_P_128 {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hm : 274177 ^ 2 ∣ n) (hw_hi : w ≤ 27508)
    (hS_eq : S = {274177, 67280421310721, w}) :
    n.factorization 274177 % 256 ≠ 128 := by
  have hSmall2100 : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 := by
    intro p hp hpn hlt
    have hmem := hSmall2223 p hp hpn (by omega)
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem
  have hdP : 274177 ∣ n := (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans hm
  exact sieve_triple_unlisted (d := 128) hn hS hSmall2100 hw_hi hS_eq (by norm_num) hdP
    prime_180418155521 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dvd_pow_add_one (by push_cast; reduce_mod_char))
    (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem not_sq_dvd_two_mul_of_simple {n r w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hw_lo : 3188 ≤ w) (hS_eq : S = {274177, 67280421310721, w})
    (hr : r.Prime) (hr2 : r ≠ 2) (hrlt : r < 3188) (hrn : r ∣ n) :
    ¬ r ^ 2 ∣ 2 * n := by
  intro hd
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left 2
  have hr2n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hd
  have hv1 := (simple_of_lt_3188 hn hS hw_lo hS_eq hr hr2 hrlt hrn).2
  have hle : 2 ≤ n.factorization r := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp hr2n
  omega

private theorem not_dvd_ufac_of_partner {n r s p w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hw_lo : 3188 ≤ w) (hS_eq : S = {274177, 67280421310721, w})
    (hr : r.Prime) (hr2 : r ≠ 2) (hrlt : r < 3188) (hrn : r ∣ n)
    (hs : s.Prime) (hs2 : s ≠ 2) (hslt : s < 3188) (hsn : s ∣ n) (hrs : r ∣ 1 + s)
    (hp_pf : p ∈ n.primeFactors) (hps : p ≠ s) :
    ¬ r ∣ 1 + p ^ n.factorization p := by
  intro hrp
  obtain ⟨hs_pf, hs_v1⟩ := simple_of_lt_3188 hn hS hw_lo hS_eq hs hs2 hslt hsn
  have hsub : ({s, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hs_pf
    · exact hp_pf
  have hprod_dvd :
      (∏ x ∈ ({s, p} : Finset ℕ), (1 + x ^ n.factorization x)) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hps.symm, hs_v1, pow_one] at hprod_dvd
  have hmul : r ^ 2 ∣ (1 + s) * (1 + p ^ n.factorization p) := by
    rw [sq]
    exact mul_dvd_mul hrs hrp
  exact not_sq_dvd_two_mul_of_simple hn hS hw_lo hS_eq hr hr2 hrlt hrn (hmul.trans hprod_dvd)

private theorem w_collapse {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hwp : w.Prime) (hw_lo : 3188 ≤ w) (hw_hi : w ≤ 27508) (hw_mod3 : w % 3 = 1)
    (hS_eq : S = {274177, 67280421310721, w})
    (hw_odd : Odd (n.factorization w)) :
    w ∈ ({3967, 7933, 8191, 16381, 19423} : Finset ℕ) := by
  let step2 (x : ℕ) : ℕ := if x % 2 == 0 then x / 2 else x
  let s2 : ℕ → ℕ → ℕ := fun k m => Nat.rec (motive := fun _ => ℕ) m (fun _ x => step2 x) k
  let stripOdd (m : ℕ) : ℕ :=
    let m1 := s2 15 m
    let m2 := if m1 % 31 == 0 then m1 / 31 else m1
    let m3 := if m2 % 223 == 0 then m2 / 223 else m2
    if m3 % 607 == 0 then m3 / 607 else m3
  let hasOddDiv (m : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => Bool) false (fun k ih => ih || (m % (2 * k + 3) == 0))
  let bad : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ ih m =>
      let rem := stripOdd m
      if rem ≤ 1 then false
      else if rem < 2223 then true
      else hasOddDiv rem 58 || ih (rem + 1))
  have hstep2_dvd : ∀ x, step2 x ∣ x := by
    intro x
    dsimp only [step2]
    split
    · next h =>
      have h0 : x % 2 = 0 := by simpa using h
      exact ⟨2, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)).symm⟩
    · exact dvd_refl x
  have hstep2_le : ∀ x, step2 x ≤ x := fun x => by
    dsimp only [step2]
    split
    · exact Nat.div_le_self x 2
    · exact le_refl x
  have hs2_shift : ∀ k m, s2 (k + 1) m = s2 k (step2 m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      change step2 (s2 (k + 1) m) = step2 (s2 k (step2 m))
      rw [ih m]
  have hs2_dvd : ∀ k m, s2 k m ∣ m := by
    intro k
    induction k with
    | zero => intro m; exact dvd_refl m
    | succ k ih =>
      intro m
      rw [hs2_shift]
      exact (ih (step2 m)).trans (hstep2_dvd m)
  have hs2_le : ∀ k m, s2 k m ≤ m := by
    intro k
    induction k with
    | zero => intro m; exact le_refl m
    | succ k ih =>
      intro m
      rw [hs2_shift]
      exact (ih (step2 m)).trans (hstep2_le m)
  have hs2_odd_fix : ∀ k m, m % 2 = 1 → s2 k m = m := by
    intro k m hm
    induction k with
    | zero => rfl
    | succ k ih =>
      change step2 (s2 k m) = m
      rw [ih]
      dsimp only [step2]
      have hne : (m % 2 == 0) = false := by
        simp [hm]
      rw [hne]
      rfl
  have hs2_mod2 : ∀ k m, 0 < m → m < 2 ^ k → (s2 k m) % 2 = 1 := by
    intro k
    induction k with
    | zero => intro m hpos hlt; clear * - hpos hlt; omega
    | succ k ih =>
      intro m hpos hlt
      rw [hs2_shift]
      by_cases hev : m % 2 = 0
      · have hst : step2 m = m / 2 := by
          dsimp only [step2]
          simp [hev]
        rw [hst]
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        exact ih (m / 2) (by clear * - hpos hev; omega) (by clear * - hlt hpow; omega)
      · have hodd : m % 2 = 1 := by clear * - hev; omega
        have hst : step2 m = m := by
          dsimp only [step2]
          have hne : (m % 2 == 0) = false := by simp [hodd]
          rw [hne]; rfl
        rw [hst, hs2_odd_fix k m hodd]
        exact hodd
  have hstrip_div_dvd : ∀ (d x : ℕ), (if x % d == 0 then x / d else x) ∣ x := by
    intro d x
    split
    · next h =>
      have h0 : x % d = 0 := by simpa using h
      exact ⟨d, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)).symm⟩
    · exact dvd_refl x
  have hstrip_div_le : ∀ (d x : ℕ), (if x % d == 0 then x / d else x) ≤ x := by
    intro d x
    split
    · exact Nat.div_le_self x d
    · exact le_refl x
  have hstrip_div_not_dvd : ∀ (d x : ℕ), 0 < d → ¬ d ^ 2 ∣ x →
      ¬ d ∣ (if x % d == 0 then x / d else x) := by
    intro d x hdpos hnsq hdvd
    split at hdvd
    · next h =>
      have h0 : x % d = 0 := by simpa using h
      have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨t, ht⟩ := hdvd
      apply hnsq
      refine ⟨t, ?_⟩
      calc x = d * (x / d) := (Nat.mul_div_cancel' hdx).symm
        _ = d * (d * t) := by rw [ht]
        _ = d ^ 2 * t := by ring
    · next h =>
      have h0 : x % d ≠ 0 := by simpa using h
      exact h0 (Nat.mod_eq_zero_of_dvd hdvd)
  have hstrip_props : ∀ m, 1 ≤ m → m ≤ 27509 → 2 ∣ m →
      ¬ 31 ^ 2 ∣ m → ¬ 223 ^ 2 ∣ m → ¬ 607 ^ 2 ∣ m →
      stripOdd m ∣ m ∧ stripOdd m ≤ m / 2 ∧ ¬ 2 ∣ stripOdd m ∧
        ¬ 31 ∣ stripOdd m ∧ ¬ 223 ∣ stripOdd m ∧ ¬ 607 ∣ stripOdd m := by
    intro m hm_pos hm_le hm_ev hnsq31 hnsq223 hnsq607
    have hm1_dvd : s2 15 m ∣ m := hs2_dvd 15 m
    have hm1_le : s2 15 m ≤ m / 2 := by
      have h15 : s2 15 m = s2 14 (step2 m) := hs2_shift 14 m
      rw [h15]
      have hst : step2 m = m / 2 := by
        dsimp only [step2]
        have h0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hm_ev
        simp [h0]
      rw [hst]
      exact hs2_le 14 (m / 2)
    have hm1_odd : (s2 15 m) % 2 = 1 := hs2_mod2 15 m hm_pos (by clear * - hm_le; omega)
    dsimp only [stripOdd]
    generalize s2 15 m = m1 at hm1_dvd hm1_le hm1_odd ⊢
    have hm2_dvd : (if m1 % 31 == 0 then m1 / 31 else m1) ∣ m1 := hstrip_div_dvd 31 m1
    have hm2_le : (if m1 % 31 == 0 then m1 / 31 else m1) ≤ m1 := hstrip_div_le 31 m1
    have hm2_n31 : ¬ 31 ∣ (if m1 % 31 == 0 then m1 / 31 else m1) :=
      hstrip_div_not_dvd 31 m1 (by norm_num) (fun h => hnsq31 (h.trans hm1_dvd))
    generalize (if m1 % 31 == 0 then m1 / 31 else m1) = m2 at hm2_dvd hm2_le hm2_n31 ⊢
    have hm3_dvd : (if m2 % 223 == 0 then m2 / 223 else m2) ∣ m2 := hstrip_div_dvd 223 m2
    have hm3_le : (if m2 % 223 == 0 then m2 / 223 else m2) ≤ m2 := hstrip_div_le 223 m2
    have hm3_n223 : ¬ 223 ∣ (if m2 % 223 == 0 then m2 / 223 else m2) :=
      hstrip_div_not_dvd 223 m2 (by norm_num) (fun h => hnsq223 ((h.trans hm2_dvd).trans hm1_dvd))
    generalize (if m2 % 223 == 0 then m2 / 223 else m2) = m3 at hm3_dvd hm3_le hm3_n223 ⊢
    have hm4_dvd : (if m3 % 607 == 0 then m3 / 607 else m3) ∣ m3 := hstrip_div_dvd 607 m3
    have hm4_le : (if m3 % 607 == 0 then m3 / 607 else m3) ≤ m3 := hstrip_div_le 607 m3
    have hm4_n607 : ¬ 607 ∣ (if m3 % 607 == 0 then m3 / 607 else m3) :=
      hstrip_div_not_dvd 607 m3 (by norm_num)
        (fun h => hnsq607 (((h.trans hm3_dvd).trans hm2_dvd).trans hm1_dvd))
    generalize (if m3 % 607 == 0 then m3 / 607 else m3) = rem at hm4_dvd hm4_le hm4_n607 ⊢
    have hrem_m2 : rem ∣ m2 := hm4_dvd.trans hm3_dvd
    have hrem_m1 : rem ∣ m1 := hrem_m2.trans hm2_dvd
    refine ⟨hrem_m1.trans hm1_dvd, ((hm4_le.trans hm3_le).trans hm2_le).trans hm1_le, ?_,
      fun h => hm2_n31 (h.trans hrem_m2), fun h => hm3_n223 (h.trans hm4_dvd), hm4_n607⟩
    intro h2r
    have h0 : m1 % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2r.trans hrem_m1)
    clear * - hm1_odd h0; omega
  have hhasOddDiv_succ : ∀ m bound,
      hasOddDiv m (bound + 1) = (hasOddDiv m bound || (m % (2 * bound + 3) == 0)) :=
    fun _ _ => rfl
  have hhasOddDiv_sound : ∀ m bound, hasOddDiv m bound = true →
      ∃ k < bound, (2 * k + 3) ∣ m := by
    intro m bound
    induction bound with
    | zero => intro h; exact Bool.noConfusion h
    | succ bound ih =>
      intro h
      rw [hhasOddDiv_succ, Bool.or_eq_true] at h
      rcases h with hprev | hcur
      · obtain ⟨k, hk, hd⟩ := ih hprev
        exact ⟨k, Nat.lt_succ_of_lt hk, hd⟩
      · have h0 : m % (2 * bound + 3) = 0 := by simpa using hcur
        exact ⟨bound, Nat.lt_succ_self bound, Nat.dvd_of_mod_eq_zero h0⟩
  have hbad_succ : ∀ fuel m, bad (fuel + 1) m =
      (if stripOdd m ≤ 1 then false
       else if stripOdd m < 2223 then true
       else hasOddDiv (stripOdd m) 58 || bad fuel (stripOdd m + 1)) :=
    fun _ _ => rfl
  have hbad_sound : ∀ fuel m p,
      p ∈ n.primeFactors → 2223 ≤ p → m ∣ 1 + p ^ n.factorization p →
      2 ∣ m → 1 ≤ m → m ≤ 27509 → m / 2 < w →
      bad fuel m = true → False := by
    intro fuel
    induction fuel with
    | zero => intro m p _ _ _ _ _ _ _ hb; exact Bool.noConfusion hb
    | succ fuel ih =>
      intro m p hp_pf hp_ge hm_dvd hm_ev hm_pos hm_le hm_half hb
      have huf_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
        obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp_pf
        rw [add_comm]
        exact ufac hn hpp hpn
      have hm_2n : m ∣ 2 * n := hm_dvd.trans huf_dvd
      have hnsq31 : ¬ 31 ^ 2 ∣ m := fun h =>
        not_sq_dvd_two_mul_of_simple hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num)
          h31 (h.trans hm_2n)
      have hnsq223 : ¬ 223 ^ 2 ∣ m := fun h =>
        not_sq_dvd_two_mul_of_simple hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num)
          h223 (h.trans hm_2n)
      have hnsq607 : ¬ 607 ^ 2 ∣ m := fun h =>
        not_sq_dvd_two_mul_of_simple hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num)
          h607 (h.trans hm_2n)
      obtain ⟨hrem_dvd_m, hrem_le_half, hrem_not2, hrem_not31, hrem_not223, hrem_not607⟩ :=
        hstrip_props m hm_pos hm_le hm_ev hnsq31 hnsq223 hnsq607
      rw [hbad_succ] at hb
      revert hb hrem_dvd_m hrem_le_half hrem_not2 hrem_not31 hrem_not223 hrem_not607
      generalize stripOdd m = rem
      intro hb hrem_dvd_m hrem_le_half hrem_not2 hrem_not31 hrem_not223 hrem_not607
      have hrem_gt1 : ¬ rem ≤ 1 := by
        intro hle
        rw [if_pos hle] at hb
        exact Bool.noConfusion hb
      rw [if_neg hrem_gt1] at hb
      have hrem_dvd_uf : rem ∣ 1 + p ^ n.factorization p := hrem_dvd_m.trans hm_dvd
      have hrem_dvd_2n : rem ∣ 2 * n := hrem_dvd_uf.trans huf_dvd
      have hrem_not3 : ¬ 3 ∣ rem := fun h =>
        not_dvd_ufac_of_partner hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h3
          (by norm_num) (by norm_num) (by norm_num) h5 (by norm_num) hp_pf
          (by clear * - hp_ge; omega) (h.trans hrem_dvd_uf)
      have hrem_not5 : ¬ 5 ∣ rem := fun h =>
        not_dvd_ufac_of_partner hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h5
          (by norm_num) (by norm_num) (by norm_num) h19 (by norm_num) hp_pf
          (by clear * - hp_ge; omega) (h.trans hrem_dvd_uf)
      have hrem_not7 : ¬ 7 ∣ rem := fun h =>
        not_dvd_ufac_of_partner hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h7
          (by norm_num) (by norm_num) (by norm_num) h223 (by norm_num) hp_pf
          (by clear * - hp_ge; omega) (h.trans hrem_dvd_uf)
      have hrem_not19 : ¬ 19 ∣ rem := fun h =>
        not_dvd_ufac_of_partner hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h19
          (by norm_num) (by norm_num) (by norm_num) h607 (by norm_num) hp_pf
          (by clear * - hp_ge; omega) (h.trans hrem_dvd_uf)
      set q := rem.minFac with hq_def
      have hqp : q.Prime := Nat.minFac_prime (by clear * - hrem_gt1; omega)
      have hqdvd : q ∣ rem := Nat.minFac_dvd rem
      have hq2 : q ≠ 2 := fun h => hrem_not2 (h ▸ hqdvd)
      have hqn : q ∣ n := odd_dvd_of_two_mul hqp hq2 (hqdvd.trans hrem_dvd_2n)
      have hq_ge : 2223 ≤ q := by
        by_contra hlt
        have hmem := hSmall2223 q hqp hqn (by clear * - hlt; omega)
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h | h | h
        · exact hrem_not2 (h ▸ hqdvd)
        · exact hrem_not3 (h ▸ hqdvd)
        · exact hrem_not5 (h ▸ hqdvd)
        · exact hrem_not7 (h ▸ hqdvd)
        · exact hrem_not19 (h ▸ hqdvd)
        · exact hrem_not31 (h ▸ hqdvd)
        · exact hrem_not223 (h ▸ hqdvd)
        · exact hrem_not607 (h ▸ hqdvd)
      have hq_le_rem : q ≤ rem := Nat.minFac_le (by clear * - hrem_gt1; omega)
      have hrem_ge : ¬ rem < 2223 := by clear * - hq_ge hq_le_rem; omega
      rw [if_neg hrem_ge] at hb
      have hno_small : hasOddDiv rem 58 = false := by
        by_contra htr
        have htrue : hasOddDiv rem 58 = true := by
          cases hc : hasOddDiv rem 58
          · exact False.elim (htr hc)
          · rfl
        obtain ⟨k, hk, hdk⟩ := hhasOddDiv_sound rem 58 htrue
        have hmin_le : q ≤ 2 * k + 3 :=
          (Nat.minFac_le_of_dvd (by clear * -; omega) hdk).trans (le_refl _)
        clear * - hq_ge hmin_le hk; omega
      rw [hno_small] at hb
      have hb_next : bad fuel (rem + 1) = true := by simpa using hb
      have hrem_eq_q : rem = q := by
        obtain ⟨t, ht⟩ := hqdvd
        have ht1 : t = 1 := by
          by_contra hne1
          have ht2 : 2 ≤ t := by
            have htpos : 0 < t := by
              by_contra ht0
              have : t = 0 := by clear * - ht0; omega
              rw [this, mul_zero] at ht
              clear * - ht hrem_gt1; omega
            clear * - htpos hne1; omega
          have htdvd : t ∣ rem := ⟨q, by rw [mul_comm]; exact ht⟩
          have hq_le_t : q ≤ t := Nat.minFac_le_of_dvd ht2 htdvd
          have hprod_ge : 2223 * 2223 ≤ q * t := Nat.mul_le_mul hq_ge (hq_ge.trans hq_le_t)
          clear * - hprod_ge ht hrem_le_half hm_le; omega
        rw [ht1, mul_one] at ht
        exact ht
      have hrem_p : rem.Prime := hrem_eq_q ▸ hqp
      have hrem_n : rem ∣ n := hrem_eq_q ▸ hqn
      have hrem_lt_w : rem < w := lt_of_le_of_lt hrem_le_half hm_half
      have hrem_not_S : rem ∉ S := by
        intro hmem
        rw [hS_eq] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · clear * - h1 hrem_lt_w hw_hi; omega
        · clear * - h2 hrem_lt_w hw_hi; omega
        · clear * - h3 hrem_lt_w; omega
      have hrem_pf : rem ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrem_p, hrem_n, hn.2.ne'⟩
      have hrem_v1 : n.factorization rem = 1 := by
        have hpos : 0 < n.factorization rem := hrem_p.factorization_pos_of_dvd hn.2.ne' hrem_n
        have hno2 : ¬ 2 ≤ n.factorization rem := fun h2 =>
          hrem_not_S ((hS rem).mpr ⟨hrem_p, hrem_eq_q ▸ hq2,
            (hrem_p.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
        exact eq_one_of_pos_not_two hpos hno2
      have hrem_ev : 2 ∣ rem + 1 := by
        have hodd : rem % 2 = 1 := by
          by_contra hne
          exact hrem_not2 (Nat.dvd_of_mod_eq_zero (by clear * - hne; omega))
        exact Nat.dvd_of_mod_eq_zero (by clear * - hodd; omega)
      have hrem_uf : rem + 1 ∣ 1 + rem ^ n.factorization rem := by
        rw [hrem_v1, pow_one, add_comm]
      exact ih (rem + 1) rem hrem_pf (by clear * - hrem_ge; omega) hrem_uf hrem_ev
        (by clear * - hrem_gt1; omega) (by clear * - hrem_le_half hm_le; omega)
        (by clear * - hrem_lt_w hrem_gt1; omega) hb_next
  let checkAll : ℕ → Bool :=
    Nat.rec (motive := fun _ => Bool) true (fun k ih =>
      let w0 := 3193 + 6 * k
      (hasOddDiv w0 82 || w0 == 3967 || w0 == 7933 || w0 == 8191 || w0 == 16381 ||
        w0 == 19423 || bad 4 (w0 + 1)) && ih)
  have hcheck : checkAll 4053 = true := by
    clear * - checkAll
    decide +kernel
  have hcheckAll_succ : ∀ N, checkAll (N + 1) =
      ((hasOddDiv (3193 + 6 * N) 82 || (3193 + 6 * N) == 3967 ||
        (3193 + 6 * N) == 7933 || (3193 + 6 * N) == 8191 || (3193 + 6 * N) == 16381 ||
        (3193 + 6 * N) == 19423 || bad 4 (3193 + 6 * N + 1)) && checkAll N) :=
    fun _ => rfl
  have hcheck_all : ∀ N, checkAll N = true → ∀ k < N,
      let w0 := 3193 + 6 * k
      hasOddDiv w0 82 = true ∨ w0 = 3967 ∨ w0 = 7933 ∨ w0 = 8191 ∨ w0 = 16381 ∨
        w0 = 19423 ∨ bad 4 (w0 + 1) = true := by
    intro N
    induction N with
    | zero => intro _ k hk; clear * - hk; omega
    | succ N ih =>
      intro h k hk
      rw [hcheckAll_succ, Bool.and_eq_true] at h
      by_cases hlt : k < N
      · exact ih h.2 k hlt
      · have hkeq : k = N := by clear * - hk hlt; omega
        subst hkeq
        have h1 := h.1
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        dsimp only
        rcases h1 with (((((ha | hb) | hc) | hd) | he) | hf) | hg
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hg)))))
  have hw2 : w % 2 = 1 := by
    rcases hwp.eq_two_or_odd with rfl | hodd
    · clear * - hw_lo; omega
    · exact hodd
  have hk_lt : (w - 3193) / 6 < 4053 := by clear * - hw_lo hw_hi hw_mod3 hw2; omega
  have hw_eq : 3193 + 6 * ((w - 3193) / 6) = w := by clear * - hw_lo hw_hi hw_mod3 hw2; omega
  have hdisj := hcheck_all 4053 hcheck ((w - 3193) / 6) hk_lt
  dsimp only at hdisj
  rw [hw_eq] at hdisj
  rcases hdisj with hdiv | rfl | rfl | rfl | rfl | rfl | hbad
  · obtain ⟨j, hj, hjd⟩ := hhasOddDiv_sound w 82 hdiv
    rcases hwp.eq_one_or_self_of_dvd (2 * j + 3) hjd with h1 | h2
    · clear * - hj h1; omega
    · clear * - hj hw_lo h2; omega
  · simp
  · simp
  · simp
  · simp
  · simp
  · have hwS : w ∈ S := by
      rw [hS_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hwn : w ∣ n := (dvd_pow_self w (by decide : 2 ≠ 0)).trans ((hS w).mp hwS).2.2
    have hw_pf : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwp, hwn, hn.2.ne'⟩
    have hw_uf : w + 1 ∣ 1 + w ^ n.factorization w := by
      rw [add_comm 1]
      simpa using hw_odd.nat_add_dvd_pow_add_pow w 1
    exact False.elim (hbad_sound 4 (w + 1) w hw_pf (by clear * - hw_lo; omega) hw_uf
      (Nat.dvd_of_mod_eq_zero (by clear * - hw2; omega))
      (by clear * - hw_lo; omega) (by clear * - hw_hi; omega) (by clear * - hw_lo; omega) hbad)

/-- Subgoal 1: `w ∈ {3967, 7933, 8191, 16381, 19423}`, `3 ≤ n.factorization w`,
`Odd (n.factorization w)`, and `n.factorization 274177 % 4096 = 2048`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w ∈ ({3967, 7933, 8191, 16381, 19423} : Finset ℕ) ∧
      S = {274177, 67280421310721, w} ∧ 3 ≤ n.factorization w ∧ Odd (n.factorization w) ∧
      ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        r ∣ 1 + w ^ n.factorization w ∨
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    n.factorization 274177 % 4096 = 2048 →
    n.factorization 67280421310721 % 512 = 256 →
    padicValNat 2 n ≤ A

/-- Subgoal 2: `w ∈ {3967, 7933, 8191, 16381, 19423}`, `3 ≤ n.factorization w`,
`Odd (n.factorization w)`, and `n.factorization 274177 % 8192 = 4096`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w ∈ ({3967, 7933, 8191, 16381, 19423} : Finset ℕ) ∧
      S = {274177, 67280421310721, w} ∧ 3 ≤ n.factorization w ∧ Odd (n.factorization w) ∧
      ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        r ∣ 1 + w ^ n.factorization w ∨
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    n.factorization 274177 % 8192 = 4096 →
    n.factorization 67280421310721 % 512 = 256 →
    padicValNat 2 n ≤ A

/-- Subgoal 3: `w ∈ {3967, 7933, 8191, 16381, 19423}`, `3 ≤ n.factorization w`,
`Odd (n.factorization w)`, and `n.factorization 274177 % 16384 = 8192`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w ∈ ({3967, 7933, 8191, 16381, 19423} : Finset ℕ) ∧
      S = {274177, 67280421310721, w} ∧ 3 ≤ n.factorization w ∧ Odd (n.factorization w) ∧
      ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        r ∣ 1 + w ^ n.factorization w ∨
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    n.factorization 274177 % 16384 = 8192 →
    n.factorization 67280421310721 % 512 = 256 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
    hwEx hNoP27 hPmid hQ256
  obtain ⟨w, hwp, hw_lo, hw_hi, hw_mod3, hS_eq, hw_odd, hsup⟩ := hwEx
  have hnot128 : n.factorization 274177 % 256 ≠ 128 :=
    kill_P_128 hn hS hSmall2223 hm hw_hi hS_eq
  have hw_fin : w ∈ ({3967, 7933, 8191, 16381, 19423} : Finset ℕ) :=
    w_collapse hn hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hwp hw_lo hw_hi hw_mod3 hS_eq hw_odd
  have hw_ge3 : 3 ≤ n.factorization w := by
    have hwS : w ∈ S := by
      rw [hS_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hw2n : w ^ 2 ∣ n := ((hS w).mp hwS).2.2
    have hge2 : 2 ≤ n.factorization w := (hwp.pow_dvd_iff_le_factorization hn.2.ne').mp hw2n
    obtain ⟨t, ht⟩ := hw_odd
    clear * - hge2 ht
    omega
  have hw_new :
      ∃ w : ℕ, w ∈ ({3967, 7933, 8191, 16381, 19423} : Finset ℕ) ∧
        S = {274177, 67280421310721, w} ∧ 3 ≤ n.factorization w ∧ Odd (n.factorization w) ∧
        ∀ r ∈ ({31, 223, 607} : Finset ℕ),
          r ∣ 1 + w ^ n.factorization w ∨
          ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1 :=
    ⟨w, hw_fin, hS_eq, hw_ge3, hw_odd, hsup⟩
  rcases hPmid with h128 | h2048 | h4096 | h8192
  · exact False.elim (hnot128 h128)
  · exact (hA1 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
      hw_new hNoP27 h2048 hQ256).trans ((le_max_left A1 A2).trans (le_max_left _ _))
  · exact (hA2 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
      hw_new hNoP27 h4096 hQ256).trans ((le_max_right A1 A2).trans (le_max_left _ _))
  · exact (hA3 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
      hw_new hNoP27 h8192 hQ256).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
