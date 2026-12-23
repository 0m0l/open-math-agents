import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1 (3 the only repeated odd prime, exponent of 3
-- equal to 499).
--
-- Proof: the case is impossible, so H2 holds with any bound.  Every odd prime of 3^499 + 1 is a
-- simple prime of n with source 3^499 + 1, and the odd primes of p + 1 for a simple prime p are again
-- simple primes.  Starting from the 113-digit prime factor of 3^499 + 1, the chain recorded in
-- kill3_e499 ends in the square of a prime dividing some p + 1, which the balance equation
-- (2^a + 1)(3^e + 1) prod (p + 1) = 2^(a+1) 3^e prod p forbids.  Witness primes above 4.3 * 10^7 are
-- certified by the Lucas test (p - 1 factorizations from factordb, ECM and PARI, re-checked here).

namespace OMA.Erdos1052E499

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1 hiding H1 H2 main


theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime_381807514177 : Nat.Prime 381807514177 :=
  lcert 5 [2, 2, 2, 2, 2, 2, 3, 11, 743, 243311] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_205006741598811803341 : Nat.Prime 205006741598811803341 :=
  lcert 6 [2, 2, 3, 5, 8948957, 381807514177] (by norm_num) (by reduce_mod_char) (by simp [prime_381807514177] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_368438138049559 : Nat.Prime 368438138049559 :=
  lcert 3 [2, 3, 17, 223621, 16152949] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_784773234045560671 : Nat.Prime 784773234045560671 :=
  lcert 6 [2, 3, 5, 71, 368438138049559] (by norm_num) (by reduce_mod_char) (by simp [prime_368438138049559] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_165849617 : Nat.Prime 165849617 :=
  lcert 3 [2, 2, 2, 2, 757, 13693] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_1822160764176306369698582099 : Nat.Prime 1822160764176306369698582099 :=
  lcert 2 [2, 7, 165849617, 784773234045560671] (by norm_num) (by reduce_mod_char) (by simp [prime_165849617, prime_784773234045560671] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_269837977 : Nat.Prime 269837977 :=
  lcert 7 [2, 2, 2, 3, 2129, 5281] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_9992082479003519 : Nat.Prime 9992082479003519 :=
  lcert 11 [2, 31, 53, 59, 191, 269837977] (by norm_num) (by reduce_mod_char) (by simp [prime_269837977] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_139889154706049267 : Nat.Prime 139889154706049267 :=
  lcert 2 [2, 7, 9992082479003519] (by norm_num) (by reduce_mod_char) (by simp [prime_9992082479003519] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_91051843 : Nat.Prime 91051843 :=
  lcert 2 [2, 3, 7, 109, 19889] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_318317243129 : Nat.Prime 318317243129 :=
  lcert 3 [2, 2, 2, 19, 23, 91051843] (by norm_num) (by reduce_mod_char) (by simp [prime_91051843] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_477085099566506296749105907250303 : Nat.Prime 477085099566506296749105907250303 :=
  lcert 10 [2, 11, 487, 318317243129, 139889154706049267] (by norm_num) (by reduce_mod_char) (by simp [prime_318317243129, prime_139889154706049267] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_3728689909491716802493036489257959126583802658876113672123055708670439187 : Nat.Prime 3728689909491716802493036489257959126583802658876113672123055708670439187 :=
  lcert 2 [2, 7, 7, 7, 7, 41, 89, 244781, 1822160764176306369698582099, 477085099566506296749105907250303] (by norm_num) (by reduce_mod_char) (by simp [prime_1822160764176306369698582099, prime_477085099566506296749105907250303] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_6205452525333840167932492021931303891839403267351152264774595166710420960732353266558612773140507 : Nat.Prime 6205452525333840167932492021931303891839403267351152264774595166710420960732353266558612773140507 :=
  lcert 2 [2, 3, 3, 11, 41, 205006741598811803341, 3728689909491716802493036489257959126583802658876113672123055708670439187] (by norm_num) (by reduce_mod_char) (by simp [prime_205006741598811803341, prime_3728689909491716802493036489257959126583802658876113672123055708670439187] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 : Nat.Prime 50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 :=
  lcert 19 [2, 2, 2, 3, 5, 5, 17, 229, 499, 6953201, 6205452525333840167932492021931303891839403267351152264774595166710420960732353266558612773140507] (by norm_num) (by reduce_mod_char) (by simp [prime_6205452525333840167932492021931303891839403267351152264774595166710420960732353266558612773140507] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_224068983959 : Nat.Prime 224068983959 :=
  lcert 7 [2, 170707, 656297] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_138922770054581 : Nat.Prime 138922770054581 :=
  lcert 2 [2, 2, 5, 31, 224068983959] (by norm_num) (by reduce_mod_char) (by simp [prime_224068983959] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_5650241619715768498259 : Nat.Prime 5650241619715768498259 :=
  lcert 2 [2, 11, 19, 97301, 138922770054581] (by norm_num) (by reduce_mod_char) (by simp [prime_138922770054581] <;> norm_num) (by simp; reduce_mod_char; decide)

-- 3^499 + 1: 7^2 divides 3821 + 1 (chain 50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 -> 5650241619715768498259 -> 3821).
theorem kill3_e499 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 3 ^ 499 ∣ 1 + 3 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 : 50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 ∈ P := S7 50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 prime_50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 (by norm_num) (hnz (by norm_num))
    ((by rw [show (3:ℕ) ^ 499 = 3 ^ 200 * (3 ^ 200 * 3 ^ 99) by rw [← pow_add, ← pow_add]]; norm_num : 50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 ∣ 1 + 3 ^ 499).trans hd)
  have g5650241619715768498259 : 5650241619715768498259 ∈ P := S1 5650241619715768498259 prime_5650241619715768498259 (by norm_num) (hnz (by norm_num)) 50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 g50291482856324544404027093373360635121063081581216864654202148086500144195079163724148106275521673861082817129401 (by norm_num)
  have g3821 : 3821 ∈ P := S1 3821 (by norm_num) (by norm_num) (hnz (by norm_num)) 5650241619715768498259 g5650241619715768498259 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3821 g3821 (by norm_num)

theorem H2_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 :=
  ⟨0, fun n h hiff he _ =>
    (kill_at h hiff (fun _ _ hP E => kill3_e499 hP E (by rw [he]))).elim⟩

end OMA.Erdos1052E499

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := OMA.Erdos1052E499.H2_proof
