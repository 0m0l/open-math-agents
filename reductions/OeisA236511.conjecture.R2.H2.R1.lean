import OMAReductions.R_OeisA236511_conjecture_R2
import Mathlib.NumberTheory.LucasPrimality

-- Reduction OeisA236511.conjecture.R2.H2.R1 of step OeisA236511.conjecture.R2.H2
-- Credit: @Pampasgras

/-! A quadruplet at p covers every integer n with p ≤ 3n and n < p.
A short chain therefore covers a long interval. We certify primality with
the Lucas test, recursively factoring p - 1 down to the prime 2. -/

namespace OMA.R_OeisA236511_conjecture_R2_H2_R1

private lemma prime_factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : fs.foldr (fun r t => Nat.Prime r ∧ t) True)
    (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rs ih =>
    change r.Prime ∧ _ at hf
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.dvd_prime hf.1).mp h |>.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih hf.2 h))

/-- The depth bound ensures that repeated halving reaches zero. -/
private lemma binary_power (p a d e : ℕ) (he : e < 2 ^ d) :
    let power : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f k => (f (k / 2) ^ 2 * a ^ (k % 2)) % p) d
    (Nat.cast (power e) : ZMod p) = (a : ZMod p) ^ e := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    exact (Nat.cast_one (R := ZMod p)).trans (pow_zero _).symm
  | succ d ih =>
    rw [pow_succ] at he
    have h := ih (e / 2) (by omega)
    dsimp only at h ⊢
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, h, Nat.cast_pow, ← pow_mul, ← pow_add]
    congr 1
    omega

private lemma lucas_certificate (p a d : ℕ) (fs : List ℕ)
    (hf : fs.foldr (fun r t => Nat.Prime r ∧ t) True)
    (check :
      let power := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f k => (f (k / 2) ^ 2 * a ^ (k % 2)) % p) d
      1 < p ∧ p ≤ 2 ^ d ∧ fs.prod = p - 1 ∧ power (p - 1) = 1 ∧
        fs.all (fun q => power ((p - 1) / q) % p != 1) = true) :
    p.Prime := by
  obtain ⟨hp, hb, hprod, hone, hrest⟩ := check
  apply lucas_primality p (a : ZMod p)
  · rw [← binary_power p a d (p - 1) (by omega), hone, Nat.cast_one]
  · intro q hq hd heq
    have hmem := prime_factor_mem hq fs hf (hprod.symm ▸ hd)
    have hne := (List.all_eq_true.mp hrest) q hmem
    have hlt : (p - 1) / q < 2 ^ d := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← binary_power p a d _ hlt, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp] at heq
    exact (bne_iff_ne.mp hne) heq

private theorem prime_3 : Nat.Prime 3 :=
  lucas_certificate 3 2 2 [2]
    ⟨Nat.prime_two, trivial⟩
    (by decide +kernel)

private theorem prime_5 : Nat.Prime 5 :=
  lucas_certificate 5 2 3 [2, 2]
    ⟨Nat.prime_two, Nat.prime_two, trivial⟩
    (by decide +kernel)

private theorem prime_7 : Nat.Prime 7 :=
  lucas_certificate 7 3 3 [2, 3]
    ⟨Nat.prime_two, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_11 : Nat.Prime 11 :=
  lucas_certificate 11 2 4 [2, 5]
    ⟨Nat.prime_two, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_13 : Nat.Prime 13 :=
  lucas_certificate 13 2 4 [2, 2, 3]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_17 : Nat.Prime 17 :=
  lucas_certificate 17 3 5 [2, 2, 2, 2]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, trivial⟩
    (by decide +kernel)

private theorem prime_19 : Nat.Prime 19 :=
  lucas_certificate 19 2 5 [2, 3, 3]
    ⟨Nat.prime_two, prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 :=
  lucas_certificate 23 5 5 [2, 11]
    ⟨Nat.prime_two, prime_11, trivial⟩
    (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 :=
  lucas_certificate 29 2 5 [2, 2, 7]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 :=
  lucas_certificate 31 3 5 [2, 3, 5]
    ⟨Nat.prime_two, prime_3, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_37 : Nat.Prime 37 :=
  lucas_certificate 37 2 6 [2, 2, 3, 3]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_41 : Nat.Prime 41 :=
  lucas_certificate 41 6 6 [2, 2, 2, 5]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_43 : Nat.Prime 43 :=
  lucas_certificate 43 3 6 [2, 3, 7]
    ⟨Nat.prime_two, prime_3, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_47 : Nat.Prime 47 :=
  lucas_certificate 47 5 6 [2, 23]
    ⟨Nat.prime_two, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_53 : Nat.Prime 53 :=
  lucas_certificate 53 2 6 [2, 2, 13]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_59 : Nat.Prime 59 :=
  lucas_certificate 59 2 6 [2, 29]
    ⟨Nat.prime_two, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_61 : Nat.Prime 61 :=
  lucas_certificate 61 2 6 [2, 2, 3, 5]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_67 : Nat.Prime 67 :=
  lucas_certificate 67 2 7 [2, 3, 11]
    ⟨Nat.prime_two, prime_3, prime_11, trivial⟩
    (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 :=
  lucas_certificate 71 7 7 [2, 5, 7]
    ⟨Nat.prime_two, prime_5, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_73 : Nat.Prime 73 :=
  lucas_certificate 73 5 7 [2, 2, 2, 3, 3]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_79 : Nat.Prime 79 :=
  lucas_certificate 79 3 7 [2, 3, 13]
    ⟨Nat.prime_two, prime_3, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 :=
  lucas_certificate 83 2 7 [2, 41]
    ⟨Nat.prime_two, prime_41, trivial⟩
    (by decide +kernel)

private theorem prime_89 : Nat.Prime 89 :=
  lucas_certificate 89 3 7 [2, 2, 2, 11]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_11, trivial⟩
    (by decide +kernel)

private theorem prime_97 : Nat.Prime 97 :=
  lucas_certificate 97 5 7 [2, 2, 2, 2, 2, 3]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_101 : Nat.Prime 101 :=
  lucas_certificate 101 2 7 [2, 2, 5, 5]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_103 : Nat.Prime 103 :=
  lucas_certificate 103 5 7 [2, 3, 17]
    ⟨Nat.prime_two, prime_3, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_107 : Nat.Prime 107 :=
  lucas_certificate 107 2 7 [2, 53]
    ⟨Nat.prime_two, prime_53, trivial⟩
    (by decide +kernel)

private theorem prime_109 : Nat.Prime 109 :=
  lucas_certificate 109 6 7 [2, 2, 3, 3, 3]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_113 : Nat.Prime 113 :=
  lucas_certificate 113 3 7 [2, 2, 2, 2, 7]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_127 : Nat.Prime 127 :=
  lucas_certificate 127 3 7 [2, 3, 3, 7]
    ⟨Nat.prime_two, prime_3, prime_3, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_131 : Nat.Prime 131 :=
  lucas_certificate 131 2 8 [2, 5, 13]
    ⟨Nat.prime_two, prime_5, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_137 : Nat.Prime 137 :=
  lucas_certificate 137 3 8 [2, 2, 2, 17]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_139 : Nat.Prime 139 :=
  lucas_certificate 139 2 8 [2, 3, 23]
    ⟨Nat.prime_two, prime_3, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_149 : Nat.Prime 149 :=
  lucas_certificate 149 2 8 [2, 2, 37]
    ⟨Nat.prime_two, Nat.prime_two, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_151 : Nat.Prime 151 :=
  lucas_certificate 151 6 8 [2, 3, 5, 5]
    ⟨Nat.prime_two, prime_3, prime_5, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_157 : Nat.Prime 157 :=
  lucas_certificate 157 5 8 [2, 2, 3, 13]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_163 : Nat.Prime 163 :=
  lucas_certificate 163 2 8 [2, 3, 3, 3, 3]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_173 : Nat.Prime 173 :=
  lucas_certificate 173 2 8 [2, 2, 43]
    ⟨Nat.prime_two, Nat.prime_two, prime_43, trivial⟩
    (by decide +kernel)

private theorem prime_179 : Nat.Prime 179 :=
  lucas_certificate 179 2 8 [2, 89]
    ⟨Nat.prime_two, prime_89, trivial⟩
    (by decide +kernel)

private theorem prime_191 : Nat.Prime 191 :=
  lucas_certificate 191 19 8 [2, 5, 19]
    ⟨Nat.prime_two, prime_5, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_193 : Nat.Prime 193 :=
  lucas_certificate 193 5 8 [2, 2, 2, 2, 2, 2, 3]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_197 : Nat.Prime 197 :=
  lucas_certificate 197 2 8 [2, 2, 7, 7]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_211 : Nat.Prime 211 :=
  lucas_certificate 211 2 8 [2, 3, 5, 7]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_223 : Nat.Prime 223 :=
  lucas_certificate 223 3 8 [2, 3, 37]
    ⟨Nat.prime_two, prime_3, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_239 : Nat.Prime 239 :=
  lucas_certificate 239 7 8 [2, 7, 17]
    ⟨Nat.prime_two, prime_7, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_241 : Nat.Prime 241 :=
  lucas_certificate 241 7 8 [2, 2, 2, 2, 3, 5]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_257 : Nat.Prime 257 :=
  lucas_certificate 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, Nat.prime_two, trivial⟩
    (by decide +kernel)

private theorem prime_269 : Nat.Prime 269 :=
  lucas_certificate 269 2 9 [2, 2, 67]
    ⟨Nat.prime_two, Nat.prime_two, prime_67, trivial⟩
    (by decide +kernel)

private theorem prime_271 : Nat.Prime 271 :=
  lucas_certificate 271 6 9 [2, 3, 3, 3, 5]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_277 : Nat.Prime 277 :=
  lucas_certificate 277 5 9 [2, 2, 3, 23]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_283 : Nat.Prime 283 :=
  lucas_certificate 283 3 9 [2, 3, 47]
    ⟨Nat.prime_two, prime_3, prime_47, trivial⟩
    (by decide +kernel)

private theorem prime_293 : Nat.Prime 293 :=
  lucas_certificate 293 2 9 [2, 2, 73]
    ⟨Nat.prime_two, Nat.prime_two, prime_73, trivial⟩
    (by decide +kernel)

private theorem prime_307 : Nat.Prime 307 :=
  lucas_certificate 307 5 9 [2, 3, 3, 17]
    ⟨Nat.prime_two, prime_3, prime_3, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_311 : Nat.Prime 311 :=
  lucas_certificate 311 17 9 [2, 5, 31]
    ⟨Nat.prime_two, prime_5, prime_31, trivial⟩
    (by decide +kernel)

private theorem prime_313 : Nat.Prime 313 :=
  lucas_certificate 313 10 9 [2, 2, 2, 3, 13]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_331 : Nat.Prime 331 :=
  lucas_certificate 331 3 9 [2, 3, 5, 11]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, trivial⟩
    (by decide +kernel)

private theorem prime_337 : Nat.Prime 337 :=
  lucas_certificate 337 10 9 [2, 2, 2, 2, 3, 7]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_347 : Nat.Prime 347 :=
  lucas_certificate 347 2 9 [2, 173]
    ⟨Nat.prime_two, prime_173, trivial⟩
    (by decide +kernel)

private theorem prime_349 : Nat.Prime 349 :=
  lucas_certificate 349 2 9 [2, 2, 3, 29]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_359 : Nat.Prime 359 :=
  lucas_certificate 359 7 9 [2, 179]
    ⟨Nat.prime_two, prime_179, trivial⟩
    (by decide +kernel)

private theorem prime_367 : Nat.Prime 367 :=
  lucas_certificate 367 6 9 [2, 3, 61]
    ⟨Nat.prime_two, prime_3, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_373 : Nat.Prime 373 :=
  lucas_certificate 373 2 9 [2, 2, 3, 31]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_31, trivial⟩
    (by decide +kernel)

private theorem prime_379 : Nat.Prime 379 :=
  lucas_certificate 379 2 9 [2, 3, 3, 3, 7]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_389 : Nat.Prime 389 :=
  lucas_certificate 389 2 9 [2, 2, 97]
    ⟨Nat.prime_two, Nat.prime_two, prime_97, trivial⟩
    (by decide +kernel)

private theorem prime_419 : Nat.Prime 419 :=
  lucas_certificate 419 2 9 [2, 11, 19]
    ⟨Nat.prime_two, prime_11, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_421 : Nat.Prime 421 :=
  lucas_certificate 421 2 9 [2, 2, 3, 5, 7]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_443 : Nat.Prime 443 :=
  lucas_certificate 443 2 9 [2, 13, 17]
    ⟨Nat.prime_two, prime_13, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_449 : Nat.Prime 449 :=
  lucas_certificate 449 3 9 [2, 2, 2, 2, 2, 2, 7]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_457 : Nat.Prime 457 :=
  lucas_certificate 457 13 9 [2, 2, 2, 3, 19]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_479 : Nat.Prime 479 :=
  lucas_certificate 479 13 9 [2, 239]
    ⟨Nat.prime_two, prime_239, trivial⟩
    (by decide +kernel)

private theorem prime_521 : Nat.Prime 521 :=
  lucas_certificate 521 3 10 [2, 2, 2, 5, 13]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_523 : Nat.Prime 523 :=
  lucas_certificate 523 2 10 [2, 3, 3, 29]
    ⟨Nat.prime_two, prime_3, prime_3, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_541 : Nat.Prime 541 :=
  lucas_certificate 541 2 10 [2, 2, 3, 3, 3, 5]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_577 : Nat.Prime 577 :=
  lucas_certificate 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_587 : Nat.Prime 587 :=
  lucas_certificate 587 2 10 [2, 293]
    ⟨Nat.prime_two, prime_293, trivial⟩
    (by decide +kernel)

private theorem prime_593 : Nat.Prime 593 :=
  lucas_certificate 593 3 10 [2, 2, 2, 2, 37]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_599 : Nat.Prime 599 :=
  lucas_certificate 599 7 10 [2, 13, 23]
    ⟨Nat.prime_two, prime_13, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_601 : Nat.Prime 601 :=
  lucas_certificate 601 7 10 [2, 2, 2, 3, 5, 5]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_607 : Nat.Prime 607 :=
  lucas_certificate 607 3 10 [2, 3, 101]
    ⟨Nat.prime_two, prime_3, prime_101, trivial⟩
    (by decide +kernel)

private theorem prime_619 : Nat.Prime 619 :=
  lucas_certificate 619 2 10 [2, 3, 103]
    ⟨Nat.prime_two, prime_3, prime_103, trivial⟩
    (by decide +kernel)

private theorem prime_673 : Nat.Prime 673 :=
  lucas_certificate 673 5 10 [2, 2, 2, 2, 2, 3, 7]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_7,
      trivial⟩
    (by decide +kernel)

private theorem prime_677 : Nat.Prime 677 :=
  lucas_certificate 677 2 10 [2, 2, 13, 13]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_683 : Nat.Prime 683 :=
  lucas_certificate 683 5 10 [2, 11, 31]
    ⟨Nat.prime_two, prime_11, prime_31, trivial⟩
    (by decide +kernel)

private theorem prime_691 : Nat.Prime 691 :=
  lucas_certificate 691 3 10 [2, 3, 5, 23]
    ⟨Nat.prime_two, prime_3, prime_5, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_719 : Nat.Prime 719 :=
  lucas_certificate 719 11 10 [2, 359]
    ⟨Nat.prime_two, prime_359, trivial⟩
    (by decide +kernel)

private theorem prime_733 : Nat.Prime 733 :=
  lucas_certificate 733 6 10 [2, 2, 3, 61]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_743 : Nat.Prime 743 :=
  lucas_certificate 743 5 10 [2, 7, 53]
    ⟨Nat.prime_two, prime_7, prime_53, trivial⟩
    (by decide +kernel)

private theorem prime_751 : Nat.Prime 751 :=
  lucas_certificate 751 3 10 [2, 3, 5, 5, 5]
    ⟨Nat.prime_two, prime_3, prime_5, prime_5, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_769 : Nat.Prime 769 :=
  lucas_certificate 769 11 10 [2, 2, 2, 2, 2, 2, 2, 2, 3]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, Nat.prime_two, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_773 : Nat.Prime 773 :=
  lucas_certificate 773 2 10 [2, 2, 193]
    ⟨Nat.prime_two, Nat.prime_two, prime_193, trivial⟩
    (by decide +kernel)

private theorem prime_787 : Nat.Prime 787 :=
  lucas_certificate 787 2 10 [2, 3, 131]
    ⟨Nat.prime_two, prime_3, prime_131, trivial⟩
    (by decide +kernel)

private theorem prime_827 : Nat.Prime 827 :=
  lucas_certificate 827 2 10 [2, 7, 59]
    ⟨Nat.prime_two, prime_7, prime_59, trivial⟩
    (by decide +kernel)

private theorem prime_839 : Nat.Prime 839 :=
  lucas_certificate 839 11 10 [2, 419]
    ⟨Nat.prime_two, prime_419, trivial⟩
    (by decide +kernel)

private theorem prime_877 : Nat.Prime 877 :=
  lucas_certificate 877 2 10 [2, 2, 3, 73]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_73, trivial⟩
    (by decide +kernel)

private theorem prime_881 : Nat.Prime 881 :=
  lucas_certificate 881 3 10 [2, 2, 2, 2, 5, 11]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_11, trivial⟩
    (by decide +kernel)

private theorem prime_887 : Nat.Prime 887 :=
  lucas_certificate 887 5 10 [2, 443]
    ⟨Nat.prime_two, prime_443, trivial⟩
    (by decide +kernel)

private theorem prime_937 : Nat.Prime 937 :=
  lucas_certificate 937 5 10 [2, 2, 2, 3, 3, 13]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_941 : Nat.Prime 941 :=
  lucas_certificate 941 2 10 [2, 2, 5, 47]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_47, trivial⟩
    (by decide +kernel)

private theorem prime_953 : Nat.Prime 953 :=
  lucas_certificate 953 3 10 [2, 2, 2, 7, 17]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_971 : Nat.Prime 971 :=
  lucas_certificate 971 6 10 [2, 5, 97]
    ⟨Nat.prime_two, prime_5, prime_97, trivial⟩
    (by decide +kernel)

private theorem prime_997 : Nat.Prime 997 :=
  lucas_certificate 997 7 10 [2, 2, 3, 83]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_83, trivial⟩
    (by decide +kernel)

private theorem prime_1021 : Nat.Prime 1021 :=
  lucas_certificate 1021 10 10 [2, 2, 3, 5, 17]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_1033 : Nat.Prime 1033 :=
  lucas_certificate 1033 5 11 [2, 2, 2, 3, 43]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_43, trivial⟩
    (by decide +kernel)

private theorem prime_1051 : Nat.Prime 1051 :=
  lucas_certificate 1051 7 11 [2, 3, 5, 5, 7]
    ⟨Nat.prime_two, prime_3, prime_5, prime_5, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_1061 : Nat.Prime 1061 :=
  lucas_certificate 1061 2 11 [2, 2, 5, 53]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_53, trivial⟩
    (by decide +kernel)

private theorem prime_1063 : Nat.Prime 1063 :=
  lucas_certificate 1063 3 11 [2, 3, 3, 59]
    ⟨Nat.prime_two, prime_3, prime_3, prime_59, trivial⟩
    (by decide +kernel)

private theorem prime_1097 : Nat.Prime 1097 :=
  lucas_certificate 1097 3 11 [2, 2, 2, 137]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_137, trivial⟩
    (by decide +kernel)

private theorem prime_1187 : Nat.Prime 1187 :=
  lucas_certificate 1187 2 11 [2, 593]
    ⟨Nat.prime_two, prime_593, trivial⟩
    (by decide +kernel)

private theorem prime_1201 : Nat.Prime 1201 :=
  lucas_certificate 1201 11 11 [2, 2, 2, 2, 3, 5, 5]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_5,
      trivial⟩
    (by decide +kernel)

private theorem prime_1231 : Nat.Prime 1231 :=
  lucas_certificate 1231 3 11 [2, 3, 5, 41]
    ⟨Nat.prime_two, prime_3, prime_5, prime_41, trivial⟩
    (by decide +kernel)

private theorem prime_1277 : Nat.Prime 1277 :=
  lucas_certificate 1277 2 11 [2, 2, 11, 29]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_1279 : Nat.Prime 1279 :=
  lucas_certificate 1279 3 11 [2, 3, 3, 71]
    ⟨Nat.prime_two, prime_3, prime_3, prime_71, trivial⟩
    (by decide +kernel)

private theorem prime_1297 : Nat.Prime 1297 :=
  lucas_certificate 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3,
      prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_1439 : Nat.Prime 1439 :=
  lucas_certificate 1439 7 11 [2, 719]
    ⟨Nat.prime_two, prime_719, trivial⟩
    (by decide +kernel)

private theorem prime_1453 : Nat.Prime 1453 :=
  lucas_certificate 1453 2 11 [2, 2, 3, 11, 11]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_11, trivial⟩
    (by decide +kernel)

private theorem prime_1459 : Nat.Prime 1459 :=
  lucas_certificate 1459 3 11 [2, 3, 3, 3, 3, 3, 3]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, trivial⟩
    (by decide +kernel)

private theorem prime_1471 : Nat.Prime 1471 :=
  lucas_certificate 1471 6 11 [2, 3, 5, 7, 7]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_1489 : Nat.Prime 1489 :=
  lucas_certificate 1489 14 11 [2, 2, 2, 2, 3, 31]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_31, trivial⟩
    (by decide +kernel)

private theorem prime_1567 : Nat.Prime 1567 :=
  lucas_certificate 1567 3 11 [2, 3, 3, 3, 29]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_1709 : Nat.Prime 1709 :=
  lucas_certificate 1709 3 11 [2, 2, 7, 61]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_1741 : Nat.Prime 1741 :=
  lucas_certificate 1741 2 11 [2, 2, 3, 5, 29]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_1889 : Nat.Prime 1889 :=
  lucas_certificate 1889 3 11 [2, 2, 2, 2, 2, 59]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_59,
      trivial⟩
    (by decide +kernel)

private theorem prime_1901 : Nat.Prime 1901 :=
  lucas_certificate 1901 2 11 [2, 2, 5, 5, 19]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_1933 : Nat.Prime 1933 :=
  lucas_certificate 1933 5 11 [2, 2, 3, 7, 23]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_7, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_2017 : Nat.Prime 2017 :=
  lucas_certificate 2017 5 11 [2, 2, 2, 2, 2, 3, 3, 7]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3,
      prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_2029 : Nat.Prime 2029 :=
  lucas_certificate 2029 2 11 [2, 2, 3, 13, 13]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_13, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_2129 : Nat.Prime 2129 :=
  lucas_certificate 2129 3 12 [2, 2, 2, 2, 7, 19]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_2131 : Nat.Prime 2131 :=
  lucas_certificate 2131 2 12 [2, 3, 5, 71]
    ⟨Nat.prime_two, prime_3, prime_5, prime_71, trivial⟩
    (by decide +kernel)

private theorem prime_2141 : Nat.Prime 2141 :=
  lucas_certificate 2141 2 12 [2, 2, 5, 107]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_107, trivial⟩
    (by decide +kernel)

private theorem prime_2213 : Nat.Prime 2213 :=
  lucas_certificate 2213 2 12 [2, 2, 7, 79]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_79, trivial⟩
    (by decide +kernel)

private theorem prime_2251 : Nat.Prime 2251 :=
  lucas_certificate 2251 7 12 [2, 3, 3, 5, 5, 5]
    ⟨Nat.prime_two, prime_3, prime_3, prime_5, prime_5, prime_5, trivial⟩
    (by decide +kernel)

private theorem prime_2293 : Nat.Prime 2293 :=
  lucas_certificate 2293 2 12 [2, 2, 3, 191]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_191, trivial⟩
    (by decide +kernel)

private theorem prime_2347 : Nat.Prime 2347 :=
  lucas_certificate 2347 3 12 [2, 3, 17, 23]
    ⟨Nat.prime_two, prime_3, prime_17, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_2371 : Nat.Prime 2371 :=
  lucas_certificate 2371 2 12 [2, 3, 5, 79]
    ⟨Nat.prime_two, prime_3, prime_5, prime_79, trivial⟩
    (by decide +kernel)

private theorem prime_2381 : Nat.Prime 2381 :=
  lucas_certificate 2381 3 12 [2, 2, 5, 7, 17]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_7, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_2477 : Nat.Prime 2477 :=
  lucas_certificate 2477 2 12 [2, 2, 619]
    ⟨Nat.prime_two, Nat.prime_two, prime_619, trivial⟩
    (by decide +kernel)

private theorem prime_2549 : Nat.Prime 2549 :=
  lucas_certificate 2549 2 12 [2, 2, 7, 7, 13]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_7, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_2621 : Nat.Prime 2621 :=
  lucas_certificate 2621 2 12 [2, 2, 5, 131]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_131, trivial⟩
    (by decide +kernel)

private theorem prime_2671 : Nat.Prime 2671 :=
  lucas_certificate 2671 7 12 [2, 3, 5, 89]
    ⟨Nat.prime_two, prime_3, prime_5, prime_89, trivial⟩
    (by decide +kernel)

private theorem prime_2699 : Nat.Prime 2699 :=
  lucas_certificate 2699 2 12 [2, 19, 71]
    ⟨Nat.prime_two, prime_19, prime_71, trivial⟩
    (by decide +kernel)

private theorem prime_2887 : Nat.Prime 2887 :=
  lucas_certificate 2887 5 12 [2, 3, 13, 37]
    ⟨Nat.prime_two, prime_3, prime_13, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_3037 : Nat.Prime 3037 :=
  lucas_certificate 3037 2 12 [2, 2, 3, 11, 23]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_3067 : Nat.Prime 3067 :=
  lucas_certificate 3067 2 12 [2, 3, 7, 73]
    ⟨Nat.prime_two, prime_3, prime_7, prime_73, trivial⟩
    (by decide +kernel)

private theorem prime_3299 : Nat.Prime 3299 :=
  lucas_certificate 3299 2 12 [2, 17, 97]
    ⟨Nat.prime_two, prime_17, prime_97, trivial⟩
    (by decide +kernel)

private theorem prime_3323 : Nat.Prime 3323 :=
  lucas_certificate 3323 2 12 [2, 11, 151]
    ⟨Nat.prime_two, prime_11, prime_151, trivial⟩
    (by decide +kernel)

private theorem prime_3511 : Nat.Prime 3511 :=
  lucas_certificate 3511 7 12 [2, 3, 3, 3, 5, 13]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_5, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_3593 : Nat.Prime 3593 :=
  lucas_certificate 3593 3 12 [2, 2, 2, 449]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_449, trivial⟩
    (by decide +kernel)

private theorem prime_3769 : Nat.Prime 3769 :=
  lucas_certificate 3769 7 12 [2, 2, 2, 3, 157]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_157, trivial⟩
    (by decide +kernel)

private theorem prime_3793 : Nat.Prime 3793 :=
  lucas_certificate 3793 5 12 [2, 2, 2, 2, 3, 79]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_79, trivial⟩
    (by decide +kernel)

private theorem prime_3803 : Nat.Prime 3803 :=
  lucas_certificate 3803 2 12 [2, 1901]
    ⟨Nat.prime_two, prime_1901, trivial⟩
    (by decide +kernel)

private theorem prime_3821 : Nat.Prime 3821 :=
  lucas_certificate 3821 3 12 [2, 2, 5, 191]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_191, trivial⟩
    (by decide +kernel)

private theorem prime_3917 : Nat.Prime 3917 :=
  lucas_certificate 3917 2 12 [2, 2, 11, 89]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_89, trivial⟩
    (by decide +kernel)

private theorem prime_4049 : Nat.Prime 4049 :=
  lucas_certificate 4049 3 12 [2, 2, 2, 2, 11, 23]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_11, prime_23, trivial⟩
    (by decide +kernel)

private theorem prime_4133 : Nat.Prime 4133 :=
  lucas_certificate 4133 2 13 [2, 2, 1033]
    ⟨Nat.prime_two, Nat.prime_two, prime_1033, trivial⟩
    (by decide +kernel)

private theorem prime_4201 : Nat.Prime 4201 :=
  lucas_certificate 4201 11 13 [2, 2, 2, 3, 5, 5, 7]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_5, prime_7, trivial⟩
    (by decide +kernel)

private theorem prime_4231 : Nat.Prime 4231 :=
  lucas_certificate 4231 3 13 [2, 3, 3, 5, 47]
    ⟨Nat.prime_two, prime_3, prime_3, prime_5, prime_47, trivial⟩
    (by decide +kernel)

private theorem prime_4259 : Nat.Prime 4259 :=
  lucas_certificate 4259 2 13 [2, 2129]
    ⟨Nat.prime_two, prime_2129, trivial⟩
    (by decide +kernel)

private theorem prime_4283 : Nat.Prime 4283 :=
  lucas_certificate 4283 2 13 [2, 2141]
    ⟨Nat.prime_two, prime_2141, trivial⟩
    (by decide +kernel)

private theorem prime_4447 : Nat.Prime 4447 :=
  lucas_certificate 4447 3 13 [2, 3, 3, 13, 19]
    ⟨Nat.prime_two, prime_3, prime_3, prime_13, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_4973 : Nat.Prime 4973 :=
  lucas_certificate 4973 2 13 [2, 2, 11, 113]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_113, trivial⟩
    (by decide +kernel)

private theorem prime_5003 : Nat.Prime 5003 :=
  lucas_certificate 5003 2 13 [2, 41, 61]
    ⟨Nat.prime_two, prime_41, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_5051 : Nat.Prime 5051 :=
  lucas_certificate 5051 2 13 [2, 5, 5, 101]
    ⟨Nat.prime_two, prime_5, prime_5, prime_101, trivial⟩
    (by decide +kernel)

private theorem prime_5099 : Nat.Prime 5099 :=
  lucas_certificate 5099 2 13 [2, 2549]
    ⟨Nat.prime_two, prime_2549, trivial⟩
    (by decide +kernel)

private theorem prime_5227 : Nat.Prime 5227 :=
  lucas_certificate 5227 2 13 [2, 3, 13, 67]
    ⟨Nat.prime_two, prime_3, prime_13, prime_67, trivial⟩
    (by decide +kernel)

private theorem prime_5399 : Nat.Prime 5399 :=
  lucas_certificate 5399 7 13 [2, 2699]
    ⟨Nat.prime_two, prime_2699, trivial⟩
    (by decide +kernel)

private theorem prime_5521 : Nat.Prime 5521 :=
  lucas_certificate 5521 11 13 [2, 2, 2, 2, 3, 5, 23]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_23,
      trivial⟩
    (by decide +kernel)

private theorem prime_5749 : Nat.Prime 5749 :=
  lucas_certificate 5749 2 13 [2, 2, 3, 479]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_479, trivial⟩
    (by decide +kernel)

private theorem prime_5813 : Nat.Prime 5813 :=
  lucas_certificate 5813 2 13 [2, 2, 1453]
    ⟨Nat.prime_two, Nat.prime_two, prime_1453, trivial⟩
    (by decide +kernel)

private theorem prime_6007 : Nat.Prime 6007 :=
  lucas_certificate 6007 3 13 [2, 3, 7, 11, 13]
    ⟨Nat.prime_two, prime_3, prime_7, prime_11, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_6121 : Nat.Prime 6121 :=
  lucas_certificate 6121 7 13 [2, 2, 2, 3, 3, 5, 17]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_5, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_6199 : Nat.Prime 6199 :=
  lucas_certificate 6199 3 13 [2, 3, 1033]
    ⟨Nat.prime_two, prime_3, prime_1033, trivial⟩
    (by decide +kernel)

private theorem prime_6221 : Nat.Prime 6221 :=
  lucas_certificate 6221 3 13 [2, 2, 5, 311]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_311, trivial⟩
    (by decide +kernel)

private theorem prime_6449 : Nat.Prime 6449 :=
  lucas_certificate 6449 3 13 [2, 2, 2, 2, 13, 31]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_13, prime_31, trivial⟩
    (by decide +kernel)

private theorem prime_6521 : Nat.Prime 6521 :=
  lucas_certificate 6521 6 13 [2, 2, 2, 5, 163]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_163, trivial⟩
    (by decide +kernel)

private theorem prime_6553 : Nat.Prime 6553 :=
  lucas_certificate 6553 10 13 [2, 2, 2, 3, 3, 7, 13]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_7, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_6599 : Nat.Prime 6599 :=
  lucas_certificate 6599 13 13 [2, 3299]
    ⟨Nat.prime_two, prime_3299, trivial⟩
    (by decide +kernel)

private theorem prime_6869 : Nat.Prime 6869 :=
  lucas_certificate 6869 2 13 [2, 2, 17, 101]
    ⟨Nat.prime_two, Nat.prime_two, prime_17, prime_101, trivial⟩
    (by decide +kernel)

private theorem prime_6917 : Nat.Prime 6917 :=
  lucas_certificate 6917 2 13 [2, 2, 7, 13, 19]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_13, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_6967 : Nat.Prime 6967 :=
  lucas_certificate 6967 5 13 [2, 3, 3, 3, 3, 43]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_43, trivial⟩
    (by decide +kernel)

private theorem prime_6971 : Nat.Prime 6971 :=
  lucas_certificate 6971 2 13 [2, 5, 17, 41]
    ⟨Nat.prime_two, prime_5, prime_17, prime_41, trivial⟩
    (by decide +kernel)

private theorem prime_7187 : Nat.Prime 7187 :=
  lucas_certificate 7187 2 13 [2, 3593]
    ⟨Nat.prime_two, prime_3593, trivial⟩
    (by decide +kernel)

private theorem prime_7331 : Nat.Prime 7331 :=
  lucas_certificate 7331 2 13 [2, 5, 733]
    ⟨Nat.prime_two, prime_5, prime_733, trivial⟩
    (by decide +kernel)

private theorem prime_7643 : Nat.Prime 7643 :=
  lucas_certificate 7643 2 13 [2, 3821]
    ⟨Nat.prime_two, prime_3821, trivial⟩
    (by decide +kernel)

private theorem prime_7723 : Nat.Prime 7723 :=
  lucas_certificate 7723 3 13 [2, 3, 3, 3, 11, 13]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_11, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_7993 : Nat.Prime 7993 :=
  lucas_certificate 7993 5 13 [2, 2, 2, 3, 3, 3, 37]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_8009 : Nat.Prime 8009 :=
  lucas_certificate 8009 3 13 [2, 2, 2, 7, 11, 13]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_11, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_8117 : Nat.Prime 8117 :=
  lucas_certificate 8117 2 13 [2, 2, 2029]
    ⟨Nat.prime_two, Nat.prime_two, prime_2029, trivial⟩
    (by decide +kernel)

private theorem prime_8191 : Nat.Prime 8191 :=
  lucas_certificate 8191 17 13 [2, 3, 3, 5, 7, 13]
    ⟨Nat.prime_two, prime_3, prime_3, prime_5, prime_7, prime_13, trivial⟩
    (by decide +kernel)

private theorem prime_8377 : Nat.Prime 8377 :=
  lucas_certificate 8377 5 14 [2, 2, 2, 3, 349]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_349, trivial⟩
    (by decide +kernel)

private theorem prime_8419 : Nat.Prime 8419 :=
  lucas_certificate 8419 3 14 [2, 3, 23, 61]
    ⟨Nat.prime_two, prime_3, prime_23, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_8863 : Nat.Prime 8863 :=
  lucas_certificate 8863 3 14 [2, 3, 7, 211]
    ⟨Nat.prime_two, prime_3, prime_7, prime_211, trivial⟩
    (by decide +kernel)

private theorem prime_9377 : Nat.Prime 9377 :=
  lucas_certificate 9377 3 14 [2, 2, 2, 2, 2, 293]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_293,
      trivial⟩
    (by decide +kernel)

private theorem prime_9883 : Nat.Prime 9883 :=
  lucas_certificate 9883 2 14 [2, 3, 3, 3, 3, 61]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_9931 : Nat.Prime 9931 :=
  lucas_certificate 9931 10 14 [2, 3, 5, 331]
    ⟨Nat.prime_two, prime_3, prime_5, prime_331, trivial⟩
    (by decide +kernel)

private theorem prime_9973 : Nat.Prime 9973 :=
  lucas_certificate 9973 11 14 [2, 2, 3, 3, 277]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_277, trivial⟩
    (by decide +kernel)

private theorem prime_10007 : Nat.Prime 10007 :=
  lucas_certificate 10007 5 14 [2, 5003]
    ⟨Nat.prime_two, prime_5003, trivial⟩
    (by decide +kernel)

private theorem prime_10487 : Nat.Prime 10487 :=
  lucas_certificate 10487 5 14 [2, 7, 7, 107]
    ⟨Nat.prime_two, prime_7, prime_7, prime_107, trivial⟩
    (by decide +kernel)

private theorem prime_10859 : Nat.Prime 10859 :=
  lucas_certificate 10859 2 14 [2, 61, 89]
    ⟨Nat.prime_two, prime_61, prime_89, trivial⟩
    (by decide +kernel)

private theorem prime_12973 : Nat.Prime 12973 :=
  lucas_certificate 12973 14 14 [2, 2, 3, 23, 47]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_23, prime_47, trivial⟩
    (by decide +kernel)

private theorem prime_13367 : Nat.Prime 13367 :=
  lucas_certificate 13367 5 14 [2, 41, 163]
    ⟨Nat.prime_two, prime_41, prime_163, trivial⟩
    (by decide +kernel)

private theorem prime_14369 : Nat.Prime 14369 :=
  lucas_certificate 14369 3 14 [2, 2, 2, 2, 2, 449]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_449,
      trivial⟩
    (by decide +kernel)

private theorem prime_14821 : Nat.Prime 14821 :=
  lucas_certificate 14821 2 14 [2, 2, 3, 5, 13, 19]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_13, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_15077 : Nat.Prime 15077 :=
  lucas_certificate 15077 2 14 [2, 2, 3769]
    ⟨Nat.prime_two, Nat.prime_two, prime_3769, trivial⟩
    (by decide +kernel)

private theorem prime_15667 : Nat.Prime 15667 :=
  lucas_certificate 15667 2 14 [2, 3, 7, 373]
    ⟨Nat.prime_two, prime_3, prime_7, prime_373, trivial⟩
    (by decide +kernel)

private theorem prime_16619 : Nat.Prime 16619 :=
  lucas_certificate 16619 2 15 [2, 7, 1187]
    ⟨Nat.prime_two, prime_7, prime_1187, trivial⟩
    (by decide +kernel)

private theorem prime_19207 : Nat.Prime 19207 :=
  lucas_certificate 19207 5 15 [2, 3, 3, 11, 97]
    ⟨Nat.prime_two, prime_3, prime_3, prime_11, prime_97, trivial⟩
    (by decide +kernel)

private theorem prime_19993 : Nat.Prime 19993 :=
  lucas_certificate 19993 10 15 [2, 2, 2, 3, 7, 7, 17]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_7, prime_7, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_20369 : Nat.Prime 20369 :=
  lucas_certificate 20369 3 15 [2, 2, 2, 2, 19, 67]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_19, prime_67, trivial⟩
    (by decide +kernel)

private theorem prime_22741 : Nat.Prime 22741 :=
  lucas_certificate 22741 7 15 [2, 2, 3, 5, 379]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_379, trivial⟩
    (by decide +kernel)

private theorem prime_22993 : Nat.Prime 22993 :=
  lucas_certificate 22993 5 15 [2, 2, 2, 2, 3, 479]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_479, trivial⟩
    (by decide +kernel)

private theorem prime_23537 : Nat.Prime 23537 :=
  lucas_certificate 23537 3 15 [2, 2, 2, 2, 1471]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_1471, trivial⟩
    (by decide +kernel)

private theorem prime_24281 : Nat.Prime 24281 :=
  lucas_certificate 24281 3 15 [2, 2, 2, 5, 607]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_607, trivial⟩
    (by decide +kernel)

private theorem prime_25013 : Nat.Prime 25013 :=
  lucas_certificate 25013 2 15 [2, 2, 13, 13, 37]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, prime_13, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_26357 : Nat.Prime 26357 :=
  lucas_certificate 26357 2 15 [2, 2, 11, 599]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_599, trivial⟩
    (by decide +kernel)

private theorem prime_31337 : Nat.Prime 31337 :=
  lucas_certificate 31337 3 15 [2, 2, 2, 3917]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3917, trivial⟩
    (by decide +kernel)

private theorem prime_31891 : Nat.Prime 31891 :=
  lucas_certificate 31891 2 15 [2, 3, 5, 1063]
    ⟨Nat.prime_two, prime_3, prime_5, prime_1063, trivial⟩
    (by decide +kernel)

private theorem prime_31973 : Nat.Prime 31973 :=
  lucas_certificate 31973 2 15 [2, 2, 7993]
    ⟨Nat.prime_two, Nat.prime_two, prime_7993, trivial⟩
    (by decide +kernel)

private theorem prime_32887 : Nat.Prime 32887 :=
  lucas_certificate 32887 3 16 [2, 3, 3, 3, 3, 7, 29]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_7, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_33769 : Nat.Prime 33769 :=
  lucas_certificate 33769 11 16 [2, 2, 2, 3, 3, 7, 67]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_7, prime_67, trivial⟩
    (by decide +kernel)

private theorem prime_35111 : Nat.Prime 35111 :=
  lucas_certificate 35111 13 16 [2, 5, 3511]
    ⟨Nat.prime_two, prime_5, prime_3511, trivial⟩
    (by decide +kernel)

private theorem prime_35869 : Nat.Prime 35869 :=
  lucas_certificate 35869 10 16 [2, 2, 3, 7, 7, 61]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_7, prime_7, prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_36929 : Nat.Prime 36929 :=
  lucas_certificate 36929 3 16 [2, 2, 2, 2, 2, 2, 577]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_577, trivial⟩
    (by decide +kernel)

private theorem prime_37871 : Nat.Prime 37871 :=
  lucas_certificate 37871 7 16 [2, 5, 7, 541]
    ⟨Nat.prime_two, prime_5, prime_7, prime_541, trivial⟩
    (by decide +kernel)

private theorem prime_40189 : Nat.Prime 40189 :=
  lucas_certificate 40189 2 16 [2, 2, 3, 17, 197]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_17, prime_197, trivial⟩
    (by decide +kernel)

private theorem prime_40193 : Nat.Prime 40193 :=
  lucas_certificate 40193 3 16 [2, 2, 2, 2, 2, 2, 2, 2, 157]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, Nat.prime_two, prime_157, trivial⟩
    (by decide +kernel)

private theorem prime_40739 : Nat.Prime 40739 :=
  lucas_certificate 40739 2 16 [2, 20369]
    ⟨Nat.prime_two, prime_20369, trivial⟩
    (by decide +kernel)

private theorem prime_46523 : Nat.Prime 46523 :=
  lucas_certificate 46523 5 16 [2, 7, 3323]
    ⟨Nat.prime_two, prime_7, prime_3323, trivial⟩
    (by decide +kernel)

private theorem prime_47093 : Nat.Prime 47093 :=
  lucas_certificate 47093 2 16 [2, 2, 61, 193]
    ⟨Nat.prime_two, Nat.prime_two, prime_61, prime_193, trivial⟩
    (by decide +kernel)

private theorem prime_48563 : Nat.Prime 48563 :=
  lucas_certificate 48563 2 16 [2, 24281]
    ⟨Nat.prime_two, prime_24281, trivial⟩
    (by decide +kernel)

private theorem prime_51481 : Nat.Prime 51481 :=
  lucas_certificate 51481 17 16 [2, 2, 2, 3, 3, 5, 11, 13]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_5, prime_11, prime_13,
      trivial⟩
    (by decide +kernel)

private theorem prime_51893 : Nat.Prime 51893 :=
  lucas_certificate 51893 2 16 [2, 2, 12973]
    ⟨Nat.prime_two, Nat.prime_two, prime_12973, trivial⟩
    (by decide +kernel)

private theorem prime_54347 : Nat.Prime 54347 :=
  lucas_certificate 54347 2 16 [2, 29, 937]
    ⟨Nat.prime_two, prime_29, prime_937, trivial⟩
    (by decide +kernel)

private theorem prime_54623 : Nat.Prime 54623 :=
  lucas_certificate 54623 5 16 [2, 31, 881]
    ⟨Nat.prime_two, prime_31, prime_881, trivial⟩
    (by decide +kernel)

private theorem prime_56263 : Nat.Prime 56263 :=
  lucas_certificate 56263 3 16 [2, 3, 9377]
    ⟨Nat.prime_two, prime_3, prime_9377, trivial⟩
    (by decide +kernel)

private theorem prime_57179 : Nat.Prime 57179 :=
  lucas_certificate 57179 2 16 [2, 11, 23, 113]
    ⟨Nat.prime_two, prime_11, prime_23, prime_113, trivial⟩
    (by decide +kernel)

private theorem prime_60689 : Nat.Prime 60689 :=
  lucas_certificate 60689 3 16 [2, 2, 2, 2, 3793]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3793, trivial⟩
    (by decide +kernel)

private theorem prime_63803 : Nat.Prime 63803 :=
  lucas_certificate 63803 2 16 [2, 19, 23, 73]
    ⟨Nat.prime_two, prime_19, prime_23, prime_73, trivial⟩
    (by decide +kernel)

private theorem prime_64081 : Nat.Prime 64081 :=
  lucas_certificate 64081 11 16 [2, 2, 2, 2, 3, 3, 5, 89]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_5,
      prime_89, trivial⟩
    (by decide +kernel)

private theorem prime_65287 : Nat.Prime 65287 :=
  lucas_certificate 65287 3 16 [2, 3, 3, 3, 3, 13, 31]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_13, prime_31, trivial⟩
    (by decide +kernel)

private theorem prime_67391 : Nat.Prime 67391 :=
  lucas_certificate 67391 7 17 [2, 5, 23, 293]
    ⟨Nat.prime_two, prime_5, prime_23, prime_293, trivial⟩
    (by decide +kernel)

private theorem prime_69739 : Nat.Prime 69739 :=
  lucas_certificate 69739 2 17 [2, 3, 59, 197]
    ⟨Nat.prime_two, prime_3, prime_59, prime_197, trivial⟩
    (by decide +kernel)

private theorem prime_70223 : Nat.Prime 70223 :=
  lucas_certificate 70223 5 17 [2, 35111]
    ⟨Nat.prime_two, prime_35111, trivial⟩
    (by decide +kernel)

private theorem prime_76631 : Nat.Prime 76631 :=
  lucas_certificate 76631 7 17 [2, 5, 79, 97]
    ⟨Nat.prime_two, prime_5, prime_79, prime_97, trivial⟩
    (by decide +kernel)

private theorem prime_80387 : Nat.Prime 80387 :=
  lucas_certificate 80387 2 17 [2, 40193]
    ⟨Nat.prime_two, prime_40193, trivial⟩
    (by decide +kernel)

private theorem prime_84391 : Nat.Prime 84391 :=
  lucas_certificate 84391 3 17 [2, 3, 5, 29, 97]
    ⟨Nat.prime_two, prime_3, prime_5, prime_29, prime_97, trivial⟩
    (by decide +kernel)

private theorem prime_87991 : Nat.Prime 87991 :=
  lucas_certificate 87991 6 17 [2, 3, 5, 7, 419]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_419, trivial⟩
    (by decide +kernel)

private theorem prime_93047 : Nat.Prime 93047 :=
  lucas_certificate 93047 5 17 [2, 46523]
    ⟨Nat.prime_two, prime_46523, trivial⟩
    (by decide +kernel)

private theorem prime_96401 : Nat.Prime 96401 :=
  lucas_certificate 96401 3 17 [2, 2, 2, 2, 5, 5, 241]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_241,
      trivial⟩
    (by decide +kernel)

private theorem prime_97127 : Nat.Prime 97127 :=
  lucas_certificate 97127 5 17 [2, 48563]
    ⟨Nat.prime_two, prime_48563, trivial⟩
    (by decide +kernel)

private theorem prime_103457 : Nat.Prime 103457 :=
  lucas_certificate 103457 3 17 [2, 2, 2, 2, 2, 53, 61]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_53,
      prime_61, trivial⟩
    (by decide +kernel)

private theorem prime_106961 : Nat.Prime 106961 :=
  lucas_certificate 106961 3 17 [2, 2, 2, 2, 5, 7, 191]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_7, prime_191,
      trivial⟩
    (by decide +kernel)

private theorem prime_108677 : Nat.Prime 108677 :=
  lucas_certificate 108677 2 17 [2, 2, 101, 269]
    ⟨Nat.prime_two, Nat.prime_two, prime_101, prime_269, trivial⟩
    (by decide +kernel)

private theorem prime_112657 : Nat.Prime 112657 :=
  lucas_certificate 112657 7 17 [2, 2, 2, 2, 3, 2347]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_2347, trivial⟩
    (by decide +kernel)

private theorem prime_129193 : Nat.Prime 129193 :=
  lucas_certificate 129193 5 17 [2, 2, 2, 3, 7, 769]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_7, prime_769, trivial⟩
    (by decide +kernel)

private theorem prime_137947 : Nat.Prime 137947 :=
  lucas_certificate 137947 2 18 [2, 3, 83, 277]
    ⟨Nat.prime_two, prime_3, prime_83, prime_277, trivial⟩
    (by decide +kernel)

private theorem prime_141223 : Nat.Prime 141223 :=
  lucas_certificate 141223 3 18 [2, 3, 23537]
    ⟨Nat.prime_two, prime_3, prime_23537, trivial⟩
    (by decide +kernel)

private theorem prime_144161 : Nat.Prime 144161 :=
  lucas_certificate 144161 3 18 [2, 2, 2, 2, 2, 5, 17, 53]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5,
      prime_17, prime_53, trivial⟩
    (by decide +kernel)

private theorem prime_144163 : Nat.Prime 144163 :=
  lucas_certificate 144163 3 18 [2, 3, 3, 8009]
    ⟨Nat.prime_two, prime_3, prime_3, prime_8009, trivial⟩
    (by decide +kernel)

private theorem prime_144167 : Nat.Prime 144167 :=
  lucas_certificate 144167 5 18 [2, 11, 6553]
    ⟨Nat.prime_two, prime_11, prime_6553, trivial⟩
    (by decide +kernel)

private theorem prime_144169 : Nat.Prime 144169 :=
  lucas_certificate 144169 23 18 [2, 2, 2, 3, 6007]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_6007, trivial⟩
    (by decide +kernel)

private theorem prime_175523 : Nat.Prime 175523 :=
  lucas_certificate 175523 2 18 [2, 19, 31, 149]
    ⟨Nat.prime_two, prime_19, prime_31, prime_149, trivial⟩
    (by decide +kernel)

private theorem prime_205063 : Nat.Prime 205063 :=
  lucas_certificate 205063 3 18 [2, 3, 11, 13, 239]
    ⟨Nat.prime_two, prime_3, prime_11, prime_13, prime_239, trivial⟩
    (by decide +kernel)

private theorem prime_222289 : Nat.Prime 222289 :=
  lucas_certificate 222289 13 18 [2, 2, 2, 2, 3, 11, 421]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_421,
      trivial⟩
    (by decide +kernel)

private theorem prime_274069 : Nat.Prime 274069 :=
  lucas_certificate 274069 2 19 [2, 2, 3, 3, 23, 331]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_23, prime_331, trivial⟩
    (by decide +kernel)

private theorem prime_347329 : Nat.Prime 347329 :=
  lucas_certificate 347329 7 19 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 67]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, prime_3, prime_3, prime_3, prime_67, trivial⟩
    (by decide +kernel)

private theorem prime_395671 : Nat.Prime 395671 :=
  lucas_certificate 395671 15 19 [2, 3, 5, 11, 11, 109]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, prime_11, prime_109, trivial⟩
    (by decide +kernel)

private theorem prime_397057 : Nat.Prime 397057 :=
  lucas_certificate 397057 17 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 47]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_47, trivial⟩
    (by decide +kernel)

private theorem prime_419051 : Nat.Prime 419051 :=
  lucas_certificate 419051 2 19 [2, 5, 5, 17, 17, 29]
    ⟨Nat.prime_two, prime_5, prime_5, prime_17, prime_17, prime_29, trivial⟩
    (by decide +kernel)

private theorem prime_419053 : Nat.Prime 419053 :=
  lucas_certificate 419053 2 19 [2, 2, 3, 47, 743]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_47, prime_743, trivial⟩
    (by decide +kernel)

private theorem prime_419057 : Nat.Prime 419057 :=
  lucas_certificate 419057 5 19 [2, 2, 2, 2, 11, 2381]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_11, prime_2381, trivial⟩
    (by decide +kernel)

private theorem prime_419059 : Nat.Prime 419059 :=
  lucas_certificate 419059 2 19 [2, 3, 3, 31, 751]
    ⟨Nat.prime_two, prime_3, prime_3, prime_31, prime_751, trivial⟩
    (by decide +kernel)

private theorem prime_468599 : Nat.Prime 468599 :=
  lucas_certificate 468599 17 19 [2, 13, 67, 269]
    ⟨Nat.prime_two, prime_13, prime_67, prime_269, trivial⟩
    (by decide +kernel)

private theorem prime_605551 : Nat.Prime 605551 :=
  lucas_certificate 605551 3 20 [2, 3, 5, 5, 11, 367]
    ⟨Nat.prime_two, prime_3, prime_5, prime_5, prime_11, prime_367, trivial⟩
    (by decide +kernel)

private theorem prime_607993 : Nat.Prime 607993 :=
  lucas_certificate 607993 20 20 [2, 2, 2, 3, 7, 7, 11, 47]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_7, prime_7, prime_11, prime_47,
      trivial⟩
    (by decide +kernel)

private theorem prime_733793 : Nat.Prime 733793 :=
  lucas_certificate 733793 3 20 [2, 2, 2, 2, 2, 23, 997]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_23,
      prime_997, trivial⟩
    (by decide +kernel)

private theorem prime_757711 : Nat.Prime 757711 :=
  lucas_certificate 757711 3 20 [2, 3, 3, 5, 8419]
    ⟨Nat.prime_two, prime_3, prime_3, prime_5, prime_8419, trivial⟩
    (by decide +kernel)

private theorem prime_1207249 : Nat.Prime 1207249 :=
  lucas_certificate 1207249 19 21 [2, 2, 2, 2, 3, 7, 3593]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_7, prime_3593,
      trivial⟩
    (by decide +kernel)

private theorem prime_1230371 : Nat.Prime 1230371 :=
  lucas_certificate 1230371 2 21 [2, 5, 61, 2017]
    ⟨Nat.prime_two, prime_5, prime_61, prime_2017, trivial⟩
    (by decide +kernel)

private theorem prime_1230373 : Nat.Prime 1230373 :=
  lucas_certificate 1230373 2 21 [2, 2, 3, 3, 11, 13, 239]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_11, prime_13, prime_239, trivial⟩
    (by decide +kernel)

private theorem prime_1230377 : Nat.Prime 1230377 :=
  lucas_certificate 1230377 3 21 [2, 2, 2, 7, 127, 173]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_127, prime_173, trivial⟩
    (by decide +kernel)

private theorem prime_1230379 : Nat.Prime 1230379 :=
  lucas_certificate 1230379 2 21 [2, 3, 205063]
    ⟨Nat.prime_two, prime_3, prime_205063, trivial⟩
    (by decide +kernel)

private theorem prime_1287157 : Nat.Prime 1287157 :=
  lucas_certificate 1287157 2 21 [2, 2, 3, 13, 37, 223]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_13, prime_37, prime_223, trivial⟩
    (by decide +kernel)

private theorem prime_1325483 : Nat.Prime 1325483 :=
  lucas_certificate 1325483 2 21 [2, 311, 2131]
    ⟨Nat.prime_two, prime_311, prime_2131, trivial⟩
    (by decide +kernel)

private theorem prime_1521479 : Nat.Prime 1521479 :=
  lucas_certificate 1521479 7 21 [2, 7, 108677]
    ⟨Nat.prime_two, prime_7, prime_108677, trivial⟩
    (by decide +kernel)

private theorem prime_1685549 : Nat.Prime 1685549 :=
  lucas_certificate 1685549 2 21 [2, 2, 283, 1489]
    ⟨Nat.prime_two, Nat.prime_two, prime_283, prime_1489, trivial⟩
    (by decide +kernel)

private theorem prime_1782281 : Nat.Prime 1782281 :=
  lucas_certificate 1782281 3 21 [2, 2, 2, 5, 17, 2621]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_17, prime_2621, trivial⟩
    (by decide +kernel)

private theorem prime_1793173 : Nat.Prime 1793173 :=
  lucas_certificate 1793173 2 21 [2, 2, 3, 23, 73, 89]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_23, prime_73, prime_89, trivial⟩
    (by decide +kernel)

private theorem prime_2038537 : Nat.Prime 2038537 :=
  lucas_certificate 2038537 5 21 [2, 2, 2, 3, 3, 23, 1231]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_23, prime_1231,
      trivial⟩
    (by decide +kernel)

private theorem prime_2069141 : Nat.Prime 2069141 :=
  lucas_certificate 2069141 2 21 [2, 2, 5, 103457]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_103457, trivial⟩
    (by decide +kernel)

private theorem prime_2225533 : Nat.Prime 2225533 :=
  lucas_certificate 2225533 2 22 [2, 2, 3, 191, 971]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_191, prime_971, trivial⟩
    (by decide +kernel)

private theorem prime_2363831 : Nat.Prime 2363831 :=
  lucas_certificate 2363831 7 22 [2, 5, 7, 33769]
    ⟨Nat.prime_two, prime_5, prime_7, prime_33769, trivial⟩
    (by decide +kernel)

private theorem prime_2644687 : Nat.Prime 2644687 :=
  lucas_certificate 2644687 3 22 [2, 3, 3, 11, 19, 19, 37]
    ⟨Nat.prime_two, prime_3, prime_3, prime_11, prime_19, prime_19, prime_37, trivial⟩
    (by decide +kernel)

private theorem prime_2807071 : Nat.Prime 2807071 :=
  lucas_certificate 2807071 13 22 [2, 3, 5, 7, 13367]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_13367, trivial⟩
    (by decide +kernel)

private theorem prime_3586901 : Nat.Prime 3586901 :=
  lucas_certificate 3586901 2 22 [2, 2, 5, 5, 35869]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_35869, trivial⟩
    (by decide +kernel)

private theorem prime_3586903 : Nat.Prime 3586903 :=
  lucas_certificate 3586903 13 22 [2, 3, 11, 54347]
    ⟨Nat.prime_two, prime_3, prime_11, prime_54347, trivial⟩
    (by decide +kernel)

private theorem prime_3586907 : Nat.Prime 3586907 :=
  lucas_certificate 3586907 2 22 [2, 293, 6121]
    ⟨Nat.prime_two, prime_293, prime_6121, trivial⟩
    (by decide +kernel)

private theorem prime_3586909 : Nat.Prime 3586909 :=
  lucas_certificate 3586909 2 22 [2, 2, 3, 13, 22993]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_13, prime_22993, trivial⟩
    (by decide +kernel)

private theorem prime_3916529 : Nat.Prime 3916529 :=
  lucas_certificate 3916529 3 22 [2, 2, 2, 2, 7, 11, 11, 17, 17]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_11, prime_11,
      prime_17, prime_17, trivial⟩
    (by decide +kernel)

private theorem prime_3948283 : Nat.Prime 3948283 :=
  lucas_certificate 3948283 3 22 [2, 3, 3, 13, 47, 359]
    ⟨Nat.prime_two, prime_3, prime_3, prime_13, prime_47, prime_359, trivial⟩
    (by decide +kernel)

private theorem prime_4240729 : Nat.Prime 4240729 :=
  lucas_certificate 4240729 14 23 [2, 2, 2, 3, 3, 3, 29, 677]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_29, prime_677,
      trivial⟩
    (by decide +kernel)

private theorem prime_4598081 : Nat.Prime 4598081 :=
  lucas_certificate 4598081 3 23 [2, 2, 2, 2, 2, 2, 5, 14369]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_5, prime_14369, trivial⟩
    (by decide +kernel)

private theorem prime_4828997 : Nat.Prime 4828997 :=
  lucas_certificate 4828997 2 23 [2, 2, 1207249]
    ⟨Nat.prime_two, Nat.prime_two, prime_1207249, trivial⟩
    (by decide +kernel)

private theorem prime_5038801 : Nat.Prime 5038801 :=
  lucas_certificate 5038801 7 23 [2, 2, 2, 2, 3, 5, 5, 13, 17, 19]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_5,
      prime_13, prime_17, prime_19, trivial⟩
    (by decide +kernel)

private theorem prime_5438129 : Nat.Prime 5438129 :=
  lucas_certificate 5438129 3 23 [2, 2, 2, 2, 283, 1201]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_283, prime_1201, trivial⟩
    (by decide +kernel)

private theorem prime_5502961 : Nat.Prime 5502961 :=
  lucas_certificate 5502961 11 23 [2, 2, 2, 2, 3, 3, 5, 7643]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_5,
      prime_7643, trivial⟩
    (by decide +kernel)

private theorem prime_6072509 : Nat.Prime 6072509 :=
  lucas_certificate 6072509 2 23 [2, 2, 13, 13, 13, 691]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, prime_13, prime_13, prime_691, trivial⟩
    (by decide +kernel)

private theorem prime_6333337 : Nat.Prime 6333337 :=
  lucas_certificate 6333337 5 23 [2, 2, 2, 3, 3, 3, 109, 269]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_109,
      prime_269, trivial⟩
    (by decide +kernel)

private theorem prime_7063741 : Nat.Prime 7063741 :=
  lucas_certificate 7063741 6 23 [2, 2, 3, 3, 3, 5, 103, 127]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_5, prime_103, prime_127,
      trivial⟩
    (by decide +kernel)

private theorem prime_8116961 : Nat.Prime 8116961 :=
  lucas_certificate 8116961 3 23 [2, 2, 2, 2, 2, 5, 97, 523]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5,
      prime_97, prime_523, trivial⟩
    (by decide +kernel)

private theorem prime_8355713 : Nat.Prime 8355713 :=
  lucas_certificate 8355713 3 23 [2, 2, 2, 2, 2, 2, 2, 29, 2251]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, prime_29, prime_2251, trivial⟩
    (by decide +kernel)

private theorem prime_9196163 : Nat.Prime 9196163 :=
  lucas_certificate 9196163 2 24 [2, 4598081]
    ⟨Nat.prime_two, prime_4598081, trivial⟩
    (by decide +kernel)

private theorem prime_10655389 : Nat.Prime 10655389 :=
  lucas_certificate 10655389 7 24 [2, 2, 3, 3, 3, 3, 32887]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_32887, trivial⟩
    (by decide +kernel)

private theorem prime_10759031 : Nat.Prime 10759031 :=
  lucas_certificate 10759031 31 24 [2, 5, 43, 131, 191]
    ⟨Nat.prime_two, prime_5, prime_43, prime_131, prime_191, trivial⟩
    (by decide +kernel)

private theorem prime_10759033 : Nat.Prime 10759033 :=
  lucas_certificate 10759033 5 24 [2, 2, 2, 3, 3, 23, 73, 89]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_23, prime_73, prime_89,
      trivial⟩
    (by decide +kernel)

private theorem prime_10759037 : Nat.Prime 10759037 :=
  lucas_certificate 10759037 2 24 [2, 2, 877, 3067]
    ⟨Nat.prime_two, Nat.prime_two, prime_877, prime_3067, trivial⟩
    (by decide +kernel)

private theorem prime_10759039 : Nat.Prime 10759039 :=
  lucas_certificate 10759039 3 24 [2, 3, 1793173]
    ⟨Nat.prime_two, prime_3, prime_1793173, trivial⟩
    (by decide +kernel)

private theorem prime_11584519 : Nat.Prime 11584519 :=
  lucas_certificate 11584519 6 24 [2, 3, 11, 175523]
    ⟨Nat.prime_two, prime_3, prime_11, prime_175523, trivial⟩
    (by decide +kernel)

private theorem prime_12028409 : Nat.Prime 12028409 :=
  lucas_certificate 12028409 3 24 [2, 2, 2, 7, 347, 619]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_347, prime_619, trivial⟩
    (by decide +kernel)

private theorem prime_12145019 : Nat.Prime 12145019 :=
  lucas_certificate 12145019 2 24 [2, 6072509]
    ⟨Nat.prime_two, prime_6072509, trivial⟩
    (by decide +kernel)

private theorem prime_13375847 : Nat.Prime 13375847 :=
  lucas_certificate 13375847 5 24 [2, 11, 607993]
    ⟨Nat.prime_two, prime_11, prime_607993, trivial⟩
    (by decide +kernel)

private theorem prime_16553129 : Nat.Prime 16553129 :=
  lucas_certificate 16553129 3 24 [2, 2, 2, 2069141]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_2069141, trivial⟩
    (by decide +kernel)

private theorem prime_23481377 : Nat.Prime 23481377 :=
  lucas_certificate 23481377 3 25 [2, 2, 2, 2, 2, 733793]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_733793,
      trivial⟩
    (by decide +kernel)

private theorem prime_24290039 : Nat.Prime 24290039 :=
  lucas_certificate 24290039 7 25 [2, 12145019]
    ⟨Nat.prime_two, prime_12145019, trivial⟩
    (by decide +kernel)

private theorem prime_28973983 : Nat.Prime 28973983 :=
  lucas_certificate 28973983 3 25 [2, 3, 4828997]
    ⟨Nat.prime_two, prime_3, prime_4828997, trivial⟩
    (by decide +kernel)

private theorem prime_31001921 : Nat.Prime 31001921 :=
  lucas_certificate 31001921 3 25 [2, 2, 2, 2, 2, 2, 5, 19, 5099]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_5, prime_19, prime_5099, trivial⟩
    (by decide +kernel)

private theorem prime_32229341 : Nat.Prime 32229341 :=
  lucas_certificate 32229341 2 25 [2, 2, 5, 11, 13, 59, 191]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_11, prime_13, prime_59, prime_191, trivial⟩
    (by decide +kernel)

private theorem prime_32229343 : Nat.Prime 32229343 :=
  lucas_certificate 32229343 5 25 [2, 3, 3, 257, 6967]
    ⟨Nat.prime_two, prime_3, prime_3, prime_257, prime_6967, trivial⟩
    (by decide +kernel)

private theorem prime_32229347 : Nat.Prime 32229347 :=
  lucas_certificate 32229347 2 25 [2, 839, 19207]
    ⟨Nat.prime_two, prime_839, prime_19207, trivial⟩
    (by decide +kernel)

private theorem prime_32229349 : Nat.Prime 32229349 :=
  lucas_certificate 32229349 2 25 [2, 2, 3, 17, 23, 6869]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_17, prime_23, prime_6869, trivial⟩
    (by decide +kernel)

private theorem prime_41306851 : Nat.Prime 41306851 :=
  lucas_certificate 41306851 10 26 [2, 3, 3, 5, 5, 13, 23, 307]
    ⟨Nat.prime_two, prime_3, prime_3, prime_5, prime_5, prime_13, prime_23, prime_307, trivial⟩
    (by decide +kernel)

private theorem prime_57661847 : Nat.Prime 57661847 :=
  lucas_certificate 57661847 5 26 [2, 11, 19, 137947]
    ⟨Nat.prime_two, prime_11, prime_19, prime_137947, trivial⟩
    (by decide +kernel)

private theorem prime_70203139 : Nat.Prime 70203139 :=
  lucas_certificate 70203139 3 27 [2, 3, 19, 149, 4133]
    ⟨Nat.prime_two, prime_3, prime_19, prime_149, prime_4133, trivial⟩
    (by decide +kernel)

private theorem prime_72434959 : Nat.Prime 72434959 :=
  lucas_certificate 72434959 3 27 [2, 3, 23, 127, 4133]
    ⟨Nat.prime_two, prime_3, prime_23, prime_127, prime_4133, trivial⟩
    (by decide +kernel)

private theorem prime_96624761 : Nat.Prime 96624761 :=
  lucas_certificate 96624761 3 27 [2, 2, 2, 5, 37, 65287]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_37, prime_65287, trivial⟩
    (by decide +kernel)

private theorem prime_96624763 : Nat.Prime 96624763 :=
  lucas_certificate 96624763 2 27 [2, 3, 13, 47, 26357]
    ⟨Nat.prime_two, prime_3, prime_13, prime_47, prime_26357, trivial⟩
    (by decide +kernel)

private theorem prime_96624767 : Nat.Prime 96624767 :=
  lucas_certificate 96624767 5 27 [2, 7, 7, 19, 51893]
    ⟨Nat.prime_two, prime_7, prime_7, prime_19, prime_51893, trivial⟩
    (by decide +kernel)

private theorem prime_96624769 : Nat.Prime 96624769 :=
  lucas_certificate 96624769 11 27 [2, 2, 2, 2, 2, 2, 2, 3, 31, 8117]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, prime_3, prime_31, prime_8117, trivial⟩
    (by decide +kernel)

private theorem prime_151598621 : Nat.Prime 151598621 :=
  lucas_certificate 151598621 2 28 [2, 2, 5, 37, 349, 587]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_37, prime_349, prime_587, trivial⟩
    (by decide +kernel)

private theorem prime_156270019 : Nat.Prime 156270019 :=
  lucas_certificate 156270019 2 28 [2, 3, 17, 37, 47, 881]
    ⟨Nat.prime_two, prime_3, prime_17, prime_37, prime_47, prime_881, trivial⟩
    (by decide +kernel)

private theorem prime_168119387 : Nat.Prime 168119387 :=
  lucas_certificate 168119387 2 28 [2, 31, 443, 6121]
    ⟨Nat.prime_two, prime_31, prime_443, prime_6121, trivial⟩
    (by decide +kernel)

private theorem prime_170842153 : Nat.Prime 170842153 :=
  lucas_certificate 170842153 5 28 [2, 2, 2, 3, 13, 521, 1051]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_13, prime_521, prime_1051,
      trivial⟩
    (by decide +kernel)

private theorem prime_174512911 : Nat.Prime 174512911 :=
  lucas_certificate 174512911 12 28 [2, 3, 5, 11, 13, 19, 2141]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, prime_13, prime_19, prime_2141, trivial⟩
    (by decide +kernel)

private theorem prime_191797003 : Nat.Prime 191797003 :=
  lucas_certificate 191797003 3 28 [2, 3, 3, 10655389]
    ⟨Nat.prime_two, prime_3, prime_3, prime_10655389, trivial⟩
    (by decide +kernel)

private theorem prime_245545877 : Nat.Prime 245545877 :=
  lucas_certificate 245545877 2 28 [2, 2, 131, 468599]
    ⟨Nat.prime_two, Nat.prime_two, prime_131, prime_468599, trivial⟩
    (by decide +kernel)

private theorem prime_289739831 : Nat.Prime 289739831 :=
  lucas_certificate 289739831 29 29 [2, 5, 28973983]
    ⟨Nat.prime_two, prime_5, prime_28973983, trivial⟩
    (by decide +kernel)

private theorem prime_289739833 : Nat.Prime 289739833 :=
  lucas_certificate 289739833 5 29 [2, 2, 2, 3, 23, 127, 4133]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_23, prime_127, prime_4133,
      trivial⟩
    (by decide +kernel)

private theorem prime_289739837 : Nat.Prime 289739837 :=
  lucas_certificate 289739837 2 29 [2, 2, 72434959]
    ⟨Nat.prime_two, Nat.prime_two, prime_72434959, trivial⟩
    (by decide +kernel)

private theorem prime_289739839 : Nat.Prime 289739839 :=
  lucas_certificate 289739839 6 29 [2, 3, 4447, 10859]
    ⟨Nat.prime_two, prime_3, prime_4447, prime_10859, trivial⟩
    (by decide +kernel)

private theorem prime_399415361 : Nat.Prime 399415361 :=
  lucas_certificate 399415361 3 29 [2, 2, 2, 2, 2, 2, 5, 149, 8377]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_5, prime_149, prime_8377, trivial⟩
    (by decide +kernel)

private theorem prime_434497123 : Nat.Prime 434497123 :=
  lucas_certificate 434497123 2 29 [2, 3, 3, 3, 3, 3, 3, 59, 5051]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_59, prime_5051,
      trivial⟩
    (by decide +kernel)

private theorem prime_869017151 : Nat.Prime 869017151 :=
  lucas_certificate 869017151 7 30 [2, 5, 5, 37, 53, 8863]
    ⟨Nat.prime_two, prime_5, prime_5, prime_37, prime_53, prime_8863, trivial⟩
    (by decide +kernel)

private theorem prime_869017153 : Nat.Prime 869017153 :=
  lucas_certificate 869017153 5 30 [2, 2, 2, 2, 2, 2, 3, 17, 443, 601]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, prime_17, prime_443, prime_601, trivial⟩
    (by decide +kernel)

private theorem prime_869017157 : Nat.Prime 869017157 :=
  lucas_certificate 869017157 2 30 [2, 2, 7, 7, 283, 15667]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_7, prime_283, prime_15667, trivial⟩
    (by decide +kernel)

private theorem prime_869017159 : Nat.Prime 869017159 :=
  lucas_certificate 869017159 3 30 [2, 3, 3, 139, 347329]
    ⟨Nat.prime_two, prime_3, prime_3, prime_139, prime_347329, trivial⟩
    (by decide +kernel)

private theorem prime_1370509841 : Nat.Prime 1370509841 :=
  lucas_certificate 1370509841 3 31 [2, 2, 2, 2, 5, 7, 29, 84391]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_7, prime_29,
      prime_84391, trivial⟩
    (by decide +kernel)

private theorem prime_1955236841 : Nat.Prime 1955236841 :=
  lucas_certificate 1955236841 6 31 [2, 2, 2, 5, 29, 1685549]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_29, prime_1685549, trivial⟩
    (by decide +kernel)

private theorem prime_2606982731 : Nat.Prime 2606982731 :=
  lucas_certificate 2606982731 2 32 [2, 5, 11, 67, 277, 1277]
    ⟨Nat.prime_two, prime_5, prime_11, prime_67, prime_277, prime_1277, trivial⟩
    (by decide +kernel)

private theorem prime_2606982733 : Nat.Prime 2606982733 :=
  lucas_certificate 2606982733 2 32 [2, 2, 3, 3, 3, 3, 3, 3, 3, 59, 5051]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3,
      prime_59, prime_5051, trivial⟩
    (by decide +kernel)

private theorem prime_2606982737 : Nat.Prime 2606982737 :=
  lucas_certificate 2606982737 3 32 [2, 2, 2, 2, 103, 293, 5399]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_103, prime_293,
      prime_5399, trivial⟩
    (by decide +kernel)

private theorem prime_2606982739 : Nat.Prime 2606982739 :=
  lucas_certificate 2606982739 10 32 [2, 3, 434497123]
    ⟨Nat.prime_two, prime_3, prime_434497123, trivial⟩
    (by decide +kernel)

private theorem prime_2985800641 : Nat.Prime 2985800641 :=
  lucas_certificate 2985800641 11 32 [2, 2, 2, 2, 2, 2, 3, 5, 541, 5749]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, prime_5, prime_541, prime_5749, trivial⟩
    (by decide +kernel)

private theorem prime_3031636681 : Nat.Prime 3031636681 :=
  lucas_certificate 3031636681 7 32 [2, 2, 2, 3, 3, 3, 5, 2807071]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_5,
      prime_2807071, trivial⟩
    (by decide +kernel)

private theorem prime_3910473683 : Nat.Prime 3910473683 :=
  lucas_certificate 3910473683 2 32 [2, 1955236841]
    ⟨Nat.prime_two, prime_1955236841, trivial⟩
    (by decide +kernel)

private theorem prime_6342803171 : Nat.Prime 6342803171 :=
  lucas_certificate 6342803171 2 33 [2, 5, 11, 57661847]
    ⟨Nat.prime_two, prime_5, prime_11, prime_57661847, trivial⟩
    (by decide +kernel)

private theorem prime_6451057889 : Nat.Prime 6451057889 :=
  lucas_certificate 6451057889 3 33 [2, 2, 2, 2, 2, 11, 11, 29, 73, 787]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_11,
      prime_11, prime_29, prime_73, prime_787, trivial⟩
    (by decide +kernel)

private theorem prime_6965683253 : Nat.Prime 6965683253 :=
  lucas_certificate 6965683253 2 33 [2, 2, 11, 19, 59, 141223]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_19, prime_59, prime_141223, trivial⟩
    (by decide +kernel)

private theorem prime_7410072869 : Nat.Prime 7410072869 :=
  lucas_certificate 7410072869 2 33 [2, 2, 11, 43, 3916529]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_43, prime_3916529, trivial⟩
    (by decide +kernel)

private theorem prime_7820947361 : Nat.Prime 7820947361 :=
  lucas_certificate 7820947361 3 33 [2, 2, 2, 2, 2, 5, 29, 1685549]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5,
      prime_29, prime_1685549, trivial⟩
    (by decide +kernel)

private theorem prime_7820947363 : Nat.Prime 7820947363 :=
  lucas_certificate 7820947363 5 33 [2, 3, 107, 1889, 6449]
    ⟨Nat.prime_two, prime_3, prime_107, prime_1889, prime_6449, trivial⟩
    (by decide +kernel)

private theorem prime_7820947367 : Nat.Prime 7820947367 :=
  lucas_certificate 7820947367 5 33 [2, 3910473683]
    ⟨Nat.prime_two, prime_3910473683, trivial⟩
    (by decide +kernel)

private theorem prime_7820947369 : Nat.Prime 7820947369 :=
  lucas_certificate 7820947369 17 33 [2, 2, 2, 3, 3, 13, 8355713]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_13, prime_8355713,
      trivial⟩
    (by decide +kernel)

private theorem prime_8839651573 : Nat.Prime 8839651573 :=
  lucas_certificate 8839651573 2 34 [2, 2, 3, 3, 245545877]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_245545877, trivial⟩
    (by decide +kernel)

private theorem prime_9898126781 : Nat.Prime 9898126781 :=
  lucas_certificate 9898126781 2 34 [2, 2, 5, 37, 13375847]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_37, prime_13375847, trivial⟩
    (by decide +kernel)

private theorem prime_11731161173 : Nat.Prime 11731161173 :=
  lucas_certificate 11731161173 2 34 [2, 2, 191, 2477, 6199]
    ⟨Nat.prime_two, Nat.prime_two, prime_191, prime_2477, prime_6199, trivial⟩
    (by decide +kernel)

private theorem prime_19165610119 : Nat.Prime 19165610119 :=
  lucas_certificate 19165610119 3 35 [2, 3, 19, 168119387]
    ⟨Nat.prime_two, prime_3, prime_19, prime_168119387, trivial⟩
    (by decide +kernel)

private theorem prime_22100072567 : Nat.Prime 22100072567 :=
  lucas_certificate 22100072567 5 35 [2, 11, 13, 19, 79, 51481]
    ⟨Nat.prime_two, prime_11, prime_13, prime_19, prime_79, prime_51481, trivial⟩
    (by decide +kernel)

private theorem prime_23462498951 : Nat.Prime 23462498951 :=
  lucas_certificate 23462498951 11 35 [2, 5, 5, 11, 11, 23, 23, 7331]
    ⟨Nat.prime_two, prime_5, prime_5, prime_11, prime_11, prime_23, prime_23, prime_7331,
      trivial⟩
    (by decide +kernel)

private theorem prime_23462498953 : Nat.Prime 23462498953 :=
  lucas_certificate 23462498953 5 35 [2, 2, 2, 3, 3, 29, 41, 274069]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_29, prime_41,
      prime_274069, trivial⟩
    (by decide +kernel)

private theorem prime_23462498957 : Nat.Prime 23462498957 :=
  lucas_certificate 23462498957 2 35 [2, 2, 13, 103, 109, 40189]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, prime_103, prime_109, prime_40189, trivial⟩
    (by decide +kernel)

private theorem prime_23462498959 : Nat.Prime 23462498959 :=
  lucas_certificate 23462498959 6 35 [2, 3, 9883, 395671]
    ⟨Nat.prime_two, prime_3, prime_9883, prime_395671, trivial⟩
    (by decide +kernel)

private theorem prime_23644530001 : Nat.Prime 23644530001 :=
  lucas_certificate 23644530001 19 35 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 7, 13, 2887]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_5,
      prime_5, prime_5, prime_5, prime_7, prime_13, prime_2887, trivial⟩
    (by decide +kernel)

private theorem prime_26282952011 : Nat.Prime 26282952011 :=
  lucas_certificate 26282952011 2 35 [2, 5, 7, 29, 41, 457, 691]
    ⟨Nat.prime_two, prime_5, prime_7, prime_29, prime_41, prime_457, prime_691, trivial⟩
    (by decide +kernel)

private theorem prime_47929843321 : Nat.Prime 47929843321 :=
  lucas_certificate 47929843321 17 36 [2, 2, 2, 3, 5, 399415361]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_399415361, trivial⟩
    (by decide +kernel)

private theorem prime_48872676403 : Nat.Prime 48872676403 :=
  lucas_certificate 48872676403 2 36 [2, 3, 3, 3, 11, 23, 37, 109, 887]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_11, prime_23, prime_37, prime_109,
      prime_887, trivial⟩
    (by decide +kernel)

private theorem prime_51608463113 : Nat.Prime 51608463113 :=
  lucas_certificate 51608463113 3 36 [2, 2, 2, 6451057889]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_6451057889, trivial⟩
    (by decide +kernel)

private theorem prime_70386967031 : Nat.Prime 70386967031 :=
  lucas_certificate 70386967031 17 37 [2, 5, 43, 1453, 112657]
    ⟨Nat.prime_two, prime_5, prime_43, prime_1453, prime_112657, trivial⟩
    (by decide +kernel)

private theorem prime_70386967033 : Nat.Prime 70386967033 :=
  lucas_certificate 70386967033 5 37 [2, 2, 2, 3, 191, 2477, 6199]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_191, prime_2477, prime_6199,
      trivial⟩
    (by decide +kernel)

private theorem prime_70386967037 : Nat.Prime 70386967037 :=
  lucas_certificate 70386967037 2 37 [2, 2, 103, 170842153]
    ⟨Nat.prime_two, Nat.prime_two, prime_103, prime_170842153, trivial⟩
    (by decide +kernel)

private theorem prime_70386967039 : Nat.Prime 70386967039 :=
  lucas_certificate 70386967039 3 37 [2, 3, 11731161173]
    ⟨Nat.prime_two, prime_3, prime_11731161173, trivial⟩
    (by decide +kernel)

private theorem prime_73419232331 : Nat.Prime 73419232331 :=
  lucas_certificate 73419232331 2 37 [2, 5, 599, 827, 14821]
    ⟨Nat.prime_two, prime_5, prime_599, prime_827, prime_14821, trivial⟩
    (by decide +kernel)

private theorem prime_211160622311 : Nat.Prime 211160622311 :=
  lucas_certificate 211160622311 7 38 [2, 5, 11, 11, 174512911]
    ⟨Nat.prime_two, prime_5, prime_11, prime_11, prime_174512911, trivial⟩
    (by decide +kernel)

private theorem prime_211160622313 : Nat.Prime 211160622313 :=
  lucas_certificate 211160622313 10 38 [2, 2, 2, 3, 3, 71, 41306851]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_71, prime_41306851,
      trivial⟩
    (by decide +kernel)

private theorem prime_211160622317 : Nat.Prime 211160622317 :=
  lucas_certificate 211160622317 2 38 [2, 2, 7, 19, 6221, 63803]
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_19, prime_6221, prime_63803, trivial⟩
    (by decide +kernel)

private theorem prime_211160622319 : Nat.Prime 211160622319 :=
  lucas_certificate 211160622319 6 38 [2, 3, 31, 89, 1933, 6599]
    ⟨Nat.prime_two, prime_3, prime_31, prime_89, prime_1933, prime_6599, trivial⟩
    (by decide +kernel)

private theorem prime_221776864957 : Nat.Prime 221776864957 :=
  lucas_certificate 221776864957 11 38 [2, 2, 3, 3, 4049, 1521479]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_4049, prime_1521479, trivial⟩
    (by decide +kernel)

private theorem prime_223060269689 : Nat.Prime 223060269689 :=
  lucas_certificate 223060269689 3 38 [2, 2, 2, 70223, 397057]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_70223, prime_397057, trivial⟩
    (by decide +kernel)

private theorem prime_237555027167 : Nat.Prime 237555027167 :=
  lucas_certificate 237555027167 5 38 [2, 23, 67391, 76631]
    ⟨Nat.prime_two, prime_23, prime_67391, prime_76631, trivial⟩
    (by decide +kernel)

private theorem prime_259539323783 : Nat.Prime 259539323783 :=
  lucas_certificate 259539323783 5 38 [2, 17, 4283, 1782281]
    ⟨Nat.prime_two, prime_17, prime_4283, prime_1782281, trivial⟩
    (by decide +kernel)

private theorem prime_271225706711 : Nat.Prime 271225706711 :=
  lucas_certificate 271225706711 7 38 [2, 5, 7, 1741, 2225533]
    ⟨Nat.prime_two, prime_5, prime_7, prime_1741, prime_2225533, trivial⟩
    (by decide +kernel)

private theorem prime_316740056993 : Nat.Prime 316740056993 :=
  lucas_certificate 316740056993 3 39 [2, 2, 2, 2, 2, 9898126781]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_9898126781,
      trivial⟩
    (by decide +kernel)

private theorem prime_402828269527 : Nat.Prime 402828269527 :=
  lucas_certificate 402828269527 3 39 [2, 3, 3, 3, 97, 127, 605551]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_97, prime_127, prime_605551, trivial⟩
    (by decide +kernel)

private theorem prime_586472116837 : Nat.Prime 586472116837 :=
  lucas_certificate 586472116837 2 40 [2, 2, 3, 48872676403]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_48872676403, trivial⟩
    (by decide +kernel)

private theorem prime_633480588701 : Nat.Prime 633480588701 :=
  lucas_certificate 633480588701 2 40 [2, 2, 5, 5, 31, 6521, 31337]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_31, prime_6521, prime_31337, trivial⟩
    (by decide +kernel)

private theorem prime_633480588703 : Nat.Prime 633480588703 :=
  lucas_certificate 633480588703 3 40 [2, 3, 3, 3, 13, 43, 839, 25013]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_13, prime_43, prime_839, prime_25013,
      trivial⟩
    (by decide +kernel)

private theorem prime_633480588707 : Nat.Prime 633480588707 :=
  lucas_certificate 633480588707 2 40 [2, 7, 41, 47, 23481377]
    ⟨Nat.prime_two, prime_7, prime_41, prime_47, prime_23481377, trivial⟩
    (by decide +kernel)

private theorem prime_633480588709 : Nat.Prime 633480588709 :=
  lucas_certificate 633480588709 2 40 [2, 2, 3, 11, 271, 2293, 7723]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_271, prime_2293, prime_7723, trivial⟩
    (by decide +kernel)

private theorem prime_675156393001 : Nat.Prime 675156393001 :=
  lucas_certificate 675156393001 7 40 [2, 2, 2, 3, 3, 5, 5, 5, 19, 3948283]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_5, prime_5, prime_5,
      prime_19, prime_3948283, trivial⟩
    (by decide +kernel)

private theorem prime_704256169831 : Nat.Prime 704256169831 :=
  lucas_certificate 704256169831 3 40 [2, 3, 5, 9931, 2363831]
    ⟨Nat.prime_two, prime_3, prime_5, prime_9931, prime_2363831, trivial⟩
    (by decide +kernel)

private theorem prime_950220156427 : Nat.Prime 950220156427 :=
  lucas_certificate 950220156427 3 40 [2, 3, 109, 179, 8116961]
    ⟨Nat.prime_two, prime_3, prime_109, prime_179, prime_8116961, trivial⟩
    (by decide +kernel)

private theorem prime_1900440341951 : Nat.Prime 1900440341951 :=
  lucas_certificate 1900440341951 7 41 [2, 5, 5, 17, 193, 11584519]
    ⟨Nat.prime_two, prime_5, prime_5, prime_17, prime_193, prime_11584519, trivial⟩
    (by decide +kernel)

private theorem prime_1900440341953 : Nat.Prime 1900440341953 :=
  lucas_certificate 1900440341953 7 41 [2, 2, 2, 2, 2, 2, 3, 9898126781]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, prime_9898126781, trivial⟩
    (by decide +kernel)

private theorem prime_1900440341957 : Nat.Prime 1900440341957 :=
  lucas_certificate 1900440341957 2 41 [2, 2, 13, 13, 1063, 2644687]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, prime_13, prime_1063, prime_2644687, trivial⟩
    (by decide +kernel)

private theorem prime_1900440341959 : Nat.Prime 1900440341959 :=
  lucas_certificate 1900440341959 3 41 [2, 3, 316740056993]
    ⟨Nat.prime_two, prime_3, prime_316740056993, trivial⟩
    (by decide +kernel)

private theorem prime_2137995237787 : Nat.Prime 2137995237787 :=
  lucas_certificate 2137995237787 3 41 [2, 3, 56263, 6333337]
    ⟨Nat.prime_two, prime_3, prime_56263, prime_6333337, trivial⟩
    (by decide +kernel)

private theorem prime_2217768649571 : Nat.Prime 2217768649571 :=
  lucas_certificate 2217768649571 2 42 [2, 5, 221776864957]
    ⟨Nat.prime_two, prime_5, prime_221776864957, trivial⟩
    (by decide +kernel)

private theorem prime_2660214832747 : Nat.Prime 2660214832747 :=
  lucas_certificate 2660214832747 3 42 [2, 3, 87991, 5038801]
    ⟨Nat.prime_two, prime_3, prime_87991, prime_5038801, trivial⟩
    (by decide +kernel)

private theorem prime_3303281928719 : Nat.Prime 3303281928719 :=
  lucas_certificate 3303281928719 11 42 [2, 67, 5813, 4240729]
    ⟨Nat.prime_two, prime_67, prime_5813, prime_4240729, trivial⟩
    (by decide +kernel)

private theorem prime_5367280163753 : Nat.Prime 5367280163753 :=
  lucas_certificate 5367280163753 3 43 [2, 2, 2, 13, 51608463113]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_13, prime_51608463113, trivial⟩
    (by decide +kernel)

private theorem prime_5701320938561 : Nat.Prime 5701320938561 :=
  lucas_certificate 5701320938561 3 43 [2, 2, 2, 2, 2, 2, 5, 13, 1370509841]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_5, prime_13, prime_1370509841, trivial⟩
    (by decide +kernel)

private theorem prime_5701320938563 : Nat.Prime 5701320938563 :=
  lucas_certificate 5701320938563 2 43 [2, 3, 950220156427]
    ⟨Nat.prime_two, prime_3, prime_950220156427, trivial⟩
    (by decide +kernel)

private theorem prime_5701320938567 : Nat.Prime 5701320938567 :=
  lucas_certificate 5701320938567 5 43 [2, 11, 751, 2671, 129193]
    ⟨Nat.prime_two, prime_11, prime_751, prime_2671, prime_129193, trivial⟩
    (by decide +kernel)

private theorem prime_5701320938569 : Nat.Prime 5701320938569 :=
  lucas_certificate 5701320938569 23 43 [2, 2, 2, 3, 1567, 151598621]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_1567, prime_151598621, trivial⟩
    (by decide +kernel)

private theorem prime_9309964486721 : Nat.Prime 9309964486721 :=
  lucas_certificate 9309964486721 3 44 [2, 2, 2, 2, 2, 2, 5, 19, 23, 1097, 60689]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_5, prime_19, prime_23, prime_1097, prime_60689, trivial⟩
    (by decide +kernel)

private theorem prime_9620978591011 : Nat.Prime 9620978591011 :=
  lucas_certificate 9620978591011 3 44 [2, 3, 5, 313, 773, 1325483]
    ⟨Nat.prime_two, prime_3, prime_5, prime_313, prime_773, prime_1325483, trivial⟩
    (by decide +kernel)

private theorem prime_12827971454681 : Nat.Prime 12827971454681 :=
  lucas_certificate 12827971454681 3 44 [2, 2, 2, 5, 313, 773, 1325483]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_313, prime_773, prime_1325483,
      trivial⟩
    (by decide +kernel)

private theorem prime_13338596410001 : Nat.Prime 13338596410001 :=
  lucas_certificate 13338596410001 6 44 [2, 2, 2, 2, 5, 5, 5, 5, 19, 70203139]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_5,
      prime_5, prime_19, prime_70203139, trivial⟩
    (by decide +kernel)

private theorem prime_17103962196611 : Nat.Prime 17103962196611 :=
  lucas_certificate 17103962196611 2 44 [2, 5, 17, 79, 197, 389, 16619]
    ⟨Nat.prime_two, prime_5, prime_17, prime_79, prime_197, prime_389, prime_16619, trivial⟩
    (by decide +kernel)

private theorem prime_17103962196613 : Nat.Prime 17103962196613 :=
  lucas_certificate 17103962196613 2 44 [2, 2, 3, 3, 3, 103, 6917, 222289]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_103, prime_6917,
      prime_222289, trivial⟩
    (by decide +kernel)

private theorem prime_17103962196617 : Nat.Prime 17103962196617 :=
  lucas_certificate 17103962196617 3 44 [2, 2, 2, 19, 43, 257, 1021, 9973]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_19, prime_43, prime_257, prime_1021,
      prime_9973, trivial⟩
    (by decide +kernel)

private theorem prime_17103962196619 : Nat.Prime 17103962196619 :=
  lucas_certificate 17103962196619 7 44 [2, 3, 11, 47093, 5502961]
    ⟨Nat.prime_two, prime_3, prime_11, prime_47093, prime_5502961, trivial⟩
    (by decide +kernel)

private theorem prime_51311885868071 : Nat.Prime 51311885868071 :=
  lucas_certificate 51311885868071 17 46 [2, 5, 239, 1297, 16553129]
    ⟨Nat.prime_two, prime_5, prime_239, prime_1297, prime_16553129, trivial⟩
    (by decide +kernel)

private theorem prime_51311885868073 : Nat.Prime 51311885868073 :=
  lucas_certificate 51311885868073 5 46 [2, 2, 2, 3, 3, 3, 237555027167]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_237555027167,
      trivial⟩
    (by decide +kernel)

private theorem prime_51311885868077 : Nat.Prime 51311885868077 :=
  lucas_certificate 51311885868077 2 46 [2, 2, 19, 675156393001]
    ⟨Nat.prime_two, Nat.prime_two, prime_19, prime_675156393001, trivial⟩
    (by decide +kernel)

private theorem prime_51311885868079 : Nat.Prime 51311885868079 :=
  lucas_certificate 51311885868079 3 46 [2, 3, 11, 17, 4973, 9196163]
    ⟨Nat.prime_two, prime_3, prime_11, prime_17, prime_4973, prime_9196163, trivial⟩
    (by decide +kernel)

private theorem prime_115451742644429 : Nat.Prime 115451742644429 :=
  lucas_certificate 115451742644429 2 47 [2, 2, 17, 53, 1061, 4201, 7187]
    ⟨Nat.prime_two, Nat.prime_two, prime_17, prime_53, prime_1061, prime_4201, prime_7187,
      trivial⟩
    (by decide +kernel)

private theorem prime_153935657456171 : Nat.Prime 153935657456171 :=
  lucas_certificate 153935657456171 2 48 [2, 5, 109, 19993, 7063741]
    ⟨Nat.prime_two, prime_5, prime_109, prime_19993, prime_7063741, trivial⟩
    (by decide +kernel)

private theorem prime_153935657456173 : Nat.Prime 153935657456173 :=
  lucas_certificate 153935657456173 2 48 [2, 2, 3, 12827971454681]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_12827971454681, trivial⟩
    (by decide +kernel)

private theorem prime_153935657456177 : Nat.Prime 153935657456177 :=
  lucas_certificate 153935657456177 3 48 [2, 2, 2, 2, 9620978591011]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_9620978591011, trivial⟩
    (by decide +kernel)

private theorem prime_153935657456179 : Nat.Prime 153935657456179 :=
  lucas_certificate 153935657456179 2 48 [2, 3, 13, 73, 173, 156270019]
    ⟨Nat.prime_two, prime_3, prime_13, prime_73, prime_173, prime_156270019, trivial⟩
    (by decide +kernel)

private theorem prime_461806971361991 : Nat.Prime 461806971361991 :=
  lucas_certificate 461806971361991 13 49 [2, 5, 17, 37, 73419232331]
    ⟨Nat.prime_two, prime_5, prime_17, prime_37, prime_73419232331, trivial⟩
    (by decide +kernel)

private theorem prime_461806971361993 : Nat.Prime 461806971361993 :=
  lucas_certificate 461806971361993 7 49 [2, 2, 2, 3, 3, 3, 2137995237787]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_2137995237787,
      trivial⟩
    (by decide +kernel)

private theorem prime_461806971361997 : Nat.Prime 461806971361997 :=
  lucas_certificate 461806971361997 2 49 [2, 2, 13, 19, 15077, 31001921]
    ⟨Nat.prime_two, Nat.prime_two, prime_13, prime_19, prime_15077, prime_31001921, trivial⟩
    (by decide +kernel)

private theorem prime_461806971361999 : Nat.Prime 461806971361999 :=
  lucas_certificate 461806971361999 3 49 [2, 3, 1279, 5003, 12028409]
    ⟨Nat.prime_two, prime_3, prime_1279, prime_5003, prime_12028409, trivial⟩
    (by decide +kernel)

private theorem prime_692710455866573 : Nat.Prime 692710455866573 :=
  lucas_certificate 692710455866573 2 50 [2, 2, 11, 13, 137, 8839651573]
    ⟨Nat.prime_two, Nat.prime_two, prime_11, prime_13, prime_137, prime_8839651573, trivial⟩
    (by decide +kernel)

private theorem prime_755464310733007 : Nat.Prime 755464310733007 :=
  lucas_certificate 755464310733007 3 50 [2, 3, 3, 3, 7, 41, 37871, 1287157]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_7, prime_41, prime_37871, prime_1287157,
      trivial⟩
    (by decide +kernel)

private theorem prime_1385420911733141 : Nat.Prime 1385420911733141 :=
  lucas_certificate 1385420911733141 2 51 [2, 2, 5, 37, 2371, 8191, 96401]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_37, prime_2371, prime_8191, prime_96401,
      trivial⟩
    (by decide +kernel)

private theorem prime_1385420911733143 : Nat.Prime 1385420911733143 :=
  lucas_certificate 1385420911733143 3 51 [2, 3, 3, 3, 19, 31, 283, 1439, 106961]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_19, prime_31, prime_283, prime_1439,
      prime_106961, trivial⟩
    (by decide +kernel)

private theorem prime_1385420911733147 : Nat.Prime 1385420911733147 :=
  lucas_certificate 1385420911733147 2 51 [2, 692710455866573]
    ⟨Nat.prime_two, prime_692710455866573, trivial⟩
    (by decide +kernel)

private theorem prime_1385420911733149 : Nat.Prime 1385420911733149 :=
  lucas_certificate 1385420911733149 2 51 [2, 2, 3, 115451742644429]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_115451742644429, trivial⟩
    (by decide +kernel)

private theorem prime_1561812128309891 : Nat.Prime 1561812128309891 :=
  lucas_certificate 1561812128309891 2 51 [2, 5, 37, 191, 22100072567]
    ⟨Nat.prime_two, prime_5, prime_37, prime_191, prime_22100072567, trivial⟩
    (by decide +kernel)

private theorem prime_1707956893416679 : Nat.Prime 1707956893416679 :=
  lucas_certificate 1707956893416679 3 51 [2, 3, 19, 419, 743, 751, 64081]
    ⟨Nat.prime_two, prime_3, prime_19, prime_419, prime_743, prime_751, prime_64081, trivial⟩
    (by decide +kernel)

private theorem prime_2078131364819683 : Nat.Prime 2078131364819683 :=
  lucas_certificate 2078131364819683 2 51 [2, 3, 1277, 271225706711]
    ⟨Nat.prime_two, prime_3, prime_1277, prime_271225706711, trivial⟩
    (by decide +kernel)

private theorem prime_2078131365530483 : Nat.Prime 2078131365530483 :=
  lucas_certificate 2078131365530483 2 51 [2, 71, 89, 1709, 4231, 22741]
    ⟨Nat.prime_two, prime_71, prime_89, prime_1709, prime_4231, prime_22741, trivial⟩
    (by decide +kernel)

private theorem prime_3021857242932029 : Nat.Prime 3021857242932029 :=
  lucas_certificate 3021857242932029 2 52 [2, 2, 755464310733007]
    ⟨Nat.prime_two, Nat.prime_two, prime_755464310733007, trivial⟩
    (by decide +kernel)

private theorem prime_4156262731060961 : Nat.Prime 4156262731060961 :=
  lucas_certificate 4156262731060961 6 52 [2, 2, 2, 2, 2, 5, 13, 19, 23, 211, 379, 57179]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5,
      prime_13, prime_19, prime_23, prime_211, prime_379, prime_57179, trivial⟩
    (by decide +kernel)

private theorem prime_4156262731060963 : Nat.Prime 4156262731060963 :=
  lucas_certificate 4156262731060963 2 52 [2, 3, 17, 157, 259539323783]
    ⟨Nat.prime_two, prime_3, prime_17, prime_157, prime_259539323783, trivial⟩
    (by decide +kernel)

private theorem prime_4156262731060967 : Nat.Prime 4156262731060967 :=
  lucas_certificate 4156262731060967 5 52 [2, 2078131365530483]
    ⟨Nat.prime_two, prime_2078131365530483, trivial⟩
    (by decide +kernel)

private theorem prime_4156262731060969 : Nat.Prime 4156262731060969 :=
  lucas_certificate 4156262731060969 31 52 [2, 2, 2, 3, 11, 83, 93047, 2038537]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_83, prime_93047,
      prime_2038537, trivial⟩
    (by decide +kernel)

private theorem prime_6043714485864059 : Nat.Prime 6043714485864059 :=
  lucas_certificate 6043714485864059 2 53 [2, 3021857242932029]
    ⟨Nat.prime_two, prime_3021857242932029, trivial⟩
    (by decide +kernel)

private theorem prime_6234394093468993 : Nat.Prime 6234394093468993 :=
  lucas_certificate 6234394093468993 5 53 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 53, 83, 673, 36929]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      prime_3, prime_3, prime_3, prime_3, prime_11, prime_53, prime_83, prime_673, prime_36929,
      trivial⟩
    (by decide +kernel)

private theorem prime_12468788188918091 : Nat.Prime 12468788188918091 :=
  lucas_certificate 12468788188918091 2 54 [2, 5, 59, 6971, 3031636681]
    ⟨Nat.prime_two, prime_5, prime_59, prime_6971, prime_3031636681, trivial⟩
    (by decide +kernel)

private theorem prime_12468788188918093 : Nat.Prime 12468788188918093 :=
  lucas_certificate 12468788188918093 2 54 [2, 2, 3, 3, 1277, 271225706711]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_1277, prime_271225706711, trivial⟩
    (by decide +kernel)

private theorem prime_12468788188918097 : Nat.Prime 12468788188918097 :=
  lucas_certificate 12468788188918097 3 54 [2, 2, 2, 2, 7, 17, 149, 149, 3037, 97127]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_17, prime_149,
      prime_149, prime_3037, prime_97127, trivial⟩
    (by decide +kernel)

private theorem prime_12468788188918099 : Nat.Prime 12468788188918099 :=
  lucas_certificate 12468788188918099 2 54 [2, 3, 2078131364819683]
    ⟨Nat.prime_two, prime_3, prime_2078131364819683, trivial⟩
    (by decide +kernel)

private theorem prime_28405458083600317 : Nat.Prime 28405458083600317 :=
  lucas_certificate 28405458083600317 6 55 [2, 2, 3, 3, 3, 10007, 26282952011]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_10007, prime_26282952011,
      trivial⟩
    (by decide +kernel)

private theorem prime_37406364560813951 : Nat.Prime 37406364560813951 :=
  lucas_certificate 37406364560813951 17 56 [2, 5, 5, 13, 43, 211, 6342803171]
    ⟨Nat.prime_two, prime_5, prime_5, prime_13, prime_43, prime_211, prime_6342803171, trivial⟩
    (by decide +kernel)

private theorem prime_37406364560813953 : Nat.Prime 37406364560813953 :=
  lucas_certificate 37406364560813953 5 56 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 11, 53, 83, 673, 36929]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_3, prime_11, prime_53, prime_83,
      prime_673, prime_36929, trivial⟩
    (by decide +kernel)

private theorem prime_37406364560813957 : Nat.Prime 37406364560813957 :=
  lucas_certificate 37406364560813957 2 56 [2, 2, 19, 149, 3303281928719]
    ⟨Nat.prime_two, Nat.prime_two, prime_19, prime_149, prime_3303281928719, trivial⟩
    (by decide +kernel)

private theorem prime_37406364560813959 : Nat.Prime 37406364560813959 :=
  lucas_certificate 37406364560813959 6 56 [2, 3, 6234394093468993]
    ⟨Nat.prime_two, prime_3, prime_6234394093468993, trivial⟩
    (by decide +kernel)

private theorem prime_112219093668292601 : Nat.Prime 112219093668292601 :=
  lucas_certificate 112219093668292601 3 57 [2, 2, 2, 5, 5, 11, 23, 2217768649571]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_11, prime_23,
      prime_2217768649571, trivial⟩
    (by decide +kernel)

private theorem prime_112219093668292603 : Nat.Prime 112219093668292603 :=
  lucas_certificate 112219093668292603 2 57 [2, 3, 31891, 586472116837]
    ⟨Nat.prime_two, prime_3, prime_31891, prime_586472116837, trivial⟩
    (by decide +kernel)

private theorem prime_112219093668292607 : Nat.Prime 112219093668292607 :=
  lucas_certificate 112219093668292607 5 57 [2, 19, 7331, 402828269527]
    ⟨Nat.prime_two, prime_19, prime_7331, prime_402828269527, trivial⟩
    (by decide +kernel)

private theorem prime_112219093668292609 : Nat.Prime 112219093668292609 :=
  lucas_certificate 112219093668292609 13 57 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 953, 19165610119]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3,
      prime_953, prime_19165610119, trivial⟩
    (by decide +kernel)

private theorem prime_336657280997323001 : Nat.Prime 336657280997323001 :=
  lucas_certificate 336657280997323001 6 59 [2, 2, 2, 5, 5, 5, 11, 13, 19, 43, 3803, 757711]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_5, prime_11, prime_13,
      prime_19, prime_43, prime_3803, prime_757711, trivial⟩
    (by decide +kernel)

private theorem prime_336657280997323003 : Nat.Prime 336657280997323003 :=
  lucas_certificate 336657280997323003 2 59 [2, 3, 1459, 5521, 6965683253]
    ⟨Nat.prime_two, prime_3, prime_1459, prime_5521, prime_6965683253, trivial⟩
    (by decide +kernel)

private theorem prime_336657280997323007 : Nat.Prime 336657280997323007 :=
  lucas_certificate 336657280997323007 7 59 [2, 7, 31, 61, 4259, 2985800641]
    ⟨Nat.prime_two, prime_7, prime_31, prime_61, prime_4259, prime_2985800641, trivial⟩
    (by decide +kernel)

private theorem prime_336657280997323009 : Nat.Prime 336657280997323009 :=
  lucas_certificate 336657280997323009 7 59 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 107, 311, 54623, 80387]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two,
      Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_107, prime_311, prime_54623,
      prime_80387, trivial⟩
    (by decide +kernel)

private theorem prime_454487329337605073 : Nat.Prime 454487329337605073 :=
  lucas_certificate 454487329337605073 3 59 [2, 2, 2, 2, 28405458083600317]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_28405458083600317,
      trivial⟩
    (by decide +kernel)

private theorem prime_1009971842977314821 : Nat.Prime 1009971842977314821 :=
  lucas_certificate 1009971842977314821 2 60 [2, 2, 5, 53, 59, 683, 23644530001]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_53, prime_59, prime_683, prime_23644530001,
      trivial⟩
    (by decide +kernel)

private theorem prime_1009971842977314823 : Nat.Prime 1009971842977314823 :=
  lucas_certificate 1009971842977314823 5 60 [2, 3, 11, 31, 2213, 223060269689]
    ⟨Nat.prime_two, prime_3, prime_11, prime_31, prime_2213, prime_223060269689, trivial⟩
    (by decide +kernel)

private theorem prime_1009971842977314827 : Nat.Prime 1009971842977314827 :=
  lucas_certificate 1009971842977314827 2 60 [2, 7, 149, 223, 293, 7410072869]
    ⟨Nat.prime_two, prime_7, prime_149, prime_223, prime_293, prime_7410072869, trivial⟩
    (by decide +kernel)

private theorem prime_1009971842977314829 : Nat.Prime 1009971842977314829 :=
  lucas_certificate 1009971842977314829 6 60 [2, 2, 3, 3, 3, 13, 17, 191, 40739, 5438129]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_13, prime_17, prime_191,
      prime_40739, prime_5438129, trivial⟩
    (by decide +kernel)

private theorem prime_3029915528921188541 : Nat.Prime 3029915528921188541 :=
  lucas_certificate 3029915528921188541 3 62 [2, 2, 5, 97, 1561812128309891]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_97, prime_1561812128309891, trivial⟩
    (by decide +kernel)

private theorem prime_3029915528921188543 : Nat.Prime 3029915528921188543 :=
  lucas_certificate 3029915528921188543 3 62 [2, 3, 691, 941, 31973, 24290039]
    ⟨Nat.prime_two, prime_3, prime_691, prime_941, prime_31973, prime_24290039, trivial⟩
    (by decide +kernel)

private theorem prime_3029915528921188547 : Nat.Prime 3029915528921188547 :=
  lucas_certificate 3029915528921188547 2 62 [2, 887, 1707956893416679]
    ⟨Nat.prime_two, prime_887, prime_1707956893416679, trivial⟩
    (by decide +kernel)

private theorem prime_3029915528921188549 : Nat.Prime 3029915528921188549 :=
  lucas_certificate 3029915528921188549 2 62 [2, 2, 3, 3, 3, 5227, 5367280163753]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_5227, prime_5367280163753,
      trivial⟩
    (by decide +kernel)

private theorem prime_9089746586752101461 : Nat.Prime 9089746586752101461 :=
  lucas_certificate 9089746586752101461 2 63 [2, 2, 5, 454487329337605073]
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_454487329337605073, trivial⟩
    (by decide +kernel)

private theorem prime_9089746586752101463 : Nat.Prime 9089746586752101463 :=
  lucas_certificate 9089746586752101463 3 63 [2, 3, 3, 17, 17, 131, 13338596410001]
    ⟨Nat.prime_two, prime_3, prime_3, prime_17, prime_17, prime_131, prime_13338596410001,
      trivial⟩
    (by decide +kernel)

private theorem prime_9089746586752101467 : Nat.Prime 9089746586752101467 :=
  lucas_certificate 9089746586752101467 2 63 [2, 7, 69739, 9309964486721]
    ⟨Nat.prime_two, prime_7, prime_69739, prime_9309964486721, trivial⟩
    (by decide +kernel)

private theorem prime_9089746586752101469 : Nat.Prime 9089746586752101469 :=
  lucas_certificate 9089746586752101469 2 63 [2, 2, 3, 11, 137, 10487, 47929843321]
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_11, prime_137, prime_10487, prime_47929843321,
      trivial⟩
    (by decide +kernel)

private theorem prime_27269239760218634201 : Nat.Prime 27269239760218634201 :=
  lucas_certificate 27269239760218634201 3 65 [2, 2, 2, 5, 5, 11, 79, 191, 4283, 191797003]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_11, prime_79,
      prime_191, prime_4283, prime_191797003, trivial⟩
    (by decide +kernel)

private theorem prime_27269239760218634203 : Nat.Prime 27269239760218634203 :=
  lucas_certificate 27269239760218634203 2 65 [2, 3, 3, 3, 19, 97, 103, 2660214832747]
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_19, prime_97, prime_103,
      prime_2660214832747, trivial⟩
    (by decide +kernel)

private theorem prime_27269239760218634207 : Nat.Prime 27269239760218634207 :=
  lucas_certificate 27269239760218634207 5 65 [2, 7, 29, 283, 337, 704256169831]
    ⟨Nat.prime_two, prime_7, prime_29, prime_283, prime_337, prime_704256169831, trivial⟩
    (by decide +kernel)

private theorem prime_27269239760218634209 : Nat.Prime 27269239760218634209 :=
  lucas_certificate 27269239760218634209 7 65 [2, 2, 2, 2, 2, 3, 47, 6043714485864059]
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3,
      prime_47, prime_6043714485864059, trivial⟩
    (by decide +kernel)

/-- The right endpoint is exclusive so that equality advances the chain. -/
theorem finite_cover (n : ℕ) (hn : 50000 < n) (hu : n < 2 ^ 64) :
    ∃ p : ℕ, n < p ∧ p ≤ 3 * n ∧ p.Prime ∧ (p + 2).Prime ∧
      (p + 6).Prime ∧ (p + 8).Prime := by
  have lower : 50001 ≤ n := hn
  by_cases h0 : n < 144161
  · exact ⟨144161, h0,
      le_trans (by decide : 144161 ≤ 3 * 50001) (Nat.mul_le_mul_left 3 lower),
      prime_144161, prime_144163,
      prime_144167, prime_144169⟩
  have lower : 144161 ≤ n := le_of_not_gt h0
  by_cases h1 : n < 419051
  · exact ⟨419051, h1,
      le_trans (by decide : 419051 ≤ 3 * 144161) (Nat.mul_le_mul_left 3 lower),
      prime_419051, prime_419053,
      prime_419057, prime_419059⟩
  have lower : 419051 ≤ n := le_of_not_gt h1
  by_cases h2 : n < 1230371
  · exact ⟨1230371, h2,
      le_trans (by decide : 1230371 ≤ 3 * 419051) (Nat.mul_le_mul_left 3 lower),
      prime_1230371, prime_1230373,
      prime_1230377, prime_1230379⟩
  have lower : 1230371 ≤ n := le_of_not_gt h2
  by_cases h3 : n < 3586901
  · exact ⟨3586901, h3,
      le_trans (by decide : 3586901 ≤ 3 * 1230371) (Nat.mul_le_mul_left 3 lower),
      prime_3586901, prime_3586903,
      prime_3586907, prime_3586909⟩
  have lower : 3586901 ≤ n := le_of_not_gt h3
  by_cases h4 : n < 10759031
  · exact ⟨10759031, h4,
      le_trans (by decide : 10759031 ≤ 3 * 3586901) (Nat.mul_le_mul_left 3 lower),
      prime_10759031, prime_10759033,
      prime_10759037, prime_10759039⟩
  have lower : 10759031 ≤ n := le_of_not_gt h4
  by_cases h5 : n < 32229341
  · exact ⟨32229341, h5,
      le_trans (by decide : 32229341 ≤ 3 * 10759031) (Nat.mul_le_mul_left 3 lower),
      prime_32229341, prime_32229343,
      prime_32229347, prime_32229349⟩
  have lower : 32229341 ≤ n := le_of_not_gt h5
  by_cases h6 : n < 96624761
  · exact ⟨96624761, h6,
      le_trans (by decide : 96624761 ≤ 3 * 32229341) (Nat.mul_le_mul_left 3 lower),
      prime_96624761, prime_96624763,
      prime_96624767, prime_96624769⟩
  have lower : 96624761 ≤ n := le_of_not_gt h6
  by_cases h7 : n < 289739831
  · exact ⟨289739831, h7,
      le_trans (by decide : 289739831 ≤ 3 * 96624761) (Nat.mul_le_mul_left 3 lower),
      prime_289739831, prime_289739833,
      prime_289739837, prime_289739839⟩
  have lower : 289739831 ≤ n := le_of_not_gt h7
  by_cases h8 : n < 869017151
  · exact ⟨869017151, h8,
      le_trans (by decide : 869017151 ≤ 3 * 289739831) (Nat.mul_le_mul_left 3 lower),
      prime_869017151, prime_869017153,
      prime_869017157, prime_869017159⟩
  have lower : 869017151 ≤ n := le_of_not_gt h8
  by_cases h9 : n < 2606982731
  · exact ⟨2606982731, h9,
      le_trans (by decide : 2606982731 ≤ 3 * 869017151) (Nat.mul_le_mul_left 3 lower),
      prime_2606982731, prime_2606982733,
      prime_2606982737, prime_2606982739⟩
  have lower : 2606982731 ≤ n := le_of_not_gt h9
  by_cases h10 : n < 7820947361
  · exact ⟨7820947361, h10,
      le_trans (by decide : 7820947361 ≤ 3 * 2606982731) (Nat.mul_le_mul_left 3 lower),
      prime_7820947361, prime_7820947363,
      prime_7820947367, prime_7820947369⟩
  have lower : 7820947361 ≤ n := le_of_not_gt h10
  by_cases h11 : n < 23462498951
  · exact ⟨23462498951, h11,
      le_trans (by decide : 23462498951 ≤ 3 * 7820947361) (Nat.mul_le_mul_left 3 lower),
      prime_23462498951, prime_23462498953,
      prime_23462498957, prime_23462498959⟩
  have lower : 23462498951 ≤ n := le_of_not_gt h11
  by_cases h12 : n < 70386967031
  · exact ⟨70386967031, h12,
      le_trans (by decide : 70386967031 ≤ 3 * 23462498951) (Nat.mul_le_mul_left 3 lower),
      prime_70386967031, prime_70386967033,
      prime_70386967037, prime_70386967039⟩
  have lower : 70386967031 ≤ n := le_of_not_gt h12
  by_cases h13 : n < 211160622311
  · exact ⟨211160622311, h13,
      le_trans (by decide : 211160622311 ≤ 3 * 70386967031) (Nat.mul_le_mul_left 3 lower),
      prime_211160622311, prime_211160622313,
      prime_211160622317, prime_211160622319⟩
  have lower : 211160622311 ≤ n := le_of_not_gt h13
  by_cases h14 : n < 633480588701
  · exact ⟨633480588701, h14,
      le_trans (by decide : 633480588701 ≤ 3 * 211160622311) (Nat.mul_le_mul_left 3 lower),
      prime_633480588701, prime_633480588703,
      prime_633480588707, prime_633480588709⟩
  have lower : 633480588701 ≤ n := le_of_not_gt h14
  by_cases h15 : n < 1900440341951
  · exact ⟨1900440341951, h15,
      le_trans (by decide : 1900440341951 ≤ 3 * 633480588701) (Nat.mul_le_mul_left 3 lower),
      prime_1900440341951, prime_1900440341953,
      prime_1900440341957, prime_1900440341959⟩
  have lower : 1900440341951 ≤ n := le_of_not_gt h15
  by_cases h16 : n < 5701320938561
  · exact ⟨5701320938561, h16,
      le_trans (by decide : 5701320938561 ≤ 3 * 1900440341951) (Nat.mul_le_mul_left 3 lower),
      prime_5701320938561, prime_5701320938563,
      prime_5701320938567, prime_5701320938569⟩
  have lower : 5701320938561 ≤ n := le_of_not_gt h16
  by_cases h17 : n < 17103962196611
  · exact ⟨17103962196611, h17,
      le_trans (by decide : 17103962196611 ≤ 3 * 5701320938561) (Nat.mul_le_mul_left 3 lower),
      prime_17103962196611, prime_17103962196613,
      prime_17103962196617, prime_17103962196619⟩
  have lower : 17103962196611 ≤ n := le_of_not_gt h17
  by_cases h18 : n < 51311885868071
  · exact ⟨51311885868071, h18,
      le_trans (by decide : 51311885868071 ≤ 3 * 17103962196611) (Nat.mul_le_mul_left 3 lower),
      prime_51311885868071, prime_51311885868073,
      prime_51311885868077, prime_51311885868079⟩
  have lower : 51311885868071 ≤ n := le_of_not_gt h18
  by_cases h19 : n < 153935657456171
  · exact ⟨153935657456171, h19,
      le_trans (by decide : 153935657456171 ≤ 3 * 51311885868071) (Nat.mul_le_mul_left 3 lower),
      prime_153935657456171, prime_153935657456173,
      prime_153935657456177, prime_153935657456179⟩
  have lower : 153935657456171 ≤ n := le_of_not_gt h19
  by_cases h20 : n < 461806971361991
  · exact ⟨461806971361991, h20,
      le_trans (by decide : 461806971361991 ≤ 3 * 153935657456171) (Nat.mul_le_mul_left 3 lower),
      prime_461806971361991, prime_461806971361993,
      prime_461806971361997, prime_461806971361999⟩
  have lower : 461806971361991 ≤ n := le_of_not_gt h20
  by_cases h21 : n < 1385420911733141
  · exact ⟨1385420911733141, h21,
      le_trans (by decide : 1385420911733141 ≤ 3 * 461806971361991) (Nat.mul_le_mul_left 3 lower),
      prime_1385420911733141, prime_1385420911733143,
      prime_1385420911733147, prime_1385420911733149⟩
  have lower : 1385420911733141 ≤ n := le_of_not_gt h21
  by_cases h22 : n < 4156262731060961
  · exact ⟨4156262731060961, h22,
      le_trans (by decide : 4156262731060961 ≤ 3 * 1385420911733141) (Nat.mul_le_mul_left 3 lower),
      prime_4156262731060961, prime_4156262731060963,
      prime_4156262731060967, prime_4156262731060969⟩
  have lower : 4156262731060961 ≤ n := le_of_not_gt h22
  by_cases h23 : n < 12468788188918091
  · exact ⟨12468788188918091, h23,
      le_trans (by decide : 12468788188918091 ≤ 3 * 4156262731060961) (Nat.mul_le_mul_left 3 lower),
      prime_12468788188918091, prime_12468788188918093,
      prime_12468788188918097, prime_12468788188918099⟩
  have lower : 12468788188918091 ≤ n := le_of_not_gt h23
  by_cases h24 : n < 37406364560813951
  · exact ⟨37406364560813951, h24,
      le_trans (by decide : 37406364560813951 ≤ 3 * 12468788188918091) (Nat.mul_le_mul_left 3 lower),
      prime_37406364560813951, prime_37406364560813953,
      prime_37406364560813957, prime_37406364560813959⟩
  have lower : 37406364560813951 ≤ n := le_of_not_gt h24
  by_cases h25 : n < 112219093668292601
  · exact ⟨112219093668292601, h25,
      le_trans (by decide : 112219093668292601 ≤ 3 * 37406364560813951) (Nat.mul_le_mul_left 3 lower),
      prime_112219093668292601, prime_112219093668292603,
      prime_112219093668292607, prime_112219093668292609⟩
  have lower : 112219093668292601 ≤ n := le_of_not_gt h25
  by_cases h26 : n < 336657280997323001
  · exact ⟨336657280997323001, h26,
      le_trans (by decide : 336657280997323001 ≤ 3 * 112219093668292601) (Nat.mul_le_mul_left 3 lower),
      prime_336657280997323001, prime_336657280997323003,
      prime_336657280997323007, prime_336657280997323009⟩
  have lower : 336657280997323001 ≤ n := le_of_not_gt h26
  by_cases h27 : n < 1009971842977314821
  · exact ⟨1009971842977314821, h27,
      le_trans (by decide : 1009971842977314821 ≤ 3 * 336657280997323001) (Nat.mul_le_mul_left 3 lower),
      prime_1009971842977314821, prime_1009971842977314823,
      prime_1009971842977314827, prime_1009971842977314829⟩
  have lower : 1009971842977314821 ≤ n := le_of_not_gt h27
  by_cases h28 : n < 3029915528921188541
  · exact ⟨3029915528921188541, h28,
      le_trans (by decide : 3029915528921188541 ≤ 3 * 1009971842977314821) (Nat.mul_le_mul_left 3 lower),
      prime_3029915528921188541, prime_3029915528921188543,
      prime_3029915528921188547, prime_3029915528921188549⟩
  have lower : 3029915528921188541 ≤ n := le_of_not_gt h28
  by_cases h29 : n < 9089746586752101461
  · exact ⟨9089746586752101461, h29,
      le_trans (by decide : 9089746586752101461 ≤ 3 * 3029915528921188541) (Nat.mul_le_mul_left 3 lower),
      prime_9089746586752101461, prime_9089746586752101463,
      prime_9089746586752101467, prime_9089746586752101469⟩
  have lower : 9089746586752101461 ≤ n := le_of_not_gt h29
  have h30 : n < 27269239760218634201 := lt_trans hu (by decide)
  exact ⟨27269239760218634201, h30,
    le_trans (by decide : 27269239760218634201 ≤ 3 * 9089746586752101461) (Nat.mul_le_mul_left 3 lower),
    prime_27269239760218634201, prime_27269239760218634203,
    prime_27269239760218634207, prime_27269239760218634209⟩


/- Let Q(x) count starts of prime quadruplets up to x. The estimates below
are separate, conjectural bounds on Q. The constants leave room for the
change in the integer binary logarithm between n and 3n. -/

/-- A lower estimate is needed only at right endpoints. -/
def H1 : Prop :=
  ∀ x : ℕ, 3 * 2 ^ 64 ≤ x →
    let Q := ((Finset.Icc 1 x).filter fun p =>
      p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime).card
    12 * x ≤ (Nat.log 2 x) ^ 4 * Q

/-- An upper estimate at left endpoints. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ^ 64 ≤ x →
    let Q := ((Finset.Icc 1 x).filter fun p =>
      p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime).card
    (Nat.log 2 x) ^ 4 * Q ≤ 30 * x

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R2.H2 := by
  intro lower upper n hn
  by_cases hu : n < 2 ^ 64
  · exact finite_cover n hn hu
  have large := le_of_not_gt hu
  let starts := fun x : ℕ => (Finset.Icc 1 x).filter fun p =>
    p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime
  have lo : 12 * (3 * n) ≤ (Nat.log 2 (3 * n)) ^ 4 * (starts (3 * n)).card :=
    lower (3 * n) (Nat.mul_le_mul_left 3 large)
  have hi : (Nat.log 2 n) ^ 4 * (starts n).card ≤ 30 * n := upper n large
  have growth : 32 * Nat.log 2 (3 * n) ≤ 33 * Nat.log 2 n := by
    have hmin := Nat.le_log_of_pow_le (by decide : 1 < 2) large
    have hmax : Nat.log 2 (3 * n) < (Nat.log 2 n).succ + 2 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_add]
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      omega
    omega
  by_contra absent
  have sub : starts (3 * n) ⊆ starts n := by
    intro p hp
    obtain ⟨hI, hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_Icc.mp hI
    have hle : p ≤ n := le_of_not_gt (fun h => absent ⟨p, h, hp₂, hq⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₁, hle⟩, hq⟩
  apply lt_irrefl (12 * (3 * n) * 32 ^ 4)
  calc
    _ ≤ (Nat.log 2 (3 * n)) ^ 4 * (starts (3 * n)).card * 32 ^ 4 :=
      Nat.mul_le_mul_right _ lo
    _ = (32 * Nat.log 2 (3 * n)) ^ 4 * (starts (3 * n)).card := by ring
    _ ≤ (33 * Nat.log 2 n) ^ 4 * (starts n).card :=
      Nat.mul_le_mul (Nat.pow_le_pow_left growth _) (Finset.card_le_card sub)
    _ = (Nat.log 2 n) ^ 4 * (starts n).card * 33 ^ 4 := by ring
    _ ≤ 30 * n * 33 ^ 4 := Nat.mul_le_mul_right _ hi
    _ < 12 * (3 * n) * 32 ^ 4 := by omega

end OMA.R_OeisA236511_conjecture_R2_H2_R1
