import OMAReductions.R_oeis_a000225_R2_H1_R1

/-!
The modular arithmetic and Lucas criterion are from @William7743's merged
sibling proof. We choose witnesses for the odd lengths only, favoring
predecessors with shared prime factors. Each certificate lists the full
factorization with multiplicity and a base of order p - 1.
-/

namespace MersenneCert

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private def powLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, k, a, acc =>
      powLoop n fuel (k / 2) (a ^ 2 % n)
        (if k % 2 = 0 then acc else acc * a % n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem powLoop_sound {n fuel k a acc : ℕ} (hk : k < 2 ^ fuel) :
    powLoop n fuel k a acc ≡ acc * a ^ k [MOD n] := by
  induction fuel generalizing k a acc with
  | zero =>
    have : k = 0 := by simp at hk; omega
    subst k
    simp [powLoop, Nat.ModEq.refl]
  | succ fuel ih =>
    have hhalf : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    have hs := (Nat.mod_modEq (a ^ 2) n).pow (k / 2)
    rw [← pow_mul] at hs
    simp only [powLoop]
    split_ifs with hbit
    · have he : 2 * (k / 2) = k := by omega
      rw [he] at hs
      exact (ih hhalf).trans ((Nat.ModEq.refl acc).mul hs)
    · have he : 1 + 2 * (k / 2) = k := by omega
      have hh := (Nat.mod_modEq (acc * a) n).mul hs
      have heq : (acc * a) * a ^ (2 * (k / 2)) = acc * a ^ k := by
        calc
          _ = acc * (a ^ 1 * a ^ (2 * (k / 2))) := by rw [pow_one, mul_assoc]
          _ = acc * a ^ k := by rw [← pow_add, he]
      exact (ih hhalf).trans (heq ▸ hh)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
/-- Modular exponentiation by repeated squaring. -/
def powMod (n a k : ℕ) : ℕ :=
  powLoop n (k.log2 + 1) k (a % n) (1 % n) % n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
theorem powMod_eq (n a k : ℕ) : powMod n a k = a ^ k % n := by
  have h := powLoop_sound (n := n) (k := k) (a := a % n) (acc := 1 % n)
    (Nat.lt_log2_self (n := k))
  have h' := (Nat.mod_modEq 1 n).mul ((Nat.mod_modEq a n).pow k)
  simpa [powMod, Nat.ModEq] using h.trans h'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
/-- A list of prime factors, with one entry for each occurrence. -/
def FactorsPrime : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ FactorsPrime qs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {fs : List ℕ}
    (hprime : FactorsPrime fs) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rest ih =>
    rcases hprime with ⟨hr, hrest⟩
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le hr hq.two_le).mp hd))
    · exact List.mem_cons_of_mem _ (ih hrest hd)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem zmod_pow_eq_one_iff {n : ℕ} (hn : 1 < n) (a k : ℕ) :
    (a : ZMod n) ^ k = 1 ↔ powMod n a k = 1 := by
  rw [powMod_eq, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
/-- Lucas primality using a complete prime factorization of the predecessor. -/
theorem prime_of_lucas {n a : ℕ} {fs : List ℕ} (hn : 1 < n)
    (hprod : fs.prod = n - 1) (hprime : FactorsPrime fs)
    (hpow : powMod n a (n - 1) = 1)
    (htest : fs.all (fun q => powMod n a ((n - 1) / q) != 1) = true) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) ((zmod_pow_eq_one_iff hn a _).mpr hpow)
  intro q hq hd heq
  have hdprod : q ∣ fs.prod := by simpa [hprod] using hd
  have hmem := mem_of_prime_dvd_prod hq hprime hdprod
  have hb := List.all_eq_true.mp htest q hmem
  simp [(zmod_pow_eq_one_iff hn a _).mp heq] at hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2 : Nat.Prime 2 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3 : Nat.Prime 3 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p5 : Nat.Prime 5 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p7 : Nat.Prime 7 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p11 : Nat.Prime 11 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p13 : Nat.Prime 13 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p17 : Nat.Prime 17 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p19 : Nat.Prime 19 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p23 : Nat.Prime 23 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p29 : Nat.Prime 29 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p31 : Nat.Prime 31 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p37 : Nat.Prime 37 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p41 : Nat.Prime 41 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p43 : Nat.Prime 43 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p47 : Nat.Prime 47 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p53 : Nat.Prime 53 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p59 : Nat.Prime 59 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p61 : Nat.Prime 61 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p67 : Nat.Prime 67 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p71 : Nat.Prime 71 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p73 : Nat.Prime 73 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p79 : Nat.Prime 79 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p83 : Nat.Prime 83 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p89 : Nat.Prime 89 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p97 : Nat.Prime 97 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p101 : Nat.Prime 101 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p103 : Nat.Prime 103 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p107 : Nat.Prime 107 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p109 : Nat.Prime 109 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p113 : Nat.Prime 113 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p127 : Nat.Prime 127 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p131 : Nat.Prime 131 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p137 : Nat.Prime 137 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p139 : Nat.Prime 139 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p149 : Nat.Prime 149 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p151 : Nat.Prime 151 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p157 : Nat.Prime 157 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p167 : Nat.Prime 167 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p173 : Nat.Prime 173 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p179 : Nat.Prime 179 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p181 : Nat.Prime 181 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p191 : Nat.Prime 191 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p193 : Nat.Prime 193 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p197 : Nat.Prime 197 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p199 : Nat.Prime 199 := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p211 : Nat.Prime 211 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p223 : Nat.Prime 223 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p227 : Nat.Prime 227 :=
  prime_of_lucas (a := 2) (fs := [2, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p229 : Nat.Prime 229 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p233 : Nat.Prime 233 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p241 : Nat.Prime 241 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p251 : Nat.Prime 251 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p257 : Nat.Prime 257 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p269 : Nat.Prime 269 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 67])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p67, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p271 : Nat.Prime 271 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p277 : Nat.Prime 277 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p281 : Nat.Prime 281 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p283 : Nat.Prime 283 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p293 : Nat.Prime 293 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p307 : Nat.Prime 307 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p311 : Nat.Prime 311 :=
  prime_of_lucas (a := 17) (fs := [2, 5, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p331 : Nat.Prime 331 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p359 : Nat.Prime 359 :=
  prime_of_lucas (a := 7) (fs := [2, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p379 : Nat.Prime 379 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p419 : Nat.Prime 419 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p421 : Nat.Prime 421 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p443 : Nat.Prime 443 :=
  prime_of_lucas (a := 2) (fs := [2, 13, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p449 : Nat.Prime 449 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p457 : Nat.Prime 457 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p467 : Nat.Prime 467 :=
  prime_of_lucas (a := 2) (fs := [2, 233])
    (by decide +kernel) (by decide +kernel) ⟨p2, p233, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p491 : Nat.Prime 491 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 7, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p503 : Nat.Prime 503 :=
  prime_of_lucas (a := 5) (fs := [2, 251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p251, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p521 : Nat.Prime 521 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p523 : Nat.Prime 523 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p547 : Nat.Prime 547 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 7, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p557 : Nat.Prime 557 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 139])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p139, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p563 : Nat.Prime 563 :=
  prime_of_lucas (a := 2) (fs := [2, 281])
    (by decide +kernel) (by decide +kernel) ⟨p2, p281, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p593 : Nat.Prime 593 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p599 : Nat.Prime 599 :=
  prime_of_lucas (a := 7) (fs := [2, 13, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p613 : Nat.Prime 613 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p619 : Nat.Prime 619 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 103])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p103, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p643 : Nat.Prime 643 :=
  prime_of_lucas (a := 11) (fs := [2, 3, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p659 : Nat.Prime 659 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p673 : Nat.Prime 673 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p683 : Nat.Prime 683 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p691 : Nat.Prime 691 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p761 : Nat.Prime 761 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 2, 5, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p773 : Nat.Prime 773 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 193])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p193, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p787 : Nat.Prime 787 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p797 : Nat.Prime 797 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 199])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p199, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p809 : Nat.Prime 809 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p101, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p811 : Nat.Prime 811 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p857 : Nat.Prime 857 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p877 : Nat.Prime 877 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p881 : Nat.Prime 881 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p929 : Nat.Prime 929 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p941 : Nat.Prime 941 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p947 : Nat.Prime 947 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1009 : Nat.Prime 1009 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1013 : Nat.Prime 1013 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 11, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1049 : Nat.Prime 1049 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1087 : Nat.Prime 1087 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 181])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p181, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1123 : Nat.Prime 1123 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 11, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1151 : Nat.Prime 1151 :=
  prime_of_lucas (a := 17) (fs := [2, 5, 5, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1187 : Nat.Prime 1187 :=
  prime_of_lucas (a := 2) (fs := [2, 593])
    (by decide +kernel) (by decide +kernel) ⟨p2, p593, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1223 : Nat.Prime 1223 :=
  prime_of_lucas (a := 5) (fs := [2, 13, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1277 : Nat.Prime 1277 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1321 : Nat.Prime 1321 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1399 : Nat.Prime 1399 :=
  prime_of_lucas (a := 13) (fs := [2, 3, 233])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p233, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1409 : Nat.Prime 1409 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1427 : Nat.Prime 1427 :=
  prime_of_lucas (a := 2) (fs := [2, 23, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p23, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1433 : Nat.Prime 1433 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1613 : Nat.Prime 1613 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 13, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1753 : Nat.Prime 1753 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2137 : Nat.Prime 2137 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 89])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p89, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2237 : Nat.Prime 2237 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2333 : Nat.Prime 2333 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2339 : Nat.Prime 2339 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p167, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2447 : Nat.Prime 2447 :=
  prime_of_lucas (a := 5) (fs := [2, 1223])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1223, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2819 : Nat.Prime 2819 :=
  prime_of_lucas (a := 2) (fs := [2, 1409])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1409, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3011 : Nat.Prime 3011 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 7, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p7, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3019 : Nat.Prime 3019 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 503])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p503, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3121 : Nat.Prime 3121 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3187 : Nat.Prime 3187 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 59])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p59, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3253 : Nat.Prime 3253 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 271])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p271, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3391 : Nat.Prime 3391 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3797 : Nat.Prime 3797 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4051 : Nat.Prime 4051 :=
  prime_of_lucas (a := 10) (fs := [2, 3, 3, 3, 3, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4099 : Nat.Prime 4099 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4663 : Nat.Prime 4663 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 7, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p5791 : Nat.Prime 5791 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 5, 193])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p193, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p5987 : Nat.Prime 5987 :=
  prime_of_lucas (a := 2) (fs := [2, 41, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p41, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p6329 : Nat.Prime 6329 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 7, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p7, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6803 : Nat.Prime 6803 :=
  prime_of_lucas (a := 2) (fs := [2, 19, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p6907 : Nat.Prime 6907 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 1151])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p1151, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p6917 : Nat.Prime 6917 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 13, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p13, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p7349 : Nat.Prime 7349 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p167, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p7393 : Nat.Prime 7393 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p7549 : Nat.Prime 7549 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 17, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p17, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p7577 : Nat.Prime 7577 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 947])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p947, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p9133 : Nat.Prime 9133 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 761])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p761, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p9241 : Nat.Prime 9241 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 5, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p9257 : Nat.Prime 9257 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 13, 89])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p13, p89, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p9293 : Nat.Prime 9293 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 23, 101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p23, p101, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p10651 : Nat.Prime 10651 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 5, 5, 71])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p71, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p10861 : Nat.Prime 10861 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 181])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p181, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p11071 : Nat.Prime 11071 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 5, 41])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p5, p41, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p11677 : Nat.Prime 11677 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 7, 139])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p7, p139, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p13099 : Nat.Prime 13099 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 37, 59])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p37, p59, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p13999 : Nat.Prime 13999 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 2333])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p2333, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p14519 : Nat.Prime 14519 :=
  prime_of_lucas (a := 13) (fs := [2, 7, 17, 61])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p17, p61, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p14563 : Nat.Prime 14563 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 809])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p809, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p14683 : Nat.Prime 14683 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 2447])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p2447, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p15199 : Nat.Prime 15199 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 17, 149])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p17, p149, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p17783 : Nat.Prime 17783 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 523])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p523, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p18191 : Nat.Prime 18191 :=
  prime_of_lucas (a := 29) (fs := [2, 5, 17, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p17, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p18713 : Nat.Prime 18713 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2339])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2339, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p20899 : Nat.Prime 20899 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 3, 3, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p3, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p20983 : Nat.Prime 20983 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 13, 269])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p269, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p21277 : Nat.Prime 21277 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 197])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p197, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p21841 : Nat.Prime 21841 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 3, 5, 7, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p28661 : Nat.Prime 28661 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 1433])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p1433, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p28859 : Nat.Prime 28859 :=
  prime_of_lucas (a := 2) (fs := [2, 47, 307])
    (by decide +kernel) (by decide +kernel) ⟨p2, p47, p307, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p32257 : Nat.Prime 32257 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p33479 : Nat.Prime 33479 :=
  prime_of_lucas (a := 17) (fs := [2, 19, 881])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p881, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p33577 : Nat.Prime 33577 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 1399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p1399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p33911 : Nat.Prime 33911 :=
  prime_of_lucas (a := 11) (fs := [2, 5, 3391])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p3391, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p38873 : Nat.Prime 38873 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 43, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p43, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p40361 : Nat.Prime 40361 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 1009])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p1009, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p41443 : Nat.Prime 41443 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 6907])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p6907, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p44741 : Nat.Prime 44741 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 2237])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p2237, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p47057 : Nat.Prime 47057 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 17, 173])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p17, p173, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p51797 : Nat.Prime 51797 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 23, 563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p23, p563, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p53353 : Nat.Prime 53353 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 3, 3, 13, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p13, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p54721 : Nat.Prime 54721 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p3, p3, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p57241 : Nat.Prime 57241 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 5, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p5, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p68891 : Nat.Prime 68891 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 83, 83])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p83, p83, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p73783 : Nat.Prime 73783 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 4099])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p4099, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p83933 : Nat.Prime 83933 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 20983])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p20983, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p91331 : Nat.Prime 91331 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 9133])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p9133, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p100621 : Nat.Prime 100621 :=
  prime_of_lucas (a := 18) (fs := [2, 2, 3, 3, 5, 13, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p13, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p101399 : Nat.Prime 101399 :=
  prime_of_lucas (a := 7) (fs := [2, 11, 11, 419])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p11, p419, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p128221 : Nat.Prime 128221 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 5, 2137])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p2137, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p131071 : Nat.Prime 131071 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 17, 257])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p17, p257, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p157189 : Nat.Prime 157189 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 13099])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13099, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p173039 : Nat.Prime 173039 :=
  prime_of_lucas (a := 11) (fs := [2, 241, 359])
    (by decide +kernel) (by decide +kernel) ⟨p2, p241, p359, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p173777 : Nat.Prime 173777 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 10861])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p10861, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p174763 : Nat.Prime 174763 :=
  prime_of_lucas (a := 17) (fs := [2, 3, 3, 7, 19, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p19, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p193993 : Nat.Prime 193993 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 59, 137])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p59, p137, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p209701 : Nat.Prime 209701 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 5, 233])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p5, p233, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p249229 : Nat.Prime 249229 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 3, 7, 23, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p23, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p266839 : Nat.Prime 266839 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 11, 13, 311])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p13, p311, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p281651 : Nat.Prime 281651 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 5, 43, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p43, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p281747 : Nat.Prime 281747 :=
  prime_of_lucas (a := 2) (fs := [2, 179, 787])
    (by decide +kernel) (by decide +kernel) ⟨p2, p179, p787, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p301901 : Nat.Prime 301901 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 3019])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p3019, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p307189 : Nat.Prime 307189 :=
  prime_of_lucas (a := 14) (fs := [2, 2, 3, 3, 7, 23, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p23, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p321367 : Nat.Prime 321367 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 19, 2819])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p19, p2819, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p322571 : Nat.Prime 322571 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 32257])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p32257, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p323027 : Nat.Prime 323027 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 14683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p14683, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p328327 : Nat.Prime 328327 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 54721])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p54721, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p334379 : Nat.Prime 334379 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 15199])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p15199, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p335771 : Nat.Prime 335771 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 33577])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p33577, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p537143 : Nat.Prime 537143 :=
  prime_of_lucas (a := 5) (fs := [2, 23, 11677])
    (by decide +kernel) (by decide +kernel) ⟨p2, p23, p11677, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p578399 : Nat.Prime 578399 :=
  prime_of_lucas (a := 19) (fs := [2, 19, 31, 491])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p31, p491, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p590131 : Nat.Prime 590131 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 5, 79, 83])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p79, p83, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p605789 : Nat.Prime 605789 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 269, 563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p269, p563, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p637603 : Nat.Prime 637603 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 17, 19, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p17, p19, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p718547 : Nat.Prime 718547 :=
  prime_of_lucas (a := 2) (fs := [2, 443, 811])
    (by decide +kernel) (by decide +kernel) ⟨p2, p443, p811, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p924101 : Nat.Prime 924101 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 9241])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p9241, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p956723 : Nat.Prime 956723 :=
  prime_of_lucas (a := 5) (fs := [2, 13, 31, 1187])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p31, p1187, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1032191 : Nat.Prime 1032191 :=
  prime_of_lucas (a := 19) (fs := [2, 5, 233, 443])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p233, p443, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1456391 : Nat.Prime 1456391 :=
  prime_of_lucas (a := 23) (fs := [2, 5, 13, 17, 659])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p13, p17, p659, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1825183 : Nat.Prime 1825183 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 101399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p101399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1899017 : Nat.Prime 1899017 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 7, 33911])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p7, p33911, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2288267 : Nat.Prime 2288267 :=
  prime_of_lucas (a := 2) (fs := [2, 359, 3187])
    (by decide +kernel) (by decide +kernel) ⟨p2, p359, p3187, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2779811 : Nat.Prime 2779811 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 11, 37, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p11, p37, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2796203 : Nat.Prime 2796203 :=
  prime_of_lucas (a := 5) (fs := [2, 23, 89, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p23, p89, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2991673 : Nat.Prime 2991673 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 3, 37, 1123])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p37, p1123, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3101279 : Nat.Prime 3101279 :=
  prime_of_lucas (a := 11) (fs := [2, 211, 7349])
    (by decide +kernel) (by decide +kernel) ⟨p2, p211, p7349, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4311283 : Nat.Prime 4311283 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 718547])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p718547, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4332299 : Nat.Prime 4332299 :=
  prime_of_lucas (a := 2) (fs := [2, 293, 7393])
    (by decide +kernel) (by decide +kernel) ⟨p2, p293, p7393, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p5393959 : Nat.Prime 5393959 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 857, 1049])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p857, p1049, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6633661 : Nat.Prime 6633661 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 11, 19, 23, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p11, p19, p23, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p8185951 : Nat.Prime 8185951 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 5, 5, 18191])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p5, p18191, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8379391 : Nat.Prime 8379391 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 37, 7549])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p37, p7549, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p8966101 : Nat.Prime 8966101 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 5, 11, 11, 13, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p5, p11, p11, p13, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p16777213 : Nat.Prime 16777213 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 23, 89, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p23, p89, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p19810289 : Nat.Prime 19810289 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 179, 6917])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p179, p6917, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p24744719 : Nat.Prime 24744719 :=
  prime_of_lucas (a := 17) (fs := [2, 59, 209701])
    (by decide +kernel) (by decide +kernel) ⟨p2, p59, p209701, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p26354701 : Nat.Prime 26354701 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 5, 43, 227])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p5, p5, p43, p227, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p32322523 : Nat.Prime 32322523 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 31, 173777])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p31, p173777, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p55823941 : Nat.Prime 55823941 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 103, 3011])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p103, p3011, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p57984337 : Nat.Prime 57984337 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 3, 3, 3, 44741])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p3, p3, p44741, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p64227041 : Nat.Prime 64227041 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 5, 23, 31, 563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p5, p23, p31, p563, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p65339437 : Nat.Prime 65339437 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 29, 359, 523])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p29, p359, p523, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p69384697 : Nat.Prime 69384697 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 31, 179, 521])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p31, p179, p521, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p74871449 : Nat.Prime 74871449 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 31, 301901])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p31, p301901, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p93857773 : Nat.Prime 93857773 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 61, 128221])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p61, p128221, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p94051589 : Nat.Prime 94051589 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 97, 223, 1087])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p97, p223, p1087, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p132120511 : Nat.Prime 132120511 :=
  prime_of_lucas (a := 21) (fs := [2, 3, 5, 23, 43, 61, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p23, p43, p61, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p132983083 : Nat.Prime 132983083 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 157, 47057])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p157, p47057, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p175272463 : Nat.Prime 175272463 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 29, 335771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p29, p335771, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p239457187 : Nat.Prime 239457187 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 23, 578399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p23, p578399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p265346441 : Nat.Prime 265346441 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 6633661])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p6633661, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p357267863 : Nat.Prime 357267863 :=
  prime_of_lucas (a := 5) (fs := [2, 7, 79, 323027])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p79, p323027, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p422425483 : Nat.Prime 422425483 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 79, 131, 6803])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p79, p131, p6803, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p520093439 : Nat.Prime 520093439 :=
  prime_of_lucas (a := 13) (fs := [2, 83, 283, 11071])
    (by decide +kernel) (by decide +kernel) ⟨p2, p83, p283, p11071, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p704296993 : Nat.Prime 704296993 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 2, 2, 3, 7, 7, 7, 73, 293])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, p7, p7, p73, p293, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p801356713 : Nat.Prime 801356713 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 13, 89, 28859])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p13, p89, p28859, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p972112007 : Nat.Prime 972112007 :=
  prime_of_lucas (a := 5) (fs := [2, 5791, 83933])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5791, p83933, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1288608901 : Nat.Prime 1288608901 :=
  prime_of_lucas (a := 17) (fs := [2, 2, 3, 5, 5, 109, 157, 251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p5, p109, p157, p251, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1290582589 : Nat.Prime 1290582589 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 47, 2288267])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p47, p2288267, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1624726099 : Nat.Prime 1624726099 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 149, 605789])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p149, p605789, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2134673311 : Nat.Prime 2134673311 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 5, 7, 11, 924101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p7, p11, p924101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2147482591 : Nat.Prime 2147482591 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 5, 11, 11, 37, 59, 271])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p11, p11, p37, p59, p271, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2817187973 : Nat.Prime 2817187973 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 704296993])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p704296993, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4030319681 : Nat.Prime 4030319681 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 41, 307189])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p5, p41, p307189, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6390909641 : Nat.Prime 6390909641 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 167, 956723])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p167, p956723, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7889103619 : Nat.Prime 7889103619 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 11, 43, 2779811])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p43, p2779811, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8585707519 : Nat.Prime 8585707519 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 71, 79, 277, 307])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p71, p79, p277, p307, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p8831418697 : Nat.Prime 8831418697 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 3, 3, 41, 2991673])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p41, p2991673, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p17168164567 : Nat.Prime 17168164567 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 761, 537143])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p761, p537143, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p19707683773 : Nat.Prime 19707683773 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 7, 7, 7, 17, 281651])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p7, p7, p7, p17, p281651, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p20258117483 : Nat.Prime 20258117483 :=
  prime_of_lucas (a := 2) (fs := [2, 283, 691, 51797])
    (by decide +kernel) (by decide +kernel) ⟨p2, p283, p691, p51797, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p21790685003 : Nat.Prime 21790685003 :=
  prime_of_lucas (a := 2) (fs := [2, 19, 41, 139, 100621])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p41, p139, p100621, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p24348803497 : Nat.Prime 24348803497 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 41, 24744719])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p41, p24744719, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p34359738319 : Nat.Prime 34359738319 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 23, 41, 139, 14563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p23, p41, p139, p14563, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p38286382829 : Nat.Prime 38286382829 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 43, 10651, 20899])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p43, p10651, p20899, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p56690094893 : Nat.Prime 56690094893 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 151, 93857773])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p151, p93857773, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p58326720421 : Nat.Prime 58326720421 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 972112007])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p972112007, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p68719214591 : Nat.Prime 68719214591 :=
  prime_of_lucas (a := 11) (fs := [2, 5, 13, 37, 109, 131071])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p13, p37, p109, p131071, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p146092820983 : Nat.Prime 146092820983 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 24348803497])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p24348803497, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p173863562771 : Nat.Prime 173863562771 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 19, 37, 107, 181, 1277])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p19, p37, p107, p181, p1277, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p211537676501 : Nat.Prime 211537676501 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 5, 37, 643, 17783])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p5, p37, p643, p17783, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p255445311949 : Nat.Prime 255445311949 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 107, 109, 1825183])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p107, p109, p1825183, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p275415303169 : Nat.Prime 275415303169 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p19, p174763, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p549755813881 : Nat.Prime 549755813881 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 5, 7, 13, 19, 37, 73, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p5, p7, p13, p19, p37, p73, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p911884302143 : Nat.Prime 911884302143 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 11, 59, 191, 334379])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p11, p59, p191, p334379, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1133801897861 : Nat.Prime 1133801897861 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 5, 56690094893])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p56690094893, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1241338461749 : Nat.Prime 1241338461749 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 11, 4030319681])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p11, p4030319681, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2199005429759 : Nat.Prime 2199005429759 :=
  prime_of_lucas (a := 13) (fs := [2, 17, 19, 53, 64227041])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p19, p53, p64227041, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2512946873159 : Nat.Prime 2512946873159 :=
  prime_of_lucas (a := 7) (fs := [2, 38873, 32322523])
    (by decide +kernel) (by decide +kernel) ⟨p2, p38873, p32322523, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2550395264957 : Nat.Prime 2550395264957 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 11, 1013, 1753, 4663])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p11, p1013, p1753, p4663, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4382784629491 : Nat.Prime 4382784629491 :=
  prime_of_lucas (a := 11) (fs := [2, 3, 5, 146092820983])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p146092820983, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4775584587107 : Nat.Prime 4775584587107 :=
  prime_of_lucas (a := 2) (fs := [2, 17, 109, 1288608901])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p109, p1288608901, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p6704873678771 : Nat.Prime 6704873678771 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 929, 1223, 590131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p929, p1223, p590131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8796092948479 : Nat.Prime 8796092948479 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 11, 107, 293, 331, 1427])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p11, p107, p293, p331, p1427, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p35184372072383 : Nat.Prime 35184372072383 :=
  prime_of_lucas (a := 5) (fs := [2, 13, 139, 149, 65339437])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p139, p149, p65339437, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p102396542214431 : Nat.Prime 102396542214431 :=
  prime_of_lucas (a := 11) (fs := [2, 5, 28661, 357267863])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p28661, p357267863, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p139637976596479 : Nat.Prime 139637976596479 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 59, 59, 797, 2796203])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p59, p59, p797, p2796203, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p188838076235999 : Nat.Prime 188838076235999 :=
  prime_of_lucas (a := 7) (fs := [2, 7, 619, 21790685003])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p619, p21790685003, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p242419984502413 : Nat.Prime 242419984502413 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 29, 109, 6390909641])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p29, p109, p6390909641, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p377676152471999 : Nat.Prime 377676152471999 :=
  prime_of_lucas (a := 19) (fs := [2, 188838076235999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p188838076235999, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p381630216513421 : Nat.Prime 381630216513421 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 7, 7, 7, 71, 103, 281747])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p5, p7, p7, p7, p71, p103, p281747, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p488619603172133 : Nat.Prime 488619603172133 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 31, 7549, 7577, 68891])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p31, p7549, p7577, p68891, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p492581209242623 : Nat.Prime 492581209242623 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 37, 241, 1624726099])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p37, p241, p1624726099, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p923434607867311 : Nat.Prime 923434607867311 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 5, 7, 7, 11, 11, 31, 55823941])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p7, p7, p11, p11, p31, p55823941, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1125762467889151 : Nat.Prime 1125762467889151 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 5, 5, 7, 13, 23, 43, 521, 53353])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p5, p7, p13, p23, p43, p521, p53353, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1200959864840737 : Nat.Prime 1200959864840737 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 17, 241, 251, 4051])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p3, p7, p11, p13, p17, p241, p251, p4051, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1240729708621727 : Nat.Prime 1240729708621727 :=
  prime_of_lucas (a := 5) (fs := [2, 41, 127, 449, 265346441])
    (by decide +kernel) (by decide +kernel) ⟨p2, p41, p127, p449, p265346441, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8936830502174719 : Nat.Prime 8936830502174719 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 11, 11, 13, 13, 41, 61, 139, 211, 331])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p11, p11, p13, p13, p41, p61, p139, p211, p331, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p15330945155778167 : Nat.Prime 15330945155778167 :=
  prime_of_lucas (a := 5) (fs := [2, 19, 6917, 58326720421])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p6917, p58326720421, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p36028795945222111 : Nat.Prime 36028795945222111 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 1200959864840737])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p1200959864840737, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p105891856811990833 : Nat.Prime 105891856811990833 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 11, 11, 19, 19, 23, 227, 691, 13999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p11, p11, p19, p19, p23, p227, p691, p13999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p108086391052697599 : Nat.Prime 108086391052697599 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 23, 83, 89, 251, 422425483])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p23, p83, p89, p251, p422425483, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p262268787409410799 : Nat.Prime 262268787409410799 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 71, 181, 1133801897861])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p71, p181, p1133801897861, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p309472851515314969 : Nat.Prime 309472851515314969 :=
  prime_of_lucas (a := 17) (fs := [2, 2, 2, 3, 3, 3, 13, 521, 211537676501])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p13, p521, p211537676501, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p312065041252928107 : Nat.Prime 312065041252928107 :=
  prime_of_lucas (a := 28) (fs := [2, 3, 11, 13, 293, 1241338461749])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p13, p293, p1241338461749, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p436572386620805737 : Nat.Prime 436572386620805737 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 3, 7, 3391, 255445311949])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p7, p3391, p255445311949, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p576425567931318271 : Nat.Prime 576425567931318271 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 5, 11, 11, 107, 331, 787, 1899017])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p11, p11, p107, p331, p787, p1899017, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1236820117856631983 : Nat.Prime 1236820117856631983 :=
  prime_of_lucas (a := 5) (fs := [2, 1009, 8185951, 74871449])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1009, p8185951, p74871449, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1872390247517568643 : Nat.Prime 1872390247517568643 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 312065041252928107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p312065041252928107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2161727821137833983 : Nat.Prime 2161727821137833983 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 11, 37, 113, 331, 7889103619])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p11, p37, p113, p331, p7889103619, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2305843009213693951 : Nat.Prime 2305843009213693951 :=
  prime_of_lucas (a := 37) (fs := [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p5, p7, p11, p13, p31, p41, p61, p151, p331, p1321, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4441720463841765911 : Nat.Prime 4441720463841765911 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 13, 37, 923434607867311])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p13, p37, p923434607867311, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p4447457986103614987 : Nat.Prime 4447457986103614987 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 7, 105891856811990833])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p105891856811990833, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p8973118989740248337 : Nat.Prime 8973118989740248337 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 7, 43, 19810289, 94051589])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p7, p43, p19810289, p94051589, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p36893488113059364847 : Nat.Prime 36893488113059364847 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 79, 101, 103, 173, 547, 26354701])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p79, p101, p103, p173, p547, p26354701, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p107792953951703155279 : Nat.Prime 107792953951703155279 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 11, 13, 17, 269, 331, 9257, 8966101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p13, p17, p269, p331, p9257, p8966101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p147573951971201122303 : Nat.Prime 147573951971201122303 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 3, 3, 13, 43, 79, 181, 857, 132983083])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p13, p43, p79, p181, p857, p132983083, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p229884967885698504539 : Nat.Prime 229884967885698504539 :=
  prime_of_lucas (a := 2) (fs := [2, 599, 239457187, 801356713])
    (by decide +kernel) (by decide +kernel) ⟨p2, p599, p239457187, p801356713, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p550074312189320631961 : Nat.Prime 550074312189320631961 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 5, 13, 23, 15330945155778167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p13, p23, p15330945155778167, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p590295810358680485887 : Nat.Prime 590295810358680485887 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 23, 89, 683, 2796203, 2796203])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p23, p89, p683, p2796203, p2796203, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p828551860982289879601 : Nat.Prime 828551860982289879601 :=
  prime_of_lucas (a := 28) (fs := [2, 2, 2, 2, 3, 5, 5, 11, 613, 102396542214431])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p5, p11, p613, p102396542214431, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1063665301356703505381 : Nat.Prime 1063665301356703505381 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 43, 1236820117856631983])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p43, p1236820117856631983, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2351959869397951053823 : Nat.Prime 2351959869397951053823 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 7, 23, 173, 421, 4775584587107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p7, p23, p173, p421, p4775584587107, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2778140070946910787937 : Nat.Prime 2778140070946910787937 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 2, 3, 7, 13, 17, 17, 6329, 173863562771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, p13, p17, p17, p6329, p173863562771, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p3512604104342958774269 : Nat.Prime 3512604104342958774269 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 7, 67, 1872390247517568643])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p67, p1872390247517568643, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p6190911500358029702953 : Nat.Prime 6190911500358029702953 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 19, 19, 193, 21277, 40361, 4311283])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p19, p19, p193, p21277, p40361, p4311283, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9444714946942734434303 : Nat.Prime 9444714946942734434303 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 241, 929, 1240729708621727])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p241, p929, p1240729708621727, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p18889465931478547300351 : Nat.Prime 18889465931478547300351 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 5, 5, 7, 13, 17, 29, 197, 241, 19707683773])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p5, p7, p13, p17, p29, p197, p241, p19707683773, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p27781400709469107879371 : Nat.Prime 27781400709469107879371 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 2778140070946910787937])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p2778140070946910787937, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p151115727451828630028287 : Nat.Prime 151115727451828630028287 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 809, 4447457986103614987])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p809, p4447457986103614987, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p604461754634010166820863 : Nat.Prime 604461754634010166820863 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 13, 17, 491, 309472851515314969])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p13, p17, p491, p309472851515314969, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1173315994287513199517939 : Nat.Prime 1173315994287513199517939 :=
  prime_of_lucas (a := 2) (fs := [2, 269, 491, 4441720463841765911])
    (by decide +kernel) (by decide +kernel) ⟨p2, p269, p491, p4441720463841765911, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1220968105675820095948219 : Nat.Prime 1220968105675820095948219 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 67, 773, 436572386620805737])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p67, p773, p436572386620805737, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p1770059389752160945953373 : Nat.Prime 1770059389752160945953373 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 11, 13, 19, 23, 262268787409410799])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p11, p13, p19, p23, p262268787409410799, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2417851567171526872530943 : Nat.Prime 2417851567171526872530943 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 7, 7, 103, 151, 283, 683, 911884302143])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p7, p103, p151, p283, p683, p911884302143, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p9671369663428885978284031 : Nat.Prime 9671369663428885978284031 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 13, 17, 107, 139, 257, 381630216513421])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p13, p17, p107, p139, p257, p381630216513421, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p26782518298555418572811657 : Nat.Prime 26782518298555418572811657 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 14563, 229884967885698504539])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p14563, p229884967885698504539, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p38534510500216304926982143 : Nat.Prime 38534510500216304926982143 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 19, 19, 167, 467, 941, 242419984502413])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p19, p19, p167, p467, p941, p242419984502413, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p77371252455336266644324351 : Nat.Prime 77371252455336266644324351 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 5, 29, 43, 113, 127, 229, 457, 275415303169])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p29, p43, p113, p127, p229, p457, p275415303169, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p618970019642690137449037567 : Nat.Prime 618970019642690137449037567 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 43, 683, 3512604104342958774269])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p43, p683, p3512604104342958774269, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2475880078570760549798182909 : Nat.Prime 2475880078570760549798182909 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 11, 331, 2817187973, 6704873678771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p11, p331, p2817187973, p6704873678771, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p6944479252059789228019875067 : Nat.Prime 6944479252059789228019875067 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 41, 41, 277, 828551860982289879601])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p41, p41, p277, p828551860982289879601, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p9903444756419316284869574653 : Nat.Prime 9903444756419316284869574653 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 97, 33479, 57984337, 4382784629491])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p97, p33479, p57984337, p4382784629491, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p39614081257132168796503539709 : Nat.Prime 39614081257132168796503539709 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 13, 1456391, 69384697, 2512946873159])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13, p1456391, p69384697, p2512946873159, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p158456325028528657594897661951 : Nat.Prime 158456325028528657594897661951 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 5, 37, 73, 1173315994287513199517939])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p37, p73, p1173315994287513199517939, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p633825300114114700748350554109 : Nat.Prime 633825300114114700748350554109 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 7, 29, 131, 73783, 8973118989740248337])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p29, p131, p73783, p8973118989740248337, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2142036657807501194539916270129 : Nat.Prime 2142036657807501194539916270129 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 13, 179, 9293, 6190911500358029702953])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p13, p179, p9293, p6190911500358029702953, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2535301200456458802993406410493 : Nat.Prime 2535301200456458802993406410493 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 173039, 1220968105675820095948219])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p173039, p1220968105675820095948219, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p10141204801825835211972551835647 : Nat.Prime 10141204801825835211972551835647 :=
  prime_of_lucas (a := 5) (fs := [2, 37, 139, 557, 1770059389752160945953373])
    (by decide +kernel) (by decide +kernel) ⟨p2, p37, p139, p557, p1770059389752160945953373, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p20282409603651670388762879197151 : Nat.Prime 20282409603651670388762879197151 :=
  prime_of_lucas (a := 29) (fs := [2, 5, 5, 379, 419, 57241, 91331, 488619603172133])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p379, p419, p57241, p91331, p488619603172133, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p34595041857893574673792883343883 : Nat.Prime 34595041857893574673792883343883 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 61, 3797, 14519, 322571, 4332299, 175272463])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p61, p3797, p14519, p322571, p4332299, p175272463, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p40564819207303340777525758394303 : Nat.Prime 40564819207303340777525758394303 :=
  prime_of_lucas (a := 5) (fs := [2, 20282409603651670388762879197151])
    (by decide +kernel) (by decide +kernel) ⟨p2, p20282409603651670388762879197151, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p162258967344203542046509285507069 : Nat.Prime 162258967344203542046509285507069 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 11, 13, 193993, 1290582589, 377676152471999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p11, p13, p193993, p1290582589, p377676152471999, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p649037107316853453566312041148411 : Nat.Prime 649037107316853453566312041148411 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 328327, 5393959, 2134673311, 17168164567])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p328327, p5393959, p2134673311, p17168164567, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2596148429262691447782378519396349 : Nat.Prime 2596148429262691447782378519396349 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 101, 2142036657807501194539916270129])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p101, p2142036657807501194539916270129, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p10384593717069655257060992658440059 : Nat.Prime 10384593717069655257060992658440059 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 249229, 6944479252059789228019875067])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p249229, p6944479252059789228019875067, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p41538374868259731562312492052905981 : Nat.Prime 41538374868259731562312492052905981 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 17, 38286382829, 1063665301356703505381])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p17, p38286382829, p1063665301356703505381, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p83076749697871615828819807676923901 : Nat.Prime 83076749697871615828819807676923901 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 5, 5, 619, 877, 5987, 157189, 637603, 2550395264957])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p619, p877, p5987, p157189, p637603, p2550395264957, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p166153499395743231657639615353847803 : Nat.Prime 166153499395743231657639615353847803 :=
  prime_of_lucas (a := 2) (fs := [2, 83076749697871615828819807676923901])
    (by decide +kernel) (by decide +kernel) ⟨p2, p83076749697871615828819807676923901, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p664613997892457936451903530135977981 : Nat.Prime 664613997892457936451903530135977981 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 67, 71, 1613, 3121, 3253, 21841, 321367, 20258117483])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p67, p71, p1613, p3121, p3253, p21841, p321367, p20258117483, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p2658455991569793966875751163398979579 : Nat.Prime 2658455991569793966875751163398979579 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 79, 97, 257, 673, 3101279, 107792953951703155279])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p79, p97, p257, p673, p3101279, p107792953951703155279, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p10633823966279326983230456482242756541 : Nat.Prime 10633823966279326983230456482242756541 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 47, 109, 34595041857893574673792883343883])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p47, p109, p34595041857893574673792883343883, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p42535295865117307932921808336784982013 : Nat.Prime 42535295865117307932921808336784982013 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 59, 83, 149, 8831418697, 550074312189320631961])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p59, p83, p149, p8831418697, p550074312189320631961, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p170141183460469231731687303715615670269 : Nat.Prime 170141183460469231731687303715615670269 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 11, 19, 251, 4051, 266839, 27781400709469107879371])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p11, p19, p251, p4051, p266839, p27781400709469107879371, trivial⟩
    (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem p680564733841876924565565973428713816059 : Nat.Prime 680564733841876924565565973428713816059 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 43, 127, 18713, 41443, 26782518298555418572811657])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p43, p127, p18713, p41443, p26782518298555418572811657, trivial⟩
    (by decide +kernel) (by decide +kernel)

end MersenneCert

open MersenneCert in
theorem OMA.solution : OMA.R_oeis_a000225_R2_H1_R1.H1 := by
  intro L hl hu ho
  obtain ⟨t, rfl⟩ := ho
  have hlo : 9 ≤ t := by omega
  have hhi : t ≤ 64 := by omega
  interval_cases t
  · exact ⟨17, 18, by decide, by decide, p131071⟩
  · exact ⟨14, 20, by decide, by decide, p1032191⟩
  · exact ⟨10, 13, by decide, by decide, p8379391⟩
  · exact ⟨1, 24, by decide, by decide, p16777213⟩
  · exact ⟨6, 21, by decide, by decide, p132120511⟩
  · exact ⟨8, 24, by decide, by decide, p520093439⟩
  · exact ⟨5, 10, by decide, by decide, p2147482591⟩
  · exact ⟨15, 22, by decide, by decide, p8585707519⟩
  · exact ⟨4, 5, by decide, by decide, p34359738319⟩
  · exact ⟨18, 36, by decide, by decide, p68719214591⟩
  · exact ⟨1, 2, by decide, by decide, p549755813881⟩
  · exact ⟨20, 24, by decide, by decide, p2199005429759⟩
  · exact ⟨13, 16, by decide, by decide, p8796092948479⟩
  · exact ⟨6, 14, by decide, by decide, p35184372072383⟩
  · exact ⟨17, 40, by decide, by decide, p139637976596479⟩
  · exact ⟨10, 46, by decide, by decide, p492581209242623⟩
  · exact ⟨37, 50, by decide, by decide, p1125762467889151⟩
  · exact ⟨23, 46, by decide, by decide, p8936830502174719⟩
  · exact ⟨5, 30, by decide, by decide, p36028795945222111⟩
  · exact ⟨22, 55, by decide, by decide, p108086391052697599⟩
  · exact ⟨14, 45, by decide, by decide, p576425567931318271⟩
  · exact ⟨12, 57, by decide, by decide, p2161727821137833983⟩
  · exact ⟨61, 62, by decide, by decide, p2305843009213693951⟩
  · exact ⟨4, 35, by decide, by decide, p36893488113059364847⟩
  · exact ⟨36, 39, by decide, by decide, p147573951971201122303⟩
  · exact ⟨23, 24, by decide, by decide, p590295810358680485887⟩
  · exact ⟨24, 63, by decide, by decide, p2351959869397951053823⟩
  · exact ⟨42, 54, by decide, by decide, p9444714946942734434303⟩
  · exact ⟨25, 74, by decide, by decide, p18889465931478547300351⟩
  · exact ⟨15, 24, by decide, by decide, p151115727451828630028287⟩
  · exact ⟨51, 60, by decide, by decide, p604461754634010166820863⟩
  · exact ⟨37, 56, by decide, by decide, p2417851567171526872530943⟩
  · exact ⟨18, 65, by decide, by decide, p9671369663428885978284031⟩
  · exact ⟨24, 77, by decide, by decide, p38534510500216304926982143⟩
  · exact ⟨29, 86, by decide, by decide, p77371252455336266644324351⟩
  · exact ⟨8, 19, by decide, by decide, p618970019642690137449037567⟩
  · exact ⟨1, 16, by decide, by decide, p2475880078570760549798182909⟩
  · exact ⟨1, 76, by decide, by decide, p9903444756419316284869574653⟩
  · exact ⟨1, 28, by decide, by decide, p39614081257132168796503539709⟩
  · exact ⟨22, 44, by decide, by decide, p158456325028528657594897661951⟩
  · exact ⟨1, 20, by decide, by decide, p633825300114114700748350554109⟩
  · exact ⟨1, 8, by decide, by decide, p2535301200456458802993406410493⟩
  · exact ⟨16, 30, by decide, by decide, p10141204801825835211972551835647⟩
  · exact ⟨6, 46, by decide, by decide, p40564819207303340777525758394303⟩
  · exact ⟨1, 88, by decide, by decide, p162258967344203542046509285507069⟩
  · exact ⟨2, 12, by decide, by decide, p649037107316853453566312041148411⟩
  · exact ⟨1, 72, by decide, by decide, p2596148429262691447782378519396349⟩
  · exact ⟨2, 7, by decide, by decide, p10384593717069655257060992658440059⟩
  · exact ⟨1, 74, by decide, by decide, p41538374868259731562312492052905981⟩
  · exact ⟨2, 86, by decide, by decide, p166153499395743231657639615353847803⟩
  · exact ⟨1, 22, by decide, by decide, p664613997892457936451903530135977981⟩
  · exact ⟨2, 75, by decide, by decide, p2658455991569793966875751163398979579⟩
  · exact ⟨1, 6, by decide, by decide, p10633823966279326983230456482242756541⟩
  · exact ⟨1, 44, by decide, by decide, p42535295865117307932921808336784982013⟩
  · exact ⟨1, 28, by decide, by decide, p170141183460469231731687303715615670269⟩
  · exact ⟨2, 71, by decide, by decide, p680564733841876924565565973428713816059⟩
