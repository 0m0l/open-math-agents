import OMAReductions.R_oeis_a092878_R1
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @Deldor14
-- The initial finite construction and weight theory are adapted from @thesky1231,
-- merged sibling proofs/oeis-a092878.R1.H1.lean, Git blob b72051739fe0bc7778772bc85113f39a89531c32.
/-!
A uniform construction for the first sixteen million positive totient classes.
Write n = 1711c + 16b + r with r < 16 and b <= 106. The witness is
P^c * 65537^b * seed(r), where P = 65537 * 2^1695 + 1. Lucas's criterion
with base 3 certifies P. The completely additive weight below records
the class of each odd witness. The rational estimate at the end bounds
the product independently of the index.

The 65537 power construction and Shapiro's additive-height observation are
discussed in the problem's notes by @nijv and @perturbedmuffin.
-/

namespace OMA.R_oeis_a092878_R1_H2_R1
namespace TotientHeight


private def primeCost (p : ℕ) : ℕ :=
  if p ≤ 2 then 1
  else ((p - 1).primeFactorsList.attach.map (fun q => primeCost q.val)).sum
termination_by p
decreasing_by
  have hdiv := Nat.dvd_of_mem_primeFactorsList q.property
  have hpos : 0 < p - 1 := by omega
  have hle := Nat.le_of_dvd hpos hdiv
  omega

private def weight (n : ℕ) : ℕ := (n.primeFactorsList.map primeCost).sum

theorem weight_one : weight 1 = 0 := by simp [weight]

theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = primeCost p := by
  simp [weight, Nat.primeFactorsList_prime hp]

theorem weight_two : weight 2 = 1 := by
  rw [weight_prime Nat.prime_two, primeCost]
  decide

theorem weight_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weight (a * b) = weight a + weight b := by
  have h := ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map primeCost).sum_eq
  simpa [weight] using h

theorem weight_pow {a : ℕ} (ha : 0 < a) (e : ℕ) : weight (a ^ e) = e * weight a := by
  induction e with
  | zero => simp [weight_one]
  | succ e ih => rw [pow_succ, weight_mul (pow_pos ha _) ha, ih, Nat.succ_mul]

theorem weight_prime_prev {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    weight (p - 1) = weight p := by
  rw [weight_prime hp, primeCost]
  have h := hp.two_le
  simp [show ¬ p ≤ 2 by omega, weight]

/-- Taking a totient removes one unit of weight exactly for even inputs. -/
theorem weight_totient (n : ℕ) (hn : 0 < n) :
    weight n.totient + (if 2 ∣ n then 1 else 0) = weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · subst n; simp
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd one
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have smaller : m < p * m := by nlinarith [hp.two_le]
    have old := ih m smaller hm
    have phipos := Nat.totient_pos.mpr hm
    rw [weight_mul hp.pos hm]
    by_cases two : p = 2
    · subst p
      by_cases dm : 2 ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two dm, weight_mul (by decide) phipos]
        simp [dm, weight_two] at old ⊢
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two dm]
        simp [dm, weight_two] at old ⊢
        omega
    · have nd : ¬ 2 ∣ p := by
        intro d
        exact two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
      have dm : (2 ∣ p * m) ↔ 2 ∣ m := by simp [Nat.Prime.dvd_mul Nat.prime_two, nd]
      rw [if_congr dm rfl rfl]
      by_cases div : p ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd hp div, weight_mul hp.pos phipos]
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp div,
          weight_mul (by have := hp.two_le; omega) phipos, weight_prime_prev hp two]
        omega

theorem even_class (n : ℕ) (hn : 0 < n) (he : Even n) :
    0 < weight n ∧ Nat.totient^[weight n - 1] n = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases two : n = 2
    · subst n; simp [weight_two]
    have above : 2 < n := by obtain ⟨r, hr⟩ := he; omega
    obtain ⟨pos, orbit⟩ := ih n.totient (Nat.totient_lt n (by omega))
      (Nat.totient_pos.mpr hn) (Nat.totient_even above)
    have step := weight_totient n hn
    rw [if_pos he.two_dvd] at step
    refine ⟨by omega, ?_⟩
    rw [show weight n - 1 = (weight n.totient - 1) + 1 by omega,
      Function.iterate_succ_apply]
    exact orbit

theorem odd_class (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    Nat.totient^[weight n] n = 2 := by
  have large : 2 < n := by obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨pos, orbit⟩ := even_class n.totient (Nat.totient_pos.mpr (by omega))
    (Nat.totient_even large)
  have step := weight_totient n (by omega)
  rw [if_neg ho.not_two_dvd_nat] at step
  rw [show weight n = (weight n.totient - 1) + 1 by omega, Function.iterate_succ_apply]
  exact orbit


/-- A prime for which the totient has completely known factors. -/
private def blockPrime : ℕ := 65537 * 2 ^ 1695 + 1

private def repeatedSquare (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a % m
  | k + 1, a => repeatedSquare m k ((a * a) % m)

private theorem repeatedSquare_cast (m a k : ℕ) :
    (repeatedSquare m k a : ZMod m) = (a : ZMod m) ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => simp [repeatedSquare, ZMod.natCast_mod]
  | succ k ih =>
    rw [repeatedSquare, ih, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, pow_succ']

set_option maxRecDepth 5000 in
private theorem half_check :
    repeatedSquare blockPrime 1694 ((3 ^ 65537) % blockPrime) = blockPrime - 1 := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem other_check : repeatedSquare blockPrime 1695 3 % blockPrime ≠ 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem block_prime : blockPrime.Prime := by
  have fac : blockPrime - 1 = 65537 * 2 ^ 1695 := Nat.add_sub_cancel _ _
  have half := congrArg (fun v : ℕ => (v : ZMod blockPrime)) half_check
  change (repeatedSquare _ _ _ : ZMod blockPrime) = _ at half
  rw [repeatedSquare_cast, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul] at half
  have pos : 1 ≤ blockPrime := by simp [blockPrime]
  rw [Nat.cast_sub pos, ZMod.natCast_self, Nat.cast_one, zero_sub] at half
  have half' : (3 : ZMod blockPrime) ^ (65537 * 2 ^ 1694) = -1 := half
  have ha : (3 : ZMod blockPrime) ^ (blockPrime - 1) = 1 := by
    rw [fac, show 65537 * 2 ^ 1695 = (65537 * 2 ^ 1694) * 2 by rw [pow_succ, Nat.mul_assoc],
      pow_mul]
    rw [half']
    ring
  apply lucas_primality blockPrime 3 ha
  intro q hq hdiv
  rw [fac] at hdiv ⊢
  have qf : q = 65537 ∨ q = 2 := by
    rcases hq.dvd_mul.mp hdiv with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  rcases qf with rfl | rfl
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 65537)]
    intro bad
    have casted : (repeatedSquare blockPrime 1695 3 : ZMod blockPrime) = (1 : ℕ) :=
      (repeatedSquare_cast blockPrime 3 1695).trans bad
    have residues := (ZMod.natCast_eq_natCast_iff' _ _ _).mp casted
    exact other_check (residues.trans (Nat.mod_eq_of_lt (by decide : 1 < blockPrime)))
  · rw [show 65537 * 2 ^ 1695 / 2 = 65537 * 2 ^ 1694 by
          rw [show 2 ^ 1695 = 2 ^ 1694 * 2 by rw [pow_succ], ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (by decide)], half']
    intro bad
    have twoZero : (2 : ZMod blockPrime) = 0 := by linear_combination -bad
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp twoZero
    have big : 2 < blockPrime := by decide
    have h : blockPrime ∣ 2 := ⟨c, hc⟩
    exact (not_le.mpr big) (Nat.le_of_dvd (by decide) h)


private def seed (r : Fin 16) : ℕ :=
  ![1, 3, 5, 11, 17, 51, 85, 187, 257, 771, 1285, 2827, 4369, 13107, 21845, 48059] r

private theorem seed_facts (r : Fin 16) : Odd (seed r) ∧ weight (seed r) = r.val ∧
    3 * seed r < 5 * 2 ^ r.val := by
  fin_cases r <;> decide +kernel

private theorem weight_fermat : weight 65537 = 16 := by
  rw [← weight_prime_prev (by norm_num : Nat.Prime 65537) (by decide),
    show 65537 - 1 = 2 ^ 16 by decide, weight_pow (by decide), weight_two]

set_option maxRecDepth 10000 in
private theorem weight_block : weight blockPrime = 1711 := by
  rw [← weight_prime_prev block_prime (by decide), show blockPrime - 1 = 65537 * 2 ^ 1695
    from Nat.add_sub_cancel _ _, weight_mul (by decide) (by positivity),
    weight_fermat, weight_pow (by decide), weight_two]

private theorem growth (t : ℕ) (ht : t < 10000) : ((60001 / 60000 : ℚ) ^ t) * (5 / 3) < 2 := by
  let A : ℚ := 60001 / 60000
  have reserve (k : ℕ) : k ≤ 10000 → A ^ k * (60001 - (k : ℚ)) ≤ 60001 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have hk0 : (0 : ℚ) ≤ k := by positivity
      have step : A * (60000 - (k : ℚ)) ≤ 60001 - k := by
        dsimp [A]
        linarith
      calc A ^ (k + 1) * (60001 - ((k + 1 : ℕ) : ℚ)) =
          A ^ k * (A * (60000 - k)) := by push_cast; ring
        _ ≤ A ^ k * (60001 - k) := mul_le_mul_of_nonneg_left step (by dsimp [A]; positivity)
        _ ≤ 60001 := h
  have h := reserve t ht.le
  change A ^ t * (5 / 3) < 2
  have small : (t : ℚ) ≤ 9999 := by exact_mod_cast (show t ≤ 9999 by omega)
  have positive : 0 ≤ A ^ t := by dsimp [A]; positivity
  nlinarith [mul_nonneg positive (sub_nonneg.mpr small)]

set_option maxRecDepth 10000 in
/-- A certificate for every height in the stated interval. The two block
sizes are 1711 and 16; the last factor supplies the residue modulo sixteen. -/
theorem covered (n : ℕ) (hn : 1 ≤ n) (limit : n ≤ 16000000) :
    ∃ m : ℕ, Odd m ∧ Nat.totient^[n] m = 2 ∧ m < 2 ^ (n + 1) := by
  let c := n / 1711
  let b := n % 1711 / 16
  let r : Fin 16 := ⟨n % 1711 % 16, by omega⟩
  have decomp : 1711 * c + 16 * b + r.val = n := by dsimp [c, b, r]; omega
  have count : c + b < 10000 := by dsimp [c, b]; omega
  obtain ⟨oddSeed, seedWeight, smallSeed⟩ := seed_facts r
  have seedPos : 0 < seed r := by obtain ⟨u, hu⟩ := oddSeed; omega
  have blockPos : 0 < blockPrime := block_prime.pos
  let m := blockPrime ^ c * 65537 ^ b * seed r
  have oddBlock : Odd blockPrime := ⟨65537 * 2 ^ 1694, by
    unfold blockPrime
    rw [show 2 ^ 1695 = 2 ^ 1694 * 2 by rw [pow_succ]]
    ring⟩
  have oddM : Odd m := (oddBlock.pow.mul (show Odd (65537 : ℕ) by decide).pow).mul oddSeed
  have weightM : weight m = n := by
    dsimp [m]
    rw [weight_mul (by positivity) seedPos, weight_mul (pow_pos blockPos _) (by positivity),
      weight_pow blockPos, weight_pow (by decide), weight_block, weight_fermat, seedWeight]
    omega
  have large : 1 < m := by
    by_contra! low
    have notZero : m ≠ 0 := by obtain ⟨v, hv⟩ := oddM; omega
    have eq : m = 1 := by omega
    rw [eq, weight_one] at weightM
    omega
  refine ⟨m, oddM, weightM ▸ odd_class m large oddM, ?_⟩
  let A : ℚ := 60001 / 60000
  have ratioP : (blockPrime : ℚ) ≤ 2 ^ (1711 : ℕ) * A := by
    have exactBound : 60000 * blockPrime ≤ 60001 * 2 ^ 1711 := by decide +kernel
    have bound : 60000 * (blockPrime : ℚ) ≤ 60001 * (2 : ℚ) ^ 1711 := by exact_mod_cast exactBound
    dsimp [A]
    linarith only [bound]
  have ratioF : (65537 : ℚ) ≤ 2 ^ (16 : ℕ) * A := by norm_num [A]
  have ratioS : (seed r : ℚ) < (5 / 3 : ℚ) * 2 ^ r.val := by
    have bound : 3 * (seed r : ℚ) < 5 * (2 : ℚ) ^ r.val := by exact_mod_cast smallSeed
    linarith only [bound]
  have twoBlocks : (blockPrime : ℚ) ^ c * 65537 ^ b ≤ 2 ^ (1711 * c + 16 * b) * A ^ (c + b) := by
    calc (blockPrime : ℚ) ^ c * 65537 ^ b ≤ (2 ^ (1711 : ℕ) * A) ^ c * (2 ^ (16 : ℕ) * A) ^ b :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) ratioP _)
              (pow_le_pow_left₀ (by norm_num) ratioF _) (by positivity) (by dsimp [A]; positivity)
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring
  have finalBound : (blockPrime : ℚ) ^ c * 65537 ^ b * (seed r : ℚ) < 2 ^ (n + 1) := by
    calc (blockPrime : ℚ) ^ c * 65537 ^ b * (seed r : ℚ)
        ≤ (2 ^ (1711 * c + 16 * b) * A ^ (c + b)) * seed r :=
          mul_le_mul_of_nonneg_right twoBlocks (by positivity)
      _ < (2 ^ (1711 * c + 16 * b) * A ^ (c + b)) * ((5 / 3 : ℚ) * 2 ^ r.val) :=
          mul_lt_mul_of_pos_left ratioS (by dsimp [A]; positivity)
      _ = 2 ^ n * (A ^ (c + b) * (5 / 3)) := by rw [← decomp, pow_add]; ring
      _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          exact mul_lt_mul_of_pos_left (growth _ count) (by positivity)
  exact_mod_cast finalBound

end TotientHeight


-- New interval and proof by Deldor14; the preceding finite sibling is by thesky1231.
namespace ShapiroCoverage
open TotientHeight

private def A : ℚ := 65536/65535

private theorem growth {t : ℕ} (ht : t≤44032) : A^t<2 := by
  have reserve (k : ℕ) (hk : k≤1024) : A^k*(65536-(k:ℚ))≤65536 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have old := ih (by omega)
      have hk0 : 0≤(k:ℚ) := by positivity
      have step : A*(65535-(k:ℚ))≤65536-k := by
        dsimp [A]
        linarith
      calc A^(k+1)*(65536-((k+1:ℕ):ℚ)) = A^k*(A*(65535-(k:ℚ))) := by push_cast;ring
           _ ≤ A^k*(65536-k) := mul_le_mul_of_nonneg_left step (by unfold A;positivity)
           _ ≤ _ := old
  have bound : A^1024≤(64/63:ℚ) := by
    have r := reserve 1024 (by decide)
    norm_num only [Nat.cast_ofNat] at r
    linarith
  calc A^t ≤ A^(1024*43:ℕ) := pow_le_pow_right₀ (by norm_num [A]) ht
       _ = (A^1024)^43 := pow_mul _ _ _
       _ ≤ (64/63:ℚ)^43 := pow_le_pow_left₀ (by unfold A;positivity) bound _
       _ < 2 := by norm_num

set_option maxRecDepth 10000 in
/-- Above the old cutoff we can discard the small seed altogether: replacing up
to fifteen blocks of weight 1711 makes the residual weight divisible by sixteen. -/
theorem beyond (n : ℕ) (hn : 16000000< n) (top : n≤72000000) :
    ∃ m : ℕ, Odd m ∧ Nat.totient^[n] m=2 ∧ m<2^(n+1) := by
  let c₀ := n/1711
  let d := (c₀+n)%16
  let c := c₀-d
  let b := (n-1711*c)/16
  have cpos : d≤ c₀ := by dsimp [d,c₀];omega
  have decomp : 1711*c+16*b=n := by dsimp [b,c,d,c₀] at *;omega
  have count : c+b≤44032 := by dsimp [b,c,d,c₀] at *;omega
  let m := blockPrime^c*65537^b
  have hp := block_prime.pos
  have wF : weight 65537=16 := by
    rw [←weight_prime_prev (by norm_num : Nat.Prime 65537) (by decide),
      show 65537-1=2^16 by decide,weight_pow (by decide),weight_two]
  have wP : weight blockPrime=1711 := by
    rw [←weight_prime_prev block_prime (by decide),show blockPrime-1=65537*2^1695 from Nat.add_sub_cancel _ _,
      weight_mul (by decide) (by positivity),wF,weight_pow (by decide),weight_two]
  have wm : weight m=n := by
    dsimp [m]
    rw [weight_mul (pow_pos hp _) (by positivity),weight_pow hp,weight_pow (by decide),wP,wF]
    omega
  have ho : Odd blockPrime := ⟨65537*2^1694,by unfold blockPrime;rw [show 2^1695=2^1694*2 by rw [pow_succ]];ring⟩
  have om : Odd m := ho.pow.mul (show Odd (65537:ℕ) by decide).pow
  have hm : 1< m := by
    have pos : 0< m := by obtain ⟨v,hv⟩ := om;omega
    by_contra! h
    have one : m=1 := by omega
    rw [one,weight_one] at wm
    omega
  refine ⟨m,om,wm ▸ odd_class m hm om,?_⟩
  have rP : (blockPrime:ℚ)≤2^(1711:ℕ)*A := by
    unfold blockPrime A
    push_cast
    rw [show (1711:ℕ)=1695+16 by decide,pow_add]
    have lower : (65535:ℚ) ≤ 2^1695 := by
      calc (65535:ℚ) ≤ 2^(16:ℕ) := by norm_num
           _ ≤ 2^1695 := pow_le_pow_right₀ (by norm_num) (by decide)
    norm_num only [show (2:ℚ)^(16:ℕ)=65536 by norm_num]
    generalize (2:ℚ)^1695 = u at lower ⊢
    change 65537*u+1 ≤ u*65536*(65536/65535)
    rw [mul_div_assoc' (u*65536) 65536 65535]
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<65535)).2
    linarith only [lower]
  have rF : (65537:ℚ)≤2^(16:ℕ)*A := by norm_num [A]
  have mulBound : (blockPrime:ℚ)^c*65537^b≤2^n*A^(c+b) := by
    calc _ ≤ (2^(1711:ℕ)*A)^c*(2^(16:ℕ)*A)^b :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) rP _) (pow_le_pow_left₀ (by norm_num) rF _)
              (by positivity) (by unfold A;positivity)
         _ = _ := by rw [←decomp,mul_pow,mul_pow,←pow_mul,←pow_mul,pow_add,pow_add];ring
  have finalBound : (blockPrime:ℚ)^c*65537^b<2^(n+1) := by
    rw [pow_succ]
    exact mulBound.trans_lt (mul_lt_mul_of_pos_left (growth count) (by positivity))
  exact_mod_cast finalBound

theorem through_72_million (n : ℕ) (hn : 1≤ n) (top : n≤72000000) :
    ∃ m : ℕ, Odd m ∧ Nat.totient^[n] m=2 ∧ m<2^(n+1) := by
  by_cases small : n≤16000000
  · exact covered n hn small
  · exact beyond n (by omega) top

end ShapiroCoverage
namespace ShapiroObstruction
open TotientHeight

/-- Two to the additive weight is the least possible size, attained by powers of two. -/
theorem power_le (n : ℕ) (hn : 0< n) : 2^weight n≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · simp [one,weight_one]
    by_cases prime : n.Prime
    · by_cases two : n=2
      · simp [two,weight_two]
      have h := ih (n-1) (by omega) (by omega)
      rw [weight_prime_prev prime two] at h
      omega
    obtain ⟨p,hp,m,em⟩ := Nat.exists_prime_and_dvd one
    have mp : 0< m := by
      by_contra! h
      have zero : m=0 := by omega
      rw [zero,Nat.mul_zero] at em
      omega
    have mt : 1< m := by
      by_contra! hh
      have h : m=1 := by omega
      simp [h] at em
      exact prime (em ▸ hp)
    have a := ih p (by nlinarith [hp.pos]) hp.pos
    have b := ih m (by nlinarith [hp.two_le]) mp
    rw [em,weight_mul hp.pos mp,pow_add]
    exact Nat.mul_le_mul a b

private theorem factor_bounds (B : ℕ) (ps : List ℕ)
    (all : ∀ p∈ps, p.Prime ∧ p≠2 ∧ p≤ B) :
    (B+ps.length)*2^(ps.map primeCost).sum≤ B*ps.prod ∧
    (ps.map primeCost).sum≤ ps.length*Nat.log 2 B := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨hp,odd,small⟩ := all p (by simp)
    obtain ⟨old,oldSum⟩ := ih (fun q hq => all q (List.mem_cons_of_mem _ hq))
    have pp := hp.two_le
    have low := power_le (p-1) (by omega)
    rw [weight_prime_prev hp odd,weight_prime hp] at low
    have e : 2^primeCost p+1≤ p := by omega
    have sz : 2^primeCost p≤ B := by omega
    have sh := Nat.le_log_of_pow_le (by decide : 1<2) sz
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.prod_cons,pow_add]
    constructor
    · have h : (B+(tail.length+1))*2^primeCost p≤(B+tail.length)*p := by
        calc _ ≤ (B+tail.length)*(2^primeCost p+1) := by nlinarith
             _ ≤ _ := Nat.mul_le_mul_left _ e
      calc _ = ((B+(tail.length+1))*2^primeCost p)*2^(tail.map primeCost).sum := by ring
           _ ≤ ((B+tail.length)*p)*2^(tail.map primeCost).sum := Nat.mul_le_mul_right _ h
           _ = p*((B+tail.length)*2^(tail.map primeCost).sum) := by ring
           _ ≤ p*(B*tail.prod) := Nat.mul_le_mul_left _ old
           _ = _ := by ring
    · rw [Nat.add_mul,one_mul]
      omega

private theorem fixed_zero (t : ℕ) : Nat.totient^[t] 0=0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Function.iterate_succ_apply] using ih

private theorem fixed_one (t : ℕ) : Nat.totient^[t] 1=1 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Function.iterate_succ_apply] using ih

private theorem unique_time {m a b : ℕ} (ha : Nat.totient^[a] m=2)
    (hb : Nat.totient^[b] m=2) : a=b := by
  have forbid (u v : ℕ) (lt : u< v) (hu : Nat.totient^[u] m=2) (hv : Nat.totient^[v] m=2) : False := by
    obtain ⟨k,ek⟩ : ∃ k : ℕ, v=(k+1)+u := ⟨v-u-1,by omega⟩
    rw [ek,Function.iterate_add_apply,hu,Function.iterate_succ_apply] at hv
    have h2 : Nat.totient 2=1 := by decide
    rw [h2,fixed_one] at hv
    omega
  by_contra! h
  rcases lt_or_gt_of_ne h with h|h
  · exact forbid a b h ha hb
  · exact forbid b a h hb ha

/-- Any efficient witness supported on primes at most B has class strictly
below B times the integer binary logarithm of B. -/
theorem smooth_height {m n B : ℕ} (B3 : 3≤ B) (orb : Nat.totient^[n] m=2)
    (eff : m<2^(n+1)) (smooth : ∀ p, p.Prime → p∣m → p≤ B) : n< B*Nat.log 2 B := by
  have big : 1< m := by
    by_contra! sm
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · rw [fixed_zero] at orb;omega
    · rw [fixed_one] at orb;omega
  have odd : Odd m := by
    rcases Nat.even_or_odd m with he|ho
    · exact False.elim (Nat.not_lt_of_ge (OMA.R_oeis_a092878_R1.even_class_lower n m he orb) eff)
    · exact ho
  have wt := unique_time (odd_class m big odd) orb
  have bounds := factor_bounds B m.primeFactorsList (by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have dvd := Nat.dvd_of_mem_primeFactorsList hp
    exact ⟨pr,by rintro rfl;exact odd.not_two_dvd_nat dvd,smooth p pr dvd⟩)
  rw [Nat.prod_primeFactorsList (by omega : m≠0)] at bounds
  change (B+m.primeFactorsList.length)*2^(weight m)≤ B*m ∧ weight m≤_ at bounds
  rw [wt] at bounds
  obtain ⟨H,S⟩ := bounds
  have len : m.primeFactorsList.length< B := by
    by_contra! h
    have mult := Nat.mul_le_mul_right (2^n) (show 2*B≤ B+m.primeFactorsList.length by omega)
    have strict := Nat.mul_lt_mul_of_pos_left eff (by omega : 0< B)
    rw [pow_succ] at strict
    nlinarith only [H,mult,strict]
  have logpos : 1≤ Nat.log 2 B := Nat.le_log_of_pow_le (by decide) (by omega)
  exact lt_of_le_of_lt S (Nat.mul_lt_mul_of_pos_right len logpos)

/-- Consequently every efficient witness of sufficiently high class needs
a prime factor beyond any prescribed cutoff B. -/
theorem large_factor {m n B : ℕ} (B3 : 3≤ B) (large : B*Nat.log 2 B≤ n)
    (orb : Nat.totient^[n] m=2) (eff : m<2^(n+1)) : ∃ p : ℕ, p.Prime ∧ p∣m ∧ B< p := by
  by_contra! none
  exact Nat.not_lt_of_ge large (smooth_height B3 orb eff (by intro p hp hd;exact none p hp hd))

end ShapiroObstruction

open TotientHeight ShapiroObstruction

/-- Least odd integer of weight h. It is always at most 3^h. -/
private noncomputable def seedMin (h : ℕ) := sInf {m : ℕ | Odd m ∧ weight m=h}

private theorem seed_spec (h : ℕ) : Odd (seedMin h) ∧ weight (seedMin h)=h := by
  have w3 : weight 3=1 := (weight_prime_prev (p:=3) (by decide) (by decide)).symm.trans weight_two
  apply Nat.sInf_mem (s:={m : ℕ | Odd m ∧ weight m=h})
  exact ⟨3^h,(show Odd (3:ℕ) by decide).pow,by rw [weight_pow (by decide),w3,mul_one]⟩

private def Direct (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ Odd p ∧ weight p=n ∧ p<2^(n+1)
private def Candidate (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ 0< weight p ∧ weight p< n ∧ p<2^(weight p+1) ∧ n< p*Nat.log 2 p

private theorem wpos {x : ℕ} (big : 1< x) (odd : Odd x) : 0< weight x := by
  by_contra! h
  have zero : weight x=0 := by omega
  have eq := odd_class x big odd
  rw [zero,Function.iterate_zero_apply] at eq
  obtain ⟨k,hk⟩ := odd
  omega

/-- Necessity: the largest prime divisor of any non-prime witness passes the
candidate tests, and using the least residual of its weight can only improve the size. -/
theorem necessary_pair {n m : ℕ} (no : ¬Direct n) (odd : Odd m) (big : 1< m)
    (w : weight m=n) (size : m<2^(n+1)) :
    ∃ p : ℕ, Candidate n p ∧ p*seedMin (n-weight p)<2^(n+1) := by
  let p := m.primeFactors.max' (Nat.nonempty_primeFactors.mpr big)
  have mem : p∈m.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp,dvd,_⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨r,er⟩ := dvd
  have o : Odd p ∧ Odd r := Nat.odd_mul.mp (er ▸ odd)
  have p3 : 3≤ p := by have := hp.two_le;obtain ⟨j,hj⟩ := o.1;omega
  have rp : 1< r := by
    by_contra! small
    have r1 : r=1 := by obtain ⟨j,hj⟩ := o.2;omega
    have eq : m=p := by simpa [r1] using er
    exact no ⟨p,hp,o.1,eq ▸ w,eq ▸ size⟩
  have weights : weight p+weight r=n := by rw [←weight_mul hp.pos (by omega : 0< r),←er,w]
  have pay : p<2^(weight p+1) := by
    by_contra! h
    have lb := Nat.mul_le_mul h (power_le r (by omega))
    rw [←pow_add,show (weight p+1)+weight r=n+1 by omega,←er] at lb
    omega
  have orbit := odd_class m big odd
  rw [w] at orbit
  have large := smooth_height p3 orbit size (by
    intro q hq hdiv
    exact Finset.le_max' _ q ((Nat.mem_primeFactors_of_ne_zero (by omega : m≠0)).mpr ⟨hq,hdiv⟩))
  have wr := wpos rp o.2
  have minle : seedMin (n-weight p)≤ r :=
    Nat.sInf_le (s:={x : ℕ | Odd x ∧ weight x=n-weight p}) ⟨o.2,by omega⟩
  refine ⟨p,⟨hp,o.1,wpos (by omega) o.1,by omega,pay,large⟩,?_⟩
  exact (Nat.mul_le_mul_left p minle).trans_lt (er ▸ size)

/-- Prime supply: if no efficient prime has exactly the desired weight n, there
is a smaller-weight efficient odd prime whose size p satisfies n < p log₂ p. -/
def H1 : Prop := ∀ n : ℕ, 72000000< n → ¬Direct n → ∃ p : ℕ, Candidate n p

/-- Residual size: among the available candidates, one leaves enough room
for the smallest odd integer of the remaining, strictly smaller weight. -/
def H2 : Prop := ∀ n : ℕ, 72000000< n → ¬Direct n → (∃ p : ℕ, Candidate n p) →
  ∃ p : ℕ, Candidate n p ∧ p*seedMin (n-weight p)<2^(n+1)

theorem main : H1 → H2 → OMA.R_oeis_a092878_R1.H2 := by
  intro supply residual n hn
  by_cases small : n≤72000000
  · obtain ⟨m,_,orbit,size⟩ := ShapiroCoverage.beyond n hn small
    exact ⟨m,orbit,size⟩
  by_cases direct : Direct n
  · obtain ⟨p,hp,ho,w,size⟩ := direct
    exact ⟨p,w ▸ odd_class p hp.one_lt ho,size⟩
  obtain ⟨p,hp,size⟩ := residual n (by omega) direct (supply n (by omega) direct)
  obtain ⟨pr,po,pw,less,_⟩ := hp
  obtain ⟨so,sw⟩ := seed_spec (n-weight p)
  have sp : 0< seedMin (n-weight p) := by obtain ⟨k,hk⟩ := so;omega
  have wp : weight (p*seedMin (n-weight p))=n := by rw [weight_mul pr.pos sp,sw];omega
  have big : 1< p*seedMin (n-weight p) := by nlinarith [pr.two_le]
  have orbit := odd_class _ big (po.mul so)
  rw [wp] at orbit
  exact ⟨_,orbit,size⟩

end OMA.R_oeis_a092878_R1_H2_R1
