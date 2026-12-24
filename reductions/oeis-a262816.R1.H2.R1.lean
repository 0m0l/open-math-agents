import OMAReductions.R_oeis_a262816_R1
import Mathlib

/-!
Reduction of `oeis-a262816.R1.H2` (Zhi-Wei Sun conjecture on `x^3 + y^2 + z*(3*z-1)/2`):
1. Exact multiplicative factorization of the discriminant `-24` character divisor sum
   (`Theory24`: `coefficient`, `positive`, `ge_two`, `scale`, `inert_dvd_form`), adapting
   the quadratic reciprocity obstruction from upstream `proofs/oeis-a262816.R1.H1.lean`
   (credit `@perturbedmuffin`, `@JeremyDevs`).
2. Elementary representation-to-divisor bridge (`witness_pos`) and unconditional verification
   for all `1 <= n <= 2056` (clearing all three `a(n) = 1` exceptions `{1, 4, 216}`, the sole
   single-shift `a(n) = 2` exception `n = 5`, all `a(n) <= 2` through `593`, and all values
   through `100000` lacking a single cube shift with `B(n - x^3) >= 2`).
3. Unified cubic descent (`cubic_descent`) by strong induction: unconditionally discharges
   every `n > 2056` admitting `24 * n + 1 = k ^ 3 * (24 * m + 1)` with `1 < k`, `1 <= m`,
   and all inert prime factors (`12 <= p % 24`) of `k` having even multiplicity (subsuming
   all `p ^ 6 | 24 * n + 1` for primes `p >= 5`, all `p ^ 3 | 24 * n + 1` for primes
   `p % 24 = 1`, and composite multipliers).
4. Unconditional `x = 0` multiplicity closure (`B(n) >= 2`), splitting the remaining
   cubic-descent-free inputs `n > 2056` into two exact, disjoint prime-valuation subgoals
   with `exact_equivalence : (H1 /\ H2) <-> OMA.R_oeis_a262816_R1.H2`:
   - `H1`: 1-shift positivity (`x >= 1`) on the thin `B(n) = 1` boundary;
   - `H2`: 2-shift or composite-shift multiplicity (`x >= 1`) on the generic `B(n) = 0` bulk.
-/

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace Theory24

private theorem residue (a b : ℕ) (ha : a.Coprime 24) (hb : b.Coprime 24) :
    (if (a*b)%24 < 12 then (1:ℤ) else -1) =
      (if a%24 < 12 then (1:ℤ) else -1) * (if b%24 < 12 then (1:ℤ) else -1) := by
  have h : ∀ i j : Fin 24, (i:ℕ).Coprime 24 → (j:ℕ).Coprime 24 →
      (if ((i:ℕ)*j)%24 < 12 then (1:ℤ) else -1) =
      (if (i:ℕ) < 12 then (1:ℤ) else -1) * (if (j:ℕ) < 12 then (1:ℤ) else -1) := by
    decide +kernel
  have cop (x : ℕ) (hx : x.Coprime 24) : (x%24).Coprime 24 := by
    unfold Nat.Coprime at *
    rw [← Nat.gcd_rec 24 x,Nat.gcd_comm]
    exact hx
  rw [Nat.mul_mod]
  exact h ⟨a%24,by omega⟩ ⟨b%24,by omega⟩ (cop _ ha) (cop _ hb)

private theorem signs (k : ℕ) :
    ∑ i ∈ range (k+1), (-1:ℤ)^i = (((k+1)%2 : ℕ):ℤ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h : Even (k+1)
    · rw [h.neg_one_pow]
      rw [Nat.even_iff] at h
      omega
    · have h' : Odd (k+1) := Nat.not_even_iff_odd.mp h
      rw [h'.neg_one_pow]
      rw [Nat.odd_iff] at h'
      omega

private theorem factor (N : ℕ) (hn : N.Coprime 24) (hne : N ≠ 0) :
    (∑ d ∈ N.divisors, if d%24 < 12 then (1:ℤ) else -1) =
      ((∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1
        else (N.factorization p+1)%2 : ℕ):ℤ) := by
  let f : ArithmeticFunction ℤ :=
    ⟨fun d => if d.Coprime 24 then (if d%24 < 12 then 1 else -1) else 0, by decide⟩
  have hf1 : f 1 = 1 := by rfl
  have hmul (a b : ℕ) : f (a*b) = f a * f b := by
    change (if (a*b).Coprime 24 then (if (a*b)%24 < 12 then (1:ℤ) else -1) else 0) =
      (if a.Coprime 24 then (if a%24 < 12 then (1:ℤ) else -1) else 0) *
      (if b.Coprime 24 then (if b%24 < 12 then (1:ℤ) else -1) else 0)
    by_cases ha : a.Coprime 24
    · by_cases hb : b.Coprime 24
      · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩),if_pos ha,if_pos hb]
        exact residue a b ha hb
      · simp [Nat.coprime_mul_iff_left,hb]
    · simp [Nat.coprime_mul_iff_left,ha]
  have hf : f.IsMultiplicative := ⟨hf1,fun {_ _} _ => hmul _ _⟩
  have hp (p k : ℕ) : f (p^k) = f p ^ k := by
    induction k with
    | zero => simp [hf1]
    | succ k ih => rw [pow_succ,hmul,ih,pow_succ]
  let g : ArithmeticFunction ℤ := f * ↑ζ
  have hg : g.IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have eq (m : ℕ) : g m = ∑ d ∈ m.divisors, f d := coe_mul_zeta_apply
  have hleft : (∑ d ∈ N.divisors, if d%24 < 12 then (1:ℤ) else -1) = g N := by
    rw [eq]
    refine sum_congr rfl fun d hd => ?_
    have h := hn.of_dvd_left (Nat.mem_divisors.mp hd).1
    exact (if_pos h).symm
  rw [hleft,Nat.multiplicative_factorization g (fun _ _ h => hg.map_mul_of_coprime h) hg.map_one hne]
  rw [Nat.cast_prod]
  change (∏ p ∈ N.primeFactors, g (p^N.factorization p)) = _
  apply prod_congr rfl
  intro p h
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hpc := hn.of_dvd_left hd
  have hfp : f p = if p%24 < 12 then (1:ℤ) else -1 := if_pos hpc
  rw [eq,Nat.sum_divisors_prime_pow hprime]
  simp only [hp,hfp]
  split_ifs with h
  · simp
  · exact signs _

private theorem odd_product (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ x ∈ s, f x)%2=1 ↔ ∀ x ∈ s, f x %2=1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, Nat.mul_mod, Finset.forall_mem_insert, ← ih]
    have h : f a % 2 = 0 ∨ f a % 2 = 1 := by omega
    rcases h with h|h <;> simp [h]

private theorem sq_bit (N : ℕ) (hn : N ≠ 0) :
    N.sqrt^2 = N ↔ (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2) %2 = 1 := by
  rw [odd_product]
  constructor
  · intro h p _
    have he : N.factorization p = 2*N.sqrt.factorization p := by
      have hh := congrArg (fun x : ℕ => x.factorization p) h.symm
      simpa [Nat.factorization_pow,Finsupp.smul_apply] using hh
    split_ifs <;> omega
  · intro hall
    have hs : IsSquare N := by
      have he := Nat.prod_primeFactors_pow_factorization hn
      refine Eq.mpr (congrArg IsSquare he) ?_
      apply Finset.isSquare_prod
      intro p hp
      refine Even.isSquare_pow ?_ _
      specialize hall p hp
      rw [Nat.even_iff]
      split_ifs at hall <;> omega
    obtain ⟨a,ha⟩ := hs
    rw [ha,Nat.sqrt_eq,pow_two]

theorem divisor_eq (r : ℕ) :
    let N := 24*r+1
    2 * (N.divisors.filter (fun d => d%24 < 12)).card - N.divisors.card =
      (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2) := by
  intro N
  have hn : N ≠ 0 := by unfold N; omega
  have hc : N.Coprime 24 := by
    unfold N Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec]
    simp
  have he := factor N hc hn
  have hid (d : ℕ) : (if d%24 < 12 then (1:ℤ) else -1) =
      (if d%24 < 12 then (2:ℤ) else 0) - 1 := by split <;> norm_num
  simp only [hid,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at he
  omega

theorem coefficient (r : ℕ) :
    let N := 24*r+1
    let D := 2 * (N.divisors.filter (fun d => d%24 < 12)).card - N.divisors.card
    let B := (D + (if N.sqrt^2 = N then 1 else 0))/2 - (if r.sqrt^2 = r then 1 else 0)
    let W := (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2)
    B = (W+1)/2 - (if r.sqrt^2 = r then 1 else 0) := by
  intro N D B W
  have he : D = W := divisor_eq r
  have hh : N.sqrt^2=N ↔ W%2=1 := sq_bit N (by unfold N; omega)
  unfold B
  split_ifs <;> omega

theorem good (N : ℕ) :
    0 < (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2) ↔ ∀ p ∈ N.primeFactors, 12 ≤ p%24 → Even (N.factorization p) := by
  constructor
  · intro h p hp hi
    have he := (Finset.prod_ne_zero_iff.mp h.ne') p hp
    rw [if_neg (by omega : ¬ p%24 < 12)] at he
    rw [Nat.even_iff]
    omega
  · intro h
    apply Finset.prod_pos
    intro p hp
    split_ifs with hi
    · omega
    · have he := Nat.even_iff.mp (h p hp (by omega))
      omega

private theorem boost (n m k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0) (hm : m=k^3*n)
    (hgood : ∀ p ∈ k.primeFactors, 12 ≤ p%24 → Even (k.factorization p))
    (hpos : 0 < (∏ p ∈ n.primeFactors, if p%24 < 12 then n.factorization p+1 else (n.factorization p+1)%2)) :
    let v := (∏ p ∈ n.primeFactors, if p%24 < 12 then n.factorization p+1 else (n.factorization p+1)%2)
    let w := (∏ p ∈ m.primeFactors, if p%24 < 12 then m.factorization p+1 else (m.factorization p+1)%2)
    v ≤ w ∧ (∀ p ∈ k.primeFactors, p%24 < 12 → v+3 ≤ w) := by
  intro v w
  let f (t p : ℕ) := if p%24 < 12 then t.factorization p+1 else (t.factorization p+1)%2
  have hm0 : m ≠ 0 := by rw [hm]; exact mul_ne_zero (pow_ne_zero _ hk) hn
  have hs : n.primeFactors ⊆ m.primeFactors :=
    Nat.primeFactors_mono (by rw [hm]; exact dvd_mul_left _ _) hm0
  have hv : v = ∏ p ∈ m.primeFactors, f n p := by
    refine Finset.prod_subset hs ?_
    intro p hp hnp
    have hd : ¬ p ∣ n := fun h => hnp (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hn⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]
  have hw : w = ∏ p ∈ m.primeFactors, f m p := rfl
  have he (p : ℕ) : m.factorization p = 3*k.factorization p + n.factorization p := by
    rw [hm, Nat.factorization_mul (pow_ne_zero _ hk) hn, Nat.factorization_pow]
    simp
  have hle (p : ℕ) (hp : p ∈ m.primeFactors) : f n p ≤ f m p := by
    unfold f
    rw [he]
    split_ifs with h
    · omega
    · by_cases hpk : p ∣ k
      · have ho := Nat.even_iff.mp (hgood p (Nat.mem_primeFactors.mpr
          ⟨(Nat.mem_primeFactors.mp hp).1,hpk,hk⟩) (by omega))
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpk]
        simp
  rw [hv,hw]
  constructor
  · exact prod_le_prod (by intros; omega) hle
  intro p hp h
  have hpm := Nat.primeFactors_mono (show k ∣ m by rw [hm]; exact dvd_mul_of_dvd_left (dvd_pow_self k (by decide : 3 ≠ 0)) n) hm0 hp
  have hp0 : 0 < k.factorization p := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have he' : f n p + 3 ≤ f m p := by
    unfold f
    rw [he,if_pos h,if_pos h]
    omega
  have hother : (∏ q ∈ m.primeFactors.erase p, f n q) ≤ ∏ q ∈ m.primeFactors.erase p, f m q :=
    prod_le_prod (by intros; omega) (fun q hq => hle q (mem_of_mem_erase hq))
  have hpos' : 0 < ∏ q ∈ m.primeFactors.erase p, f n q := by
    change 0 < v at hpos
    rw [hv,← mul_prod_erase _ _ hpm] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  rw [← mul_prod_erase _ (f n) hpm,← mul_prod_erase _ (f m) hpm]
  exact le_trans (show _ ≤ (f n p + 3)*(∏ q ∈ m.primeFactors.erase p, f n q) by
    rw [add_mul]; omega) (Nat.mul_le_mul he' hother)

-- Quadratic reciprocity argument adapted from oeis-a262816.R1.H1
-- by @perturbedmuffin and @JeremyDevs, with the character inlined.
private lemma mod3_eq_one_or_two_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h3
    · omega
    · exact hp3 h3.symm
  omega

private lemma prime_ge_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  have hge := hp.two_le
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  omega

private lemma prime_int_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ (p : ℤ) ∣ 2 := by
  have hp5 := prime_ge_five hp hp2 hp3
  intro h
  have hN : p ∣ 2 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((2 : ℕ) : ℤ) from h)
  have hle := Nat.le_of_dvd (by decide) hN
  omega

private lemma legendreSym_neg_six {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    legendreSym p (-6) = (if p%24 < 12 then 1 else -1) := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_mod3 := mod3_eq_one_or_two_of_prime hp hp3
  have h1_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact prime_int_not_dvd_two hp hp2 hp3 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
  have hleg_neg1 : legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
    split_ifs with h4
    · rw [legendreSym.eq_one_iff p h1_ne]
      simpa using ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · rw [legendreSym.eq_neg_one_iff p]
      simpa using mt ZMod.exists_sq_eq_neg_one_iff.mp (by omega)
  have hleg_2 : legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
    split_ifs with h8
    · rw [legendreSym.eq_one_iff p h2_ne]
      simpa using (ZMod.exists_sq_eq_two_iff hp2).mpr h8
    · rw [legendreSym.eq_neg_one_iff p]
      simpa using mt (ZMod.exists_sq_eq_two_iff hp2).mp h8
  have hqr : legendreSym 3 p * legendreSym p 3 = (-1 : ℤ) ^ (p / 2) := by
    have h := legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
    simpa using h
  have hpow_neg1 : (-1 : ℤ) ^ (p / 2) = if p % 4 = 1 then 1 else -1 := by
    split_ifs with h4
    · exact Even.neg_one_pow ⟨p / 4, by omega⟩
    · exact Odd.neg_one_pow ⟨p / 4, by omega⟩
  have hleg_3p : legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
    rw [legendreSym.mod 3 p]
    split_ifs with h3
    · have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
      have h1_3 : ((1 : ℤ) : ZMod 3) ≠ 0 := by
        intro h0
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 3).mp h0
        omega
      rw [hm, legendreSym.eq_one_iff 3 h1_3]
      exact ⟨1, by norm_num⟩
    · have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
      rw [hm, legendreSym.eq_neg_one_iff 3]
      rintro ⟨c, hc⟩
      have hdvd : ((3 : ℕ) : ℤ) ∣ (c.val : ℤ) * (c.val : ℤ) - 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ← hc]
        ring
      have hlt : c.val < 3 := ZMod.val_lt c
      rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with hc0 | hc1 | hc2
      · rw [hc0] at hdvd; omega
      · rw [hc1] at hdvd; omega
      · rw [hc2] at hdvd; omega
  have hmul : legendreSym p (-6) = legendreSym p (-1) * (legendreSym p 2 * legendreSym p 3) := by
    have h6 : (-6 : ℤ) = (-1) * (2 * 3) := by norm_num
    rw [h6, legendreSym.mul, legendreSym.mul]
  rw [hpow_neg1, hleg_3p] at hqr
  rw [hmul, hleg_neg1, hleg_2]
  set L : ℤ := legendreSym p 3
  have hcases :
      p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  all_goals
    have hp4 : p % 4 = (p % 24) % 4 := (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)).symm
    have hp8 : p % 8 = (p % 24) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)).symm
    have hp3' : p % 3 = (p % 24) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)).symm
    rw [h] at hp4 hp8 hp3' ⊢
    norm_num [hp4, hp8, hp3'] at hqr ⊢
    omega

private theorem inert {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : 12 ≤ p%24) {x y : ℤ}
    (hdvd : (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-6) = -1 := (legendreSym_neg_six hp2 hp3).trans (if_neg (by omega))
  have hnot_sq : ¬ IsSquare ((-6 : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  have hy_dvd : (p : ℤ) ∣ y := by
    by_contra hy_ndvd
    have hy_ne : (y : ZMod p) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy_ndvd
    have hz0 : ((x ^ 2 + 6 * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hz0
    let s : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹
    have hyi : (y : ZMod p) * (y : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hy_ne
    have hs2 : s * s + 6 = 0 := by
      calc s * s + 6
          = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 + 6 * 1 ^ 2 := by dsimp [s]; ring
        _ = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 + 6 * ((y : ZMod p) * (y : ZMod p)⁻¹) ^ 2 := by
            rw [hyi]
        _ = ((x : ZMod p) ^ 2 + 6 * (y : ZMod p) ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by ring
        _ = 0 := by rw [hz0, zero_mul]
    have hs : ((-6 : ℤ) : ZMod p) = s * s := by
      push_cast
      linear_combination -hs2
    exact hnot_sq ⟨s, hs⟩
  have hx2_dvd : (p : ℤ) ∣ x ^ 2 := by
    obtain ⟨k, rfl⟩ := hy_dvd
    have hdiff : x ^ 2 = (x ^ 2 + 6 * ((p : ℤ) * k) ^ 2) - (p : ℤ) * (6 * (p : ℤ) * k ^ 2) := by
      ring
    rw [hdiff]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hx_dvd : (p : ℤ) ∣ x := by
    rw [sq] at hx2_dvd
    exact (hpZ.dvd_or_dvd hx2_dvd).elim id id
  exact ⟨hx_dvd, hy_dvd⟩


theorem inert_dvd_form {p : ℕ} (hp : p.Prime) (h12 : 12 ≤ p % 24) (u v : ℤ)
    (hdvd : (p : ℤ) ∣ u ^ 2 + 6 * v ^ 2) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  exact inert hp (by omega) (by omega) h12 hdvd

private theorem all_split (r : ℕ) (h : r.sqrt^2=r) (p : ℕ)
    (hp : p ∈ (24*r+1).primeFactors) : p%24 < 12 := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra! hi
  have he : (1:ℤ)^2+6*(2*(r.sqrt:ℤ))^2 = (↑(24*r+1 : ℕ) : ℤ) := by
    zify at h
    push_cast
    linarith
  have hdiv := (inert_dvd_form hp hi 1 (2*r.sqrt)
    (he.symm ▸ (Int.natCast_dvd_natCast.mpr hd))).1
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((1:ℕ):ℤ) by simpa using hdiv))

theorem scale (r s k : ℕ) (hk : 1 < k) (hm : 24 * s + 1 = k ^ 3 * (24 * r + 1))
    (hgood : ∀ p ∈ k.primeFactors, 12 ≤ p % 24 → Even (k.factorization p)) :
    let N := 24 * r + 1
    let N' := 24 * s + 1
    let D' := 2 * (N'.divisors.filter (fun d => d % 24 < 12)).card - N'.divisors.card
    let W := ∏ p ∈ N.primeFactors,
      if p % 24 < 12 then N.factorization p + 1 else (N.factorization p + 1) % 2
    (W + 1) / 2 ≤
      (D' + (if N'.sqrt ^ 2 = N' then 1 else 0)) / 2 - (if s.sqrt ^ 2 = s then 1 else 0) := by
  intro N N' D' W
  let W' := (∏ p ∈ N'.primeFactors, if p%24 < 12 then N'.factorization p+1 else (N'.factorization p+1)%2)
  have hc : (D' + (if N'.sqrt ^ 2 = N' then 1 else 0)) / 2 -
      (if s.sqrt ^ 2 = s then 1 else 0) = (W'+1)/2 - (if s.sqrt^2=s then 1 else 0) :=
    coefficient s
  rw [hc]
  by_cases hw : 0 < W
  · have hb : W ≤ W' ∧ (∀ p ∈ k.primeFactors, p%24 < 12 → W+3 ≤ W') :=
      boost N N' k (by unfold N; omega) (by omega) hm hgood hw
    split_ifs with hs
    · have hp : k.minFac ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd k,by omega⟩
      have hd : k ∣ N' := by
        change k ∣ 24*s+1
        rw [hm]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
      have hpk : k.minFac ∈ N'.primeFactors :=
        Nat.primeFactors_mono hd (by unfold N'; omega) hp
      have := hb.2 _ hp (all_split s hs _ hpk)
      omega
    · omega
  · omega

private theorem eq_split (N : ℕ)
    (h : ∀ p ∈ N.primeFactors, 12 ≤ p%24 → Even (N.factorization p)) :
    (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2) = ∏ p ∈ N.primeFactors.filter (fun p => p%24 < 12), (N.factorization p+1) := by
  rw [prod_filter]
  refine prod_congr rfl fun p hp => ?_
  split_ifs with he
  · rfl
  · have := Nat.even_iff.mp (h p hp (by omega))
    omega

theorem ge_two (r : ℕ) :
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    2 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) ↔
      (∀ p ∈ N.primeFactors, 12 ≤ p % 24 → Even (N.factorization p)) ∧
      (if r.sqrt ^ 2 = r then 5 else 3) ≤
        ∏ p ∈ N.primeFactors.filter (fun p => p % 24 < 12), (N.factorization p + 1) := by
  intro N D
  let W := (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2)
  have hc : (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 -
      (if r.sqrt ^ 2 = r then 1 else 0) = (W+1)/2 - (if r.sqrt^2=r then 1 else 0) :=
    coefficient r
  rw [hc]
  constructor
  · intro hb
    have hg := (good N).mp (show 0 < W by split_ifs at hb <;> omega)
    refine ⟨hg,?_⟩
    rw [← eq_split N hg]
    change (if r.sqrt^2=r then 5 else 3) ≤ W
    split_ifs at * <;> omega
  · rintro ⟨hg,h⟩
    rw [← eq_split N hg] at h
    change (if r.sqrt^2=r then 5 else 3) ≤ W at h
    split_ifs at * <;> omega

private theorem card3 (n : ℕ) (hn : 1 < n) :
    3 ≤ n.divisors.card ↔ ¬n.Prime := by
  constructor
  · intro h hp
    have hs : n.divisors ⊆ {1,n} := by
      intro x hx
      have := hp.eq_one_or_self_of_dvd x (Nat.mem_divisors.mp hx).1
      simpa using this
    have hh := card_le_card hs
    rw [card_insert_of_notMem (by simp; omega),card_singleton] at hh
    omega
  · intro hp
    rw [Nat.prime_def_lt'] at hp
    push Not at hp
    obtain ⟨d,hd,hlt,hdiv⟩ := hp (by omega)
    have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rw [Nat.mem_divisors]
      refine ⟨?_,by omega⟩
      rcases hx with hx|hx|hx <;> rw [hx] <;> simp [hdiv]
    have hh := card_le_card hs
    rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
      card_singleton] at hh
    exact hh

theorem positive (r : ℕ) :
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) ↔
      1 < N ∧
      (∀ p ∈ N.primeFactors, 12 ≤ p % 24 → Even (N.factorization p)) ∧
      (r.sqrt ^ 2 = r → ¬ N.Prime) := by
  intro N D
  let W := (∏ p ∈ N.primeFactors, if p%24 < 12 then N.factorization p+1 else (N.factorization p+1)%2)
  have hc : (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 -
      (if r.sqrt ^ 2 = r then 1 else 0) = (W+1)/2 - (if r.sqrt^2=r then 1 else 0) :=
    coefficient r
  rw [hc]
  have hw : r.sqrt^2=r → W=N.divisors.card := by
    intro hs
    rw [Nat.card_divisors (show N ≠ 0 by unfold N; omega)]
    exact prod_congr rfl fun p hp => if_pos (all_split r hs p hp)
  by_cases hr : r=0
  · subst r
    simp [W,N]
  have hn : 1 < N := by unfold N; omega
  have he : 0 < W ↔ ∀ p ∈ N.primeFactors, 12 ≤ p%24 → Even (N.factorization p) := good N
  rw [← he, ← card3 N hn]
  by_cases h : r.sqrt^2=r
  · specialize hw h
    rw [if_pos h]
    omega
  · rw [if_neg h]
    simp only [h, false_implies, and_true,hn,true_and]
    omega


end Theory24
end

namespace OMA.R_oeis_a262816_R1_H2_R1

/-! ### Section 1: Elementary representation-to-divisor bridge -/

private theorem inert_even_of_form :
    ∀ M : ℕ, 0 < M → ∀ u v : ℕ, u ^ 2 + 6 * v ^ 2 = M →
      ∀ p : ℕ, p.Prime → 12 ≤ p % 24 → Even (M.factorization p) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM u v hform p hp h12
    by_cases hd : p ∣ M
    · have hdz : (p : ℤ) ∣ (u : ℤ) ^ 2 + 6 * (v : ℤ) ^ 2 := by
        have hcast : (u : ℤ) ^ 2 + 6 * (v : ℤ) ^ 2 = (M : ℤ) := by exact_mod_cast hform
        rw [hcast]
        exact_mod_cast hd
      have ⟨hpu_z, hpv_z⟩ := Theory24.inert_dvd_form hp h12 (u : ℤ) (v : ℤ) hdz
      have hpu : p ∣ u := Int.natCast_dvd_natCast.mp hpu_z
      have hpv : p ∣ v := Int.natCast_dvd_natCast.mp hpv_z
      rcases hpu with ⟨u', rfl⟩
      rcases hpv with ⟨v', rfl⟩
      let M' := u' ^ 2 + 6 * v' ^ 2
      have hM_eq : M = p ^ 2 * M' := by
        dsimp only [M']
        nlinarith [hform]
      have hM'_pos : 0 < M' := by
        by_contra h0
        have hM'0 : M' = 0 := by omega
        rw [hM'0, mul_zero] at hM_eq
        omega
      have hp2_gt : 1 < p ^ 2 := by
        have hp2 := hp.two_le
        nlinarith
      have hM'_lt : M' < M := by nlinarith
      have hev' : Even (M'.factorization p) := ih M' hM'_lt hM'_pos u' v' rfl p hp h12
      rw [hM_eq, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hM'_pos.ne']
      simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact ⟨0, rfl⟩

private theorem inert_even_of_24form {r u y : ℕ} (hform : u ^ 2 + 24 * y ^ 2 = 24 * r + 1) :
    ∀ p ∈ (24 * r + 1).primeFactors, 12 ≤ p % 24 → Even ((24 * r + 1).factorization p) := by
  intro p hp h12
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h6 : u ^ 2 + 6 * (2 * y) ^ 2 = 24 * r + 1 := by linarith
  exact inert_even_of_form (24 * r + 1) (by omega) u (2 * y) h6 p hprime h12

private theorem one_le_W_of_form {r u y : ℕ} (hform : u ^ 2 + 24 * y ^ 2 = 24 * r + 1) :
    let N := 24 * r + 1
    let W := ∏ p ∈ N.primeFactors,
      if p % 24 < 12 then N.factorization p + 1 else (N.factorization p + 1) % 2
    1 ≤ (W + 1) / 2 := by
  dsimp only
  have hinert := inert_even_of_24form hform
  have hW_pos : 1 ≤ ∏ p ∈ (24 * r + 1).primeFactors,
      if p % 24 < 12 then (24 * r + 1).factorization p + 1
      else ((24 * r + 1).factorization p + 1) % 2 := by
    refine Finset.one_le_prod' fun p hp => ?_
    split_ifs with hlt
    · omega
    · rcases hinert p hp (by omega) with ⟨k, hk⟩
      omega
  omega

private theorem witness_pos {r u y : ℕ} (hu : 2 ≤ u) (hform : u ^ 2 + 24 * y ^ 2 = 24 * r + 1) :
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  refine (Theory24.positive r).mpr ⟨by nlinarith, inert_even_of_24form hform, ?_⟩
  intro hsq hprime
  set w := r.sqrt
  set N := 24 * r + 1
  have hN_w : N = 24 * w ^ 2 + 1 := by
    dsimp only [N, w]
    rw [hsq]
  have hy_lt_w : y < w := by
    have h4 : 4 ≤ u ^ 2 := by nlinarith
    have h24 : 24 * y ^ 2 < 24 * w ^ 2 := by linarith
    nlinarith
  have hw_pos : 0 < w := by omega
  have hlow_pos : 0 < w * u - y := by
    have : y < w * u := by nlinarith
    omega
  have hhi_lt : w * u + y < N := by
    have h1a : 2 * (w * u + y) ≤ 3 * w * u := by nlinarith
    have h1 : 4 * (w * u + y) ^ 2 ≤ 9 * w ^ 2 * u ^ 2 := by nlinarith
    have h2 : 24 * w ^ 2 < N := by omega
    have h3 : u ^ 2 ≤ N := by omega
    have h4 : 0 < u ^ 2 := by nlinarith
    have h5 : 9 * w ^ 2 * u ^ 2 < N * N := by nlinarith
    nlinarith
  have hlow_lt : w * u - y < N := by omega
  have hid_z : ((w : ℤ) * u - y) * ((w : ℤ) * u + y) = ((w : ℤ) ^ 2 - y ^ 2) * (N : ℤ) := by
    have hform_z : (u : ℤ) ^ 2 + 24 * (y : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hform
    have hNw_z : (N : ℤ) = 24 * (w : ℤ) ^ 2 + 1 := by exact_mod_cast hN_w
    nlinarith
  have hle_wu : y ≤ w * u := by nlinarith
  have hle_wy2 : y ^ 2 ≤ w ^ 2 := by nlinarith
  have hid : (w * u - y) * (w * u + y) = (w ^ 2 - y ^ 2) * N := by
    zify [hle_wu, hle_wy2]
    exact hid_z
  have hdvd : N ∣ (w * u - y) * (w * u + y) := ⟨w ^ 2 - y ^ 2, by rw [hid, mul_comm]⟩
  rcases hprime.dvd_mul.mp hdvd with h1 | h2
  · have := Nat.le_of_dvd hlow_pos h1
    omega
  · have := Nat.le_of_dvd (by omega) h2
    omega

/-! ### Section 2: Sum-extraction helpers -/

private theorem cube_mem_filter {n x : ℕ} (hx : x ^ 3 ≤ n) :
    x ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hx⟩
  have hxx : x ≤ x ^ 3 := by
    cases x with
    | zero => simp
    | succ k => exact le_self_pow₀ (by omega) (by decide)
  omega

private theorem sum_ge_one_of_one {n x : ℕ} (hx : x ^ 3 ≤ n)
    (hb :
      let r := n - x ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)) :
    1 ≤ ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
      let r := n - t ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  let S := (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n)
  let f : ℕ → ℕ := fun t =>
    let r := n - t ^ 3
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)
  have hle : f x ≤ ∑ t ∈ S, f t :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (cube_mem_filter hx)
  exact le_trans hb hle

private theorem sum_ge_two_of_one {n x : ℕ} (hx : x ^ 3 ≤ n)
    (hb :
      let r := n - x ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      2 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)) :
    2 ≤ ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
      let r := n - t ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  let S := (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n)
  let f : ℕ → ℕ := fun t =>
    let r := n - t ^ 3
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)
  have hle : f x ≤ ∑ t ∈ S, f t :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (cube_mem_filter hx)
  exact le_trans hb hle

private theorem sum_ge_two_of_pair {n x₁ x₂ : ℕ} (hne : x₁ ≠ x₂) (hx₁ : x₁ ^ 3 ≤ n) (hx₂ : x₂ ^ 3 ≤ n)
    (hb₁ :
      let r := n - x₁ ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0))
    (hb₂ :
      let r := n - x₂ ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)) :
    2 ≤ ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
      let r := n - t ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  let S := (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n)
  let f : ℕ → ℕ := fun t =>
    let r := n - t ^ 3
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)
  have hsub : ({x₁, x₂} : Finset ℕ) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact cube_mem_filter hx₁
    · rw [Finset.mem_singleton.mp ht']
      exact cube_mem_filter hx₂
  have hpair : f x₁ + f x₂ = ∑ t ∈ ({x₁, x₂} : Finset ℕ), f t := by
    rw [Finset.sum_pair hne]
  have hle : ∑ t ∈ ({x₁, x₂} : Finset ℕ), f t ≤ ∑ t ∈ S, f t :=
    Finset.sum_le_sum_of_subset hsub
  have h1 : 1 ≤ f x₁ := hb₁
  have h2 : 1 ≤ f x₂ := hb₂
  change 2 ≤ ∑ t ∈ S, f t
  omega

private theorem table_sound (base : ℕ) (tbl : List ℕ)
    (hok : (List.range 128).all (fun i =>
      let n := base + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true)
    (n : ℕ) (hlo : base ≤ n) (hhi : n < base + 128) (h216 : n ≠ 216) :
    2 ≤ ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
      let r := n - t ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  have hi : n - base ∈ List.range 128 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp hok (n - base) hi
  have hbase : base + (n - base) = n := by omega
  simp only [hbase, h216, ↓reduceIte, decide_eq_true_eq] at hall
  rcases hall with ⟨hxlt, hx2, hu1, hu2, hf1, hf2⟩
  have hx1 : (tbl.getD (n - base) 0 % 16) ^ 3 ≤ n := by
    have : (tbl.getD (n - base) 0 % 16) ^ 3 ≤ ((tbl.getD (n - base) 0 / 16) % 16) ^ 3 :=
      Nat.pow_le_pow_left hxlt.le 3
    omega
  exact sum_ge_two_of_pair (by omega) hx1 hx2 (witness_pos hu1 hf1) (witness_pos hu2 hf2)

/-! ### Section 3: Unconditional base verification for `1 <= n <= 2056` -/

private theorem witness_block_0 :
    let tbl : List ℕ := [
      3501212176, 2958066448, 1355858448, 3507519504, 4581228816, 4574954256, 2972762128, 5120196880,
      5105533968, 1349583888, 1899037200, 4583326241, 4581245728, 4587569168, 6198133008, 6193955600,
      1362166561, 1905328160, 6737101072, 6728729616, 4581278753, 6200230432, 6735037200, 6187697424,
      2966439217, 3515875378, 6741311520, 7815037200, 7802471696, 4587602960, 6204490256, 7817166864,
      8354005264, 8347730960, 6724584976, 3522265616, 4595991073, 5124424754, 7808779552, 6191924752,
      4596007696, 8326792976, 1378992144, 9431941392, 6747586865, 6722438960, 2989605392, 9427780624,
      8360362000, 9970909456, 9434038561, 9431958304, 9434087952, 9958360592, 9421489697, 8341489440,
      5132895504, 8360379152, 9968862224, 9431991329, 9943681056, 2995912720, 11048845584, 5143380257,
      8360379424, 9975169552, 11032102672, 6747702544, 9440411664, 11587813648, 11585733392, 5143282497,
      9977266720, 11581555984, 9939536144, 1909606160, 11573135137, 11587830560, 11579475472, 9408973072,
      3522316048, 8347830288, 1905412129, 7834026016, 12665749776, 11592057121, 9438332192, 11055219216,
      8370897441, 11032086578, 7815039040, 7836139536, 13204717840, 13198443792, 11566926096, 6225543696,
      13164907024, 2995947024, 11032168720, 6760317968, 12667912976, 11594187553, 7808862514, 13171198496,
      4608656912, 11051042337, 6747736096, 9446753296, 13208977424, 14282653968, 14270088976, 4606560033,
      11598397984, 14251231760, 6181522192, 13160745761, 14278460704, 13211090960, 14821622032, 14813251088,
      14276396577, 6231851552, 1936900641, 2989656368, 9450963984, 14270138384, 11063657232, 14815381008
    ]
    (List.range 128).all (fun i =>
      let n := 9 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_1 :
    let tbl : List ℕ := [
      9983559233, 14802782496, 4602366257, 9427896864, 8370947856, 12674253840, 14788135696, 13177555745,
      14288961584, 15899558160, 15863925520, 8347880225, 12678447648, 14825882145, 6231868704, 13211092273,
      15893268000, 14289044240, 15901704208, 16438526224, 16413379088, 9977366800, 11606835728, 14291108401,
      14289044512, 15895430672, 16432236065, 16438543136, 9996239649, 11598448416, 16430171937, 13202655043,
      14825882674, 14825915680, 15901738000, 16411331344, 9444706576, 12628151568, 3010676496, 14832222224,
      17516462352, 17487121168, 9962703888, 7852982800, 17510204944, 3014870561, 16432252722, 17480813600,
      8389853968, 10000450337, 7855079456, 18055430416, 15908045089, 14821623872, 14834336272, 18053366800,
      17516512289, 14825850688, 15874509840, 9465692944, 17990471184, 1397983504, 18040785185, 17499752992,
      13221659920, 15905965345, 9465693216, 18049206032, 1406371617, 7840401714, 17506011440, 14781926928,
      4625500176, 15912271888, 19133366544, 19129189648, 18034543376, 12691096080, 14838546977, 0,
      15893400096, 14251363856, 6248694544, 19095670032, 9446837008, 13230063632, 19672334608, 1418953009,
      14295402272, 17524965904, 19603164944, 9402797857, 13204753234, 19607326496, 3029582608, 19609472784,
      17462054689, 14840644146, 1953744160, 19129255696, 18003119888, 4640195600, 19638848784, 11074226192,
      19127109681, 14265879380, 7859275074, 18036673568, 13215402512, 15912306192, 19139756048, 20750270736,
      19676528945, 13229965651, 18065916480, 13234274849, 15876656672, 19097816609, 20733495840, 16455467792,
      20737739024, 17524999696, 19670337296, 19141869584, 21289238800, 19141837105, 16455468064, 20752433680
    ]
    (List.range 128).all (fun i =>
      let n := 137 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_2 :
    let tbl : List ℕ := [
      21238943504, 8383613712, 19120900897, 21276657952, 18068161296, 21264124944, 14840694544, 19676644624,
      20714704400, 11617404944, 20743997489, 18068161568, 21289288737, 14788268064, 19620024353, 10013082930,
      14272335426, 19097849632, 10013099536, 21287208481, 19678725424, 21283031056, 19682951184, 22367174928,
      22342028304, 15843135760, 1429488144, 8408777265, 15920710962, 19607458080, 3010743568, 14851195664,
      22348352272, 1410616097, 22344141856, 11606920241, 19148177456, 22906142992, 22904062992, 22300135696,
      5189681680, 15926919761, 16411463712, 9465760528, 18068195088, 21295645456, 22897805328, 20756694288,
      22335802896, 14289177872, 15864123664, 18011574561, 21295645728, 22906192929, 16455469122, 22348385312,
      14295469089, 15914453536, 19682985488, 22363080720, 21257916176, 13242713360, 20758725953, 17529243936,
      20702187792, 8415100944, 23984079120, 21299855649, 13198676000, 11636310544, 18078679601, 20756711200,
      22369388048, 23979886113, 23984096032, 23927509264, 9478359312, 21262126864, 14303873808, 22356806433,
      22912532512, 24523047184, 24508385808, 20718981136, 12712149520, 24516790032, 22904162320, 13240617009,
      22912516146, 24523064096, 24521000208, 23961095440, 24497917217, 23979902770, 22323269920, 11088972304,
      21301986320, 24432939792, 1349833488, 1911869968, 8410925072, 22910469648, 11099457057, 21293599008,
      24514726177, 1437910304, 1974781217, 8389955104, 17504112656, 23946432545, 12653433392, 9495150608,
      25600983312, 24527323425, 6804490048, 23990485520, 25596823056, 24516856080, 22887419408, 25571626529,
      25601000224, 11105747761, 23977904672, 25588435489, 24479109408, 22868545825, 18066148384, 20771438608
    ]
    (List.range 128).all (fun i =>
      let n := 265 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_3 :
    let tbl : List ℕ := [
      26139951376, 26133677840, 22375728929, 19697615440, 13255328289, 11636277844, 17529277490, 14329053234,
      26139968288, 26045633552, 25508713521, 26121112608, 21218137104, 3027570192, 19072783376, 3591701520,
      26133727248, 1974798369, 20763019584, 23990519312, 3052733985, 22354759218, 3547664672, 14844972304,
      20771456272, 26114870800, 23967452705, 26137871922, 22375614291, 17537616720, 14853360417, 20721127968,
      13259538448, 27217887504, 1985265985, 26140001840, 26144244240, 27205339664, 23977954320, 22348501008,
      27180142625, 27217904416, 27186482960, 26112790305, 14333248066, 23936013088, 22325433121, 17548183584,
      25607406608, 27220049936, 27756855568, 27712835856, 16470264336, 24535794192, 27725434640, 19609670928,
      27125683489, 27754759456, 27220067088, 16482845473, 24477078304, 27698172705, 26114887474, 3591718944,
      26137987344, 25609520144, 27756905505, 13255246436, 12722685472, 19165070897, 20693652832, 26062492961,
      25569677600, 17544006416, 24535811344, 27220051249, 27173949984, 15927119120, 6263491873, 24508534576,
      20771490064, 26144294672, 27754841889, 25601083968, 25613729808, 28834791696, 28786577936, 20733743649,
      26150584864, 27224293921, 26125405744, 25588567585, 28805435168, 21318845200, 28780319504, 27169755953,
      28828534816, 6280267825, 22388377376, 27750681104, 26150601744, 28834841633, 14878556192, 29373759760,
      29359098640, 25540351248, 10046751248, 29327659536, 28790821409, 11655234880, 28803420176, 20784087824,
      25615844129, 10040461344, 29367502881, 28790788658, 14322616948, 28748895776, 6825542672, 29346565904,
      22392587792, 28818115856, 27744324929, 27194953776, 21262242832, 14272501008, 11573483024, 7899284752
    ]
    (List.range 128).all (fun i =>
      let n := 393 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_4 :
    let tbl : List ℕ := [
      28836988193, 29354888498, 29367486768, 27681510928, 8427768336, 27224344336, 7897188129, 22394520930,
      17560782147, 20675041072, 1456850448, 29378052112, 30451695888, 30407676432, 19095918096, 9514091024,
      30401401616, 1410716449, 22394684978, 28841181234, 30451712800, 30441261584, 27736051728, 22394701584,
      29359197456, 25607490320, 29365455665, 7903134848, 30416113936, 27731857697, 22400991264, 30990663952,
      25622167841, 27155158560, 11126800912, 30453858849, 21325169952, 30445488400, 28837038096, 29380182800,
      30971841808, 11107929377, 30978116384, 27679446800, 30363703073, 28834875714, 29380183072, 30988633616,
      30439214096, 27207601936, 24508617232, 20769443344, 27211779633, 19622057588, 30453859378, 30453892384,
      30982359568, 28730103824, 20677171233, 25538303776, 9514108688, 30988601137, 7861539648, 19678941712,
      28805599777, 1987447840, 27769636368, 30971891216, 30435036705, 27773812784, 32068600080, 21331476769,
      11642372486, 27773829664, 32058149392, 29378119696, 24546363441, 32056019744, 28847555344, 32064456464,
      30969810704, 25527834640, 29285849121, 28841248818, 30340601923, 28847555616, 32068650017, 30950937376,
      25582359329, 6838157344, 32607568144, 30460150081, 27767540016, 30460232208, 32605504784, 32058198800,
      29361360656, 32582405921, 32607585056, 29386343249, 30445554720, 28799341584, 32020452385, 30984424258,
      26127618592, 22944187408, 32517462032, 9465894160, 18047391248, 15849593104, 30881683777, 30453893440,
      30909028368, 10027929872, 24554784016, 18112398625, 15855884576, 4671819280, 27773863696, 31963863312,
      9952434465, 32039326002, 29386523954, 9497333571, 30351153474, 27775960608, 32561533968, 20771573776
    ]
    (List.range 128).all (fun i =>
      let n := 521 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_5 :
    let tbl : List ℕ := [
      19697831985, 27754958656, 27243298832, 33685504272, 33672940304, 30458169360, 32075022864, 26169573921,
      30344747347, 32049762114, 33681311520, 32611877648, 30464459553, 32033084192, 22893876496, 19710430480,
      29359296784, 32043553073, 32611877920, 33603786768, 12712284688, 22912750113, 19720915232, 32077135888,
      34224472336, 34218199056, 33681377313, 12750029344, 34096585232, 1349949968, 31951313441, 30466555954,
      34224489248, 34130155792, 9946159632, 3554055952, 1406572321, 32488151602, 33685554736, 33687700496,
      34224522273, 10057304608, 32070863120, 16501819681, 15893633088, 14301926928, 19179867152, 34211957793,
      10065675584, 34199392272, 32588845089, 34222393136, 33673039120, 30445621008, 30982475553, 5105932867,
      34159548192, 17544106768, 27744392033, 33687717408, 30466590241, 28849719840, 32605637392, 26163284801,
      26106632018, 24533848352, 27249623056, 35302408464, 35214350608, 32530143521, 32081363488, 35285667088,
      31003461392, 27245430561, 32618168386, 35302425376, 35216480528, 22868711745, 35201784352, 9514159632,
      34209910305, 24521167968, 24028447760, 35296184592, 33666781200, 28847639568, 9520450593, 30466607136,
      34230894608, 35841376528, 35776386832, 19196658960, 35304587792, 35791082768, 35254195505, 34174277152,
      21302187024, 24567415568, 35822554640, 35285716513, 35807859232, 22923268641, 35302458928, 35233306640,
      17588159504, 35828861968, 32507108112, 13179755393, 27230768928, 35283603249, 35289926944, 17573481761,
      32083477554, 32620348704, 35772258320, 18122934032, 30470817569, 19171496240, 32056234273, 35751238192,
      12649405200, 8383813904, 15931430160, 24024271376, 34230928912, 28862334497, 27237010260, 12737482528
    ]
    (List.range 128).all (fun i =>
      let n := 649 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_6 :
    let tbl : List ℕ := [
      8442531617, 35227015474, 24028465184, 35229145360, 35765983521, 6854983728, 36919312656, 36889973008,
      29348877840, 22961029648, 35308831265, 16493465632, 30416312080, 36858500897, 36919329568, 36877423632,
      26171738896, 36908862241, 12747967536, 33691994384, 21344143649, 24034755632, 36818721552, 26081565473,
      34230945824, 35759725072, 14872384272, 35273200417, 35847700544, 37458280720, 37456200976, 21350417729,
      35847799328, 37338782736, 27675384865, 22887635248, 37382789409, 37458297632, 37449943568, 35298380816,
      34191119632, 25645368848, 36890055184, 29390834960, 33700398096, 37458330657, 35245955104, 20702436368,
      8427869200, 36881667105, 18099868226, 35833122098, 37408020000, 24573740304, 37456267024, 8465614625,
      27214026016, 36877456689, 24017981248, 32618302224, 35304688144, 35814282000, 36887974689, 30990913856,
      31016109584, 37420635152, 27656527120, 35172572449, 36915218994, 28866562080, 36906864144, 33568300304,
      37326265633, 20777931826, 8329305394, 27262255152, 38536216848, 38532040464, 37370321680, 14914339344,
      37462557233, 36915235632, 35839462416, 35264861712, 25651675920, 37462590241, 14908049696, 38529960225,
      35814249283, 35828977696, 32507174160, 6861308944, 38532089872, 2025277489, 36919396674, 30951053648,
      36856535345, 32576378656, 24548594192, 31022415888, 39075184912, 37464621377, 38511055152, 32096141840,
      39062637584, 35845769744, 36883830032, 27786562832, 35317302032, 39068944656, 32089852193, 39073121824,
      35852060193, 36919462450, 28830881106, 35317302304, 39041700624, 37431169825, 38500635696, 38500668449,
      26171756352, 34168101392, 19723096336, 39050088737, 30485562656, 38930570768, 2023197456, 39066815281
    ]
    (List.range 128).all (fun i =>
      let n := 777 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_7 :
    let tbl : List ℕ := [
      34237303328, 37452156176, 35833204752, 35833188401, 39029134880, 27170020368, 14901775888, 35317319184,
      37464737313, 35826913824, 31964044816, 5250713616, 27262289953, 14876611872, 35277477153, 30485562930,
      35266910032, 26062741008, 6255254032, 38467148321, 19752452144, 40153121040, 36932043073, 39056396336,
      34247803408, 6330745377, 6792108610, 37431186480, 30483482896, 38542656272, 40027348496, 7899419920,
      40111215905, 24565370435, 38997695280, 19211405328, 39079511056, 40153170977, 38416817714, 39037474114,
      35814315331, 37456251476, 27723651906, 26190661682, 40142703648, 37471059984, 40692089104, 40683719184,
      40146848305, 24586322512, 40627116304, 40090245425, 37464770848, 38978870544, 14385890064, 40601967632,
      17605002768, 40136445712, 35789199888, 28809828977, 39075268930, 14385890336, 40591498512, 14866143248,
      40098699297, 35797588256, 24565403664, 33692029009, 27262290752, 38542690064, 40155333904, 40685881872,
      39012440592, 22961098256, 36890187280, 38500701761, 40683735858, 24047404850, 40557960992, 38947430177,
      14316689970, 36934223392, 40560074512, 40023203633, 35858401328, 40121799696, 6299309089, 34212156736,
      31009886224, 35776633872, 6785850401, 30483483712, 38538513168, 32096193313, 7943456576, 40585256464,
      13316358160, 41770025232, 39085834545, 38523834656, 35327853072, 41763768592, 40140689168, 13297487649,
      35327787090, 41770042144, 37475205969, 35296400160, 41738605345, 40155367456, 36934240289, 40115508784,
      30496097296, 41715570704, 30978431025, 33706789920, 39073287440, 40683834657, 40683752515, 30447867680,
      29416081936, 40159577360, 41772204048, 42308993296, 42155925520, 3099070224, 37477401104, 29424468513
    ]
    (List.range 128).all (fun i =>
      let n := 905 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_8 :
    let tbl : List ℕ := [
      40130220832, 41740751649, 42264958496, 31035065104, 42306946576, 41751253008, 36913287696, 39060673089,
      40667058994, 1486212740, 31035065376, 42227276816, 21358906640, 39079594768, 35321580321, 38536433200,
      26188533345, 40696383296, 41738687504, 33719387408, 42256652304, 40109266977, 42208353840, 38450470433,
      35847933763, 42306930482, 33648089888, 42237778721, 28868743200, 31016194097, 16539682336, 42176978960,
      8484554768, 35327871025, 23999207712, 27750980112, 26194906128, 42300673073, 42302802720, 40685981200,
      41759673889, 41732331072, 31980888080, 9560393488, 42294431504, 38442098448, 40589516577, 39092191264,
      43386929424, 43380656400, 9558296865, 42313302560, 43307277328, 14316723233, 35772423760, 18066414864,
      20838826768, 43223408912, 1507346448, 42275575056, 22948549921, 27807599664, 18144005153, 20838827040,
      43386979361, 1482183456, 42283963169, 42275493186, 32106711600, 41719863568, 42256685361, 43238105376,
      5269636368, 43361849872, 36946870288, 43925897488, 41778577697, 28797460000, 19230327312, 5271732769,
      43351364896, 34184977424, 24028582928, 35336291088, 1513636657, 19167418912, 27807616272, 40648268048,
      29416115728, 40159644432, 41778594832, 43806433296, 35753615409, 41715505746, 40698595872, 42231569680,
      22449440528, 41776498465, 5271733298, 13324780832, 36946871601, 28893855843, 42275608096, 22411695649,
      43357688864, 43894477873, 9522648896, 32517775632, 9545732368, 38475685136, 22988408336, 43923900432,
      43380771856, 41766030864, 40614731280, 20834650896, 38551178017, 22973730592, 43911319329, 20838828098,
      41719896608, 28828932880, 20775934753, 42315466528, 43873589520, 30340964880, 1922605328, 11106016272
    ]
    (List.range 128).all (fun i =>
      let n := 1033 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_9 :
    let tbl : List ℕ := [
      25670650128, 43393368080, 45003833616, 43930206497, 30485664032, 39098532368, 11181507105, 25519661600,
      4625834000, 16000748816, 41782821648, 41782805297, 40686031154, 20845134386, 42302885680, 40683950608,
      15988167201, 41782821920, 44892758032, 16543910416, 43374514192, 40140805136, 36852539152, 38463119137,
      40004461123, 44955670560, 32656196880, 44999723280, 43806515472, 13331087376, 45542801680, 39100629297,
      43393335875, 32658293280, 45006012961, 43919756576, 42307112464, 41782838800, 45006029584, 45517689360,
      39092259600, 45534448417, 32631018051, 9560411458, 41753482272, 37490066448, 45536578064, 43873638928,
      30439545872, 19702209585, 20845135680, 42319660865, 37462807328, 38542823696, 40174372112, 30510843169,
      27212061984, 45465230641, 40709064530, 35336243044, 38526047776, 40136627745, 45530304032, 42313419792,
      25670667297, 45542852144, 45496768528, 33725745936, 35873196833, 44922084928, 42237926945, 43231945504,
      3591953680, 26113171472, 19186325776, 43882043681, 38538531680, 24043295521, 40711210816, 45385638672,
      26058646305, 45440131122, 32656214304, 44966237968, 35260849680, 24573875472, 37494276112, 46620737808,
      46608174352, 42313420081, 45010272800, 46603996944, 24592748321, 37490083872, 46616545313, 46620754720,
      46601916432, 45528158273, 3671638578, 42175030048, 7903697680, 30508763664, 45010289680, 46620787745,
      41675923744, 17592505872, 5244507697, 43785495378, 37431352130, 45003983410, 46616611104, 45547144464,
      46494999056, 14385975824, 46597689905, 43401822256, 47159705872, 46622867761, 45480041504, 29443424784,
      14411137569, 40591729184, 14945912336, 46522277904, 21390426896, 47132496656, 29416166177, 30517150258
    ]
    (List.range 128).all (fun i =>
      let n := 1161 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_10 :
    let tbl : List ℕ := [
      44974642736, 37490100752, 45503125520, 35348939792, 47126222096, 40147146017, 41650709328, 11187832592,
      46572624144, 34099061776, 1954095376, 47050727713, 38570116384, 47021384464, 11714219536, 46610370081,
      34260537120, 43393469456, 19234573345, 35183256640, 46994121761, 46484529970, 43936614432, 46622967312,
      47115769872, 44968384545, 45546996308, 4728623392, 42296694032, 39035690256, 28847856400, 47101090593,
      41747224642, 11032650800, 46465672241, 34256343346, 39106987808, 28906571553, 32075340320, 33736263952,
      11724704049, 43781432370, 45540773200, 44999855888, 47147241249, 27289652304, 45553483792, 48237642000,
      48149585680, 46539087665, 45016629792, 48233482256, 47159724097, 45473799712, 27719606800, 18173428496,
      25689572129, 14889294659, 48231385632, 46572673552, 34174574864, 21365281808, 40721777680, 48237691937,
      37414608704, 26132078608, 46532829217, 47109446210, 21390444832, 47151468048, 45006163216, 45553501456,
      26226443553, 24053814048, 41778728976, 25672798257, 47166144544, 48776610064, 45555597601, 48231435040,
      46629306896, 48648725264, 16025962000, 4751689281, 48705314080, 30523474704, 34281521969, 46623017504,
      47088573968, 28799640080, 48126599713, 26169826096, 33744667664, 48776660001, 32068737940, 47164065568,
      28910782241, 19773558304, 45540937488, 44993598224, 48751514401, 43945035056, 48768306192, 46560124176,
      48707427633, 45492706336, 32595451408, 29430878480, 43938761488, 48770403105, 46627227680, 48149700624,
      25691686416, 32670942753, 29367967520, 27818185232, 43370452752, 27801392961, 48193739040, 25645553953,
      48743159328, 47132497489, 48158072626, 43288666912, 18125216272, 35892135696, 48764145424, 45553535248
    ]
    (List.range 128).all (fun i =>
      let n := 1289 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_11 :
    let tbl : List ℕ := [
      40184940833, 46614646832, 44922315024, 24074800144, 35885845537, 48644613152, 45423518753, 47164082482,
      41713556598, 45022969888, 49854546192, 49810528272, 38576457744, 48780935696, 49831514640, 43873771024,
      48705347137, 49818900000, 40728101648, 38580650785, 30523476034, 49772797728, 28766102800, 30376699169,
      48755757872, 43412407312, 49842032144, 46576933648, 35348991248, 47166212368, 48663520016, 48126616385,
      43324334112, 49766539297, 46633551136, 49812690960, 47128467489, 48743208736, 19752605473, 48774646576,
      48246210576, 50393514256, 50217379344, 38943467041, 40730198576, 50391451152, 48244065857, 25689590594,
      50387225120, 48783065872, 5296980769, 43389342512, 43806680336, 13180167696, 35191711281, 47159922224,
      47172518928, 50393564193, 40728069968, 43949279009, 13303896352, 6861461793, 39111232560, 48218969104,
      43364194832, 37509039376, 50267776016, 18018280976, 8484656656, 41797651216, 48239938337, 50366288946,
      49806416434, 50391500832, 18179754017, 8453201184, 33750992400, 48783083041, 43812971824, 13211624753,
      27138647667, 40728102978, 47113804848, 33692277793, 50381033248, 49844178737, 14945964064, 46627294480,
      43406118209, 48246228784, 50391533840, 37506943281, 47166245920, 48713899536, 32645813776, 42265321232,
      31003761936, 34268992016, 49837920801, 46591580244, 49850485810, 32557736992, 19710681104, 29460267024,
      51471450384, 51276441360, 1517933328, 45029310992, 50397741633, 19790367264, 29453978145, 51421125152,
      38586974992, 51433756432, 41795571216, 48233680912, 46994302736, 4753837328, 32134057313, 38586975264,
      51471500321, 41803958560, 48246262049, 34275282994, 45383722802, 45555436914, 48130892864, 20721509904
    ]
    (List.range 128).all (fun i =>
      let n := 1417 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_12 :
    let tbl : List ℕ := [
      13354239248, 50397857057, 51465161520, 49831662864, 1513739569, 44985276720, 40174506768, 45568278544,
      52010418448, 49863065921, 49754071840, 24093704720, 52004162064, 40193378849, 47153681202, 51995741984,
      48252568336, 51983209488, 24066446369, 51976902176, 43401974032, 47120145424, 46583258177, 48252568608,
      52008388368, 51465276432, 49842164240, 46572805648, 47109660193, 49804401714, 43913664816, 51966449953,
      51473663264, 52004211472, 50272068880, 34166252833, 48200080208, 24041282353, 40621204512, 22481012752,
      52008405025, 1538902850, 48124650802, 52010468912, 51953900560, 37502783248, 48774762512, 51459002401,
      51414883395, 13316478804, 52002098480, 52002131233, 37402125344, 22925615632, 27713381904, 16558690832,
      47178876688, 51815507984, 2054821136, 51983242545, 22969654048, 27801459489, 16388827168, 3671724816,
      46608471824, 2048530209, 51446420786, 43886403392, 33604232976, 12741894160, 32081714704, 35367913488,
      52014743568, 53088354576, 24097898817, 33755220512, 51477905936, 53075807760, 49804451088, 36963832080,
      53069484321, 53088371488, 47183070001, 52008438322, 52964664608, 49743635745, 36953347360, 48227439905,
      51477857344, 53008736272, 32511633424, 7956207376, 43938861840, 47032100624, 45421520673, 12737700144,
      31070898960, 51477923088, 7991854369, 53052708658, 53065306930, 14402836000, 45010490384, 31052026913,
      49861069618, 53090533408, 53627322640, 53621049872, 52014777872, 53090550288, 46648328737, 21375834160,
      43257309200, 53457463329, 53627339552, 53570755600, 53033933857, 7993950770, 16546109251, 43418782752,
      10133048353, 2088371264, 53526733584, 39031612193, 39130154307, 51360392528, 3579454785, 51370992672
    ]
    (List.range 128).all (fun i =>
      let n := 1545 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_13 :
    let tbl : List ℕ := [
      25704336144, 51985438224, 45574620432, 53602243600, 47139068432, 22980155937, 51966548784, 25660300065,
      52014794784, 53078003472, 50368600080, 47147456545, 53044353602, 53627373104, 40742864417, 48231634240,
      46639959312, 50397957409, 43930490656, 44878391312, 12767075600, 53568707873, 49837970772, 46642056224,
      51876407056, 17655515408, 53090600720, 53470160912, 38438135841, 53530944304, 28887800336, 42227639824,
      21375850768, 53050759457, 53539365408, 30940899088, 18142059536, 28879412257, 46604294722, 48669697650,
      43414605856, 50406361104, 53612777744, 49861119504, 51484262416, 54705258768, 54669629200, 45480272656,
      29472899600, 53631648289, 52002230578, 17649225266, 53094793266, 54705275680, 45578830625, 51385672514,
      28936028722, 42307328816, 41816606992, 53589727504, 43968250896, 54650805264, 40721912848, 40185041969,
      33757317972, 41814510368, 53019336720, 35296649488, 54623543585, 40747074848, 54636142352, 54636060465,
      54692695856, 51467505936, 35361657121, 33757351456, 48252603985, 54701148704, 53633777680, 55244226832,
      55242147344, 50410571297, 45044056640, 55198128656, 43337032464, 30378879248, 55074367777, 55244243744,
      55235890192, 48256846897, 53633729090, 13322820162, 30523577376, 48800007952, 54707471376, 55110084368,
      20681714192, 36787710513, 31079304000, 51480087345, 48699352096, 28816516624, 55122667041, 20885128480,
      55231729424, 55231647537, 53438769696, 54512429617, 28936046624, 24104241185, 43389458992, 55200274977,
      51970825248, 41814527248, 53096957456, 53096941105, 54587958816, 24454474256, 6869916944, 48745487665,
      54655048754, 53090667552, 55238036513, 43766934083, 54587893314, 6924437792, 54522964496, 8000276240
    ]
    (List.range 128).all (fun i =>
      let n := 1673 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_14 :
    let tbl : List ℕ := [
      24106338097, 53090634818, 35380528451, 51945660720, 35349092112, 47166379280, 48718242320, 33757368336,
      52008587536, 51345909776, 19224206352, 35330219041, 47183154720, 48793734689, 33769949216, 52023265313,
      51484314144, 54688650000, 50406411536, 53638021136, 56322162960, 56192165648, 22999062544, 46658880016,
      56259288592, 40191366160, 53612860449, 56236188192, 34311013136, 23036805921, 35346995250, 56318003488,
      40212334881, 49703889440, 11133428496, 32700417040, 56255127312, 39136512784, 53631650641, 53096974642,
      52010668352, 52014894864, 32687836961, 56303358496, 51490620688, 56311762448, 53539480592, 56223622193,
      51998119456, 48745520656, 40749206032, 55212939280, 56286599201, 53430430496, 3174744080, 56861131024,
      56835986448, 40730334241, 55250682400, 56722761744, 21419920400, 3166358561, 56324325426, 56861147936,
      50419008289, 53595871840, 45560010000, 49825537296, 42363995920, 48806315841, 51492717616, 56854907664,
      55236022288, 45572591649, 49869573920, 53621281296, 56305504801, 54707456595, 47197848626, 55250699552,
      56840246032, 56840164145, 56848568114, 52027492384, 56322181185, 56852778288, 54579652624, 56727005217,
      51304000288, 8379886096, 14985889296, 56324392481, 45505487408, 35892270864, 48802155536, 56318086193,
      8455381792, 34287965456, 56836068641, 53034098736, 39142820112, 48806349089, 55106021664, 19817711376,
      34313127713, 50406445088, 56848633905, 51423535154, 56165034528, 16032372240, 49848621072, 56827697185,
      54705475120, 53631782433, 6926535252, 47009114947, 14826514994, 56833971762, 48271591456, 56859167248,
      56272002320, 55198293297, 56821324352, 34273286705, 54688683331, 22506176624, 57939067152, 57794390288
    ]
    (List.range 128).all (fun i =>
      let n := 1801 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem witness_block_15 :
    let tbl : List ℕ := [
      43299334433, 19821904432, 46665204257, 33719622996, 56311795779, 51496894546, 57939084064, 57934924048,
      56645282832, 1486561808, 36984885520, 53556306704, 35384773392, 56328635408, 57727331344, 56653671457,
      1438328864, 24603401232, 45044141584, 55200423184, 43911700496, 57869934625, 3715826976, 57916085264,
      24630662177, 57888758834, 55250749984, 43976706593, 57869901874, 48611322944, 6299526416, 32132126992,
      48250639632, 51499057168, 58478035216, 58469665808, 56255258896, 39151223312, 32171967009, 48183534624,
      51404694561, 3717922866, 58478052128, 56330748705, 39136546848, 54701330960, 53644396304, 57934990096,
      54713879361, 57941247024, 58377446672, 32650124816, 54661488161, 53508090144, 57802877217, 56324426562,
      43242712131, 58446649120, 50425349392, 58415210256, 42364030224, 56328669200, 56328652849, 39025403952,
      26241275152, 51870264080, 15958992400, 42265470497, 55248604498, 57941296672, 58471844880, 26260147233,
      53621331250, 16032389152, 49836072208, 45029479952, 51455040272, 47189512464, 54718122256, 57863725584,
      22967640625, 45023172674, 45056739104, 51499075361, 47021747232, 11699691792, 57870016801, 38605983264,
      56309814288, 35909047377, 26266437426, 51939468592, 11674527009, 31026946354, 50322564436, 56324492576,
      56802631696, 41835563024, 58257976592, 1929079824, 49710246961, 44974957360, 37494512656, 46591844880,
      39119788048, 50322613776, 32176177168, 59555971344, 59342089488, 37330939169, 46671528480, 59539230992,
      55242412560, 54600706064, 27877050640, 58482377488, 59543441168, 23036841793, 59549715232, 55254993697,
      54692976416, 51480220688, 53650719760, 59556021281, 56221755168, 30460732944, 57840690721, 50299414644
    ]
    (List.range 128).all (fun i =>
      let n := 1929 + i
      if n = 216 then true else
      let c := tbl.getD i 0
      let x1 := c % 16
      let x2 := (c / 16) % 16
      let y1 := (c / 256) % 64
      let y2 := (c / 16384) % 64
      let u1 := (c / 1048576) % 256
      let u2 := c / 268435456
      decide (x1 < x2 ∧ x2 ^ 3 ≤ n ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧
        u1 ^ 2 + 24 * y1 ^ 2 = 24 * (n - x1 ^ 3) + 1 ∧
        u2 ^ 2 + 24 * y2 ^ 2 = 24 * (n - x2 ^ 3) + 1)) = true := by
  decide +kernel

private theorem small_base_9_2056 (n : ℕ) (hlo : 9 ≤ n) (hhi : n ≤ 2056) (h216 : n ≠ 216) :
    2 ≤ ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
      let r := n - t ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  if h0 : n < 137 then
    exact table_sound 9 _ witness_block_0 n (by omega) h0 h216
  else
  if h1 : n < 265 then
    exact table_sound 137 _ witness_block_1 n (by omega) h1 h216
  else
  if h2 : n < 393 then
    exact table_sound 265 _ witness_block_2 n (by omega) h2 h216
  else
  if h3 : n < 521 then
    exact table_sound 393 _ witness_block_3 n (by omega) h3 h216
  else
  if h4 : n < 649 then
    exact table_sound 521 _ witness_block_4 n (by omega) h4 h216
  else
  if h5 : n < 777 then
    exact table_sound 649 _ witness_block_5 n (by omega) h5 h216
  else
  if h6 : n < 905 then
    exact table_sound 777 _ witness_block_6 n (by omega) h6 h216
  else
  if h7 : n < 1033 then
    exact table_sound 905 _ witness_block_7 n (by omega) h7 h216
  else
  if h8 : n < 1161 then
    exact table_sound 1033 _ witness_block_8 n (by omega) h8 h216
  else
  if h9 : n < 1289 then
    exact table_sound 1161 _ witness_block_9 n (by omega) h9 h216
  else
  if h10 : n < 1417 then
    exact table_sound 1289 _ witness_block_10 n (by omega) h10 h216
  else
  if h11 : n < 1545 then
    exact table_sound 1417 _ witness_block_11 n (by omega) h11 h216
  else
  if h12 : n < 1673 then
    exact table_sound 1545 _ witness_block_12 n (by omega) h12 h216
  else
  if h13 : n < 1801 then
    exact table_sound 1673 _ witness_block_13 n (by omega) h13 h216
  else
  if h14 : n < 1929 then
    exact table_sound 1801 _ witness_block_14 n (by omega) h14 h216
  else
    exact table_sound 1929 _ witness_block_15 n (by omega) (by omega) h216

private theorem small_cases (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2056) :
    (if n ∈ ({1, 4, 216} : Finset ℕ) then 1 else 2) ≤
      ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
        let r := n - t ^ 3
        let N := 24 * r + 1
        let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
        (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  by_cases h1 : n = 1
  · subst h1
    rw [if_pos (by decide)]
    exact sum_ge_one_of_one (x := 0) (by decide) (witness_pos (u := 5) (y := 0) (by decide) (by decide))
  · by_cases h4 : n = 4
    · subst h4
      rw [if_pos (by decide)]
      exact sum_ge_one_of_one (x := 1) (by decide) (witness_pos (u := 7) (y := 1) (by decide) (by decide))
    · by_cases h216 : n = 216
      · subst h216
        rw [if_pos (by decide)]
        exact sum_ge_one_of_one (x := 2) (by decide) (witness_pos (u := 17) (y := 14) (by decide) (by decide))
      · have hnot : n ∉ ({1, 4, 216} : Finset ℕ) := by simp [h1, h4, h216]
        rw [if_neg hnot]
        by_cases h9 : 9 ≤ n
        · exact small_base_9_2056 n h9 hn h216
        · have hle8 : n ≤ 8 := by omega
          interval_cases n
          · contradiction
          · exact sum_ge_two_of_pair (x₁ := 0) (x₂ := 1) (by decide) (by decide) (by decide)
              (witness_pos (u := 7) (y := 0) (by decide) (by decide))
              (witness_pos (u := 5) (y := 0) (by decide) (by decide))
          · exact sum_ge_two_of_pair (x₁ := 0) (x₂ := 1) (by decide) (by decide) (by decide)
              (witness_pos (u := 7) (y := 1) (by decide) (by decide))
              (witness_pos (u := 7) (y := 0) (by decide) (by decide))
          · contradiction
          · refine sum_ge_two_of_one (x := 0) (by decide) ?_
            refine (Theory24.ge_two 5).mpr ?_
            have h11 : Nat.Prime 11 := by norm_num
            have h121 : (24 * 5 + 1 : ℕ) = 11 ^ 2 := by norm_num
            have hpf : (24 * 5 + 1 : ℕ).primeFactors = {11} := by
              rw [h121, Nat.primeFactors_pow 11 (by decide), h11.primeFactors]
            have hfac : (121 : ℕ).factorization 11 = 2 := by
              rw [show (121 : ℕ) = 11 ^ 2 by norm_num, h11.factorization_pow]
              simp
            have hnsq : Nat.sqrt 5 ^ 2 ≠ 5 := by
              intro h
              have hle : Nat.sqrt 5 ≤ 2 := by
                by_contra h3
                have : 3 ≤ Nat.sqrt 5 := by omega
                nlinarith
              interval_cases (Nat.sqrt 5) <;> omega
            have hfilt : ({11} : Finset ℕ).filter (fun p => p % 24 < 12) = {11} := by decide
            refine ⟨?_, ?_⟩
            · intro p hp h12
              rw [hpf, Finset.mem_singleton] at hp
              subst hp
              omega
            · rw [if_neg hnsq, hpf, hfilt, Finset.prod_singleton]
              have h121' : 24 * 5 + 1 = 121 := by norm_num
              rw [h121', hfac]
          · exact sum_ge_two_of_pair (x₁ := 0) (x₂ := 1) (by decide) (by decide) (by decide)
              (witness_pos (u := 11) (y := 1) (by decide) (by decide))
              (witness_pos (u := 11) (y := 0) (by decide) (by decide))
          · exact sum_ge_two_of_pair (x₁ := 0) (x₂ := 1) (by decide) (by decide) (by decide)
              (witness_pos (u := 13) (y := 0) (by decide) (by decide))
              (witness_pos (u := 11) (y := 1) (by decide) (by decide))
          · exact sum_ge_two_of_pair (x₁ := 0) (x₂ := 1) (by decide) (by decide) (by decide)
              (witness_pos (u := 13) (y := 1) (by decide) (by decide))
              (witness_pos (u := 13) (y := 0) (by decide) (by decide))

/-! ### Section 4: Unified cubic descent via strong induction -/

private theorem shift_scale_eq {n m k x : ℕ} (hm : 24 * n + 1 = k ^ 3 * (24 * m + 1))
    (hx : x ^ 3 ≤ m) :
    (k * x) ^ 3 ≤ n ∧ 24 * (n - (k * x) ^ 3) + 1 = k ^ 3 * (24 * (m - x ^ 3) + 1) := by
  have hk3 : (k * x) ^ 3 = k ^ 3 * x ^ 3 := mul_pow k x 3
  have hle : (k * x) ^ 3 ≤ n := by
    have : 24 * (k * x) ^ 3 ≤ 24 * n := by
      rw [hk3]
      have h1 : 24 * (k ^ 3 * x ^ 3) ≤ 24 * (k ^ 3 * m) := by nlinarith
      have h2 : 1 ≤ k ^ 3 ∨ k = 0 := by
        cases k with
        | zero => right; rfl
        | succ t => left; exact Nat.one_le_pow 3 (t + 1) (by omega)
      rcases h2 with hk1 | rfl
      · nlinarith
      · simp at hm
    omega
  refine ⟨hle, ?_⟩
  zify [hle, hx]
  have hmz : (24 : ℤ) * n + 1 = (k : ℤ) ^ 3 * (24 * m + 1) := by exact_mod_cast hm
  nlinarith

private theorem cubic_descent_step {n m k : ℕ} (hk : 1 < k) (hm1 : 1 ≤ m)
    (hm : 24 * n + 1 = k ^ 3 * (24 * m + 1))
    (hgood : ∀ p ∈ k.primeFactors, 12 ≤ p % 24 → Even (k.factorization p))
    (ih : (if m ∈ ({1, 4, 216} : Finset ℕ) then 1 else 2) ≤
      ∑ t ∈ (Finset.range (m + 1)).filter (fun t => t ^ 3 ≤ m),
        let r := m - t ^ 3
        let N := 24 * r + 1
        let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
        (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)) :
    2 ≤ ∑ t ∈ (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n),
      let r := n - t ^ 3
      let N := 24 * r + 1
      let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) := by
  by_cases h1 : m = 1
  · subst h1
    have hs0 := shift_scale_eq hm (x := 0) (by decide)
    have hs1 := shift_scale_eq hm (x := 1) (by decide)
    refine sum_ge_two_of_pair (x₁ := k * 0) (x₂ := k * 1) (by omega) hs0.1 hs1.1 ?_ ?_
    · exact le_trans (one_le_W_of_form (r := 1) (u := 5) (y := 0) (by decide))
        (Theory24.scale 1 (n - (k * 0) ^ 3) k hk hs0.2 hgood)
    · exact le_trans (one_le_W_of_form (r := 0) (u := 1) (y := 0) (by decide))
        (Theory24.scale 0 (n - (k * 1) ^ 3) k hk hs1.2 hgood)
  · by_cases h4 : m = 4
    · subst h4
      have hs0 := shift_scale_eq hm (x := 0) (by decide)
      have hs1 := shift_scale_eq hm (x := 1) (by decide)
      refine sum_ge_two_of_pair (x₁ := k * 0) (x₂ := k * 1) (by omega) hs0.1 hs1.1 ?_ ?_
      · exact le_trans (one_le_W_of_form (r := 4) (u := 1) (y := 2) (by decide))
          (Theory24.scale 4 (n - (k * 0) ^ 3) k hk hs0.2 hgood)
      · exact le_trans (one_le_W_of_form (r := 3) (u := 7) (y := 1) (by decide))
          (Theory24.scale 3 (n - (k * 1) ^ 3) k hk hs1.2 hgood)
    · by_cases h216 : m = 216
      · subst h216
        have hs2 := shift_scale_eq hm (x := 2) (by decide)
        have hs6 := shift_scale_eq hm (x := 6) (by decide)
        refine sum_ge_two_of_pair (x₁ := k * 2) (x₂ := k * 6) (by omega) hs2.1 hs6.1 ?_ ?_
        · exact le_trans (one_le_W_of_form (r := 208) (u := 17) (y := 14) (by decide))
            (Theory24.scale 208 (n - (k * 2) ^ 3) k hk hs2.2 hgood)
        · exact le_trans (one_le_W_of_form (r := 0) (u := 1) (y := 0) (by decide))
            (Theory24.scale 0 (n - (k * 6) ^ 3) k hk hs6.2 hgood)
      · have hnot : m ∉ ({1, 4, 216} : Finset ℕ) := by simp [h1, h4, h216]
        rw [if_neg hnot] at ih
        let Sm := (Finset.range (m + 1)).filter (fun t => t ^ 3 ≤ m)
        let Sn := (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n)
        let fn : ℕ → ℕ := fun t =>
          let r := n - t ^ 3
          let N := 24 * r + 1
          let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
          (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)
        have hstep : ∑ t ∈ Sm,
            (let r := m - t ^ 3
             let N := 24 * r + 1
             let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
             (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)) ≤
            ∑ t ∈ Sm, fn (k * t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htx : t ^ 3 ≤ m := (Finset.mem_filter.mp ht).2
          have hs := shift_scale_eq hm htx
          have hcoef := Theory24.coefficient (m - t ^ 3)
          have hsc := Theory24.scale (m - t ^ 3) (n - (k * t) ^ 3) k hk hs.2 hgood
          dsimp only [fn]
          rw [hcoef]
          exact le_trans (Nat.sub_le _ _) hsc
        have himg : ∑ t ∈ Sm, fn (k * t) = ∑ t' ∈ Sm.image (fun t => k * t), fn t' := by
          symm
          exact Finset.sum_image fun a _ b _ hab => mul_left_cancel₀ (by omega) hab
        have hsub : Sm.image (fun t => k * t) ⊆ Sn := by
          intro t' ht'
          rcases Finset.mem_image.mp ht' with ⟨t, ht, rfl⟩
          have htx : t ^ 3 ≤ m := (Finset.mem_filter.mp ht).2
          exact cube_mem_filter (shift_scale_eq hm htx).1
        have hle_sum : ∑ t' ∈ Sm.image (fun t => k * t), fn t' ≤ ∑ t' ∈ Sn, fn t' :=
          Finset.sum_le_sum_of_subset hsub
        change 2 ≤ ∑ t' ∈ Sn, fn t'
        exact le_trans ih (le_trans hstep (by rw [himg]; exact hle_sum))

/-! ### Section 5: Main reduction and exact equivalence -/

/-- Single-shift positivity on the `B(n) = 1` boundary for cubic-descent-free `n > 2056`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2056 < n →
    (∀ k m : ℕ, 1 < k → 1 ≤ m → 24 * n + 1 = k ^ 3 * (24 * m + 1) →
      ∃ p ∈ k.primeFactors, 12 ≤ p % 24 ∧ Odd (k.factorization p)) →
    (∀ p ∈ (24 * n + 1).primeFactors, 12 ≤ p % 24 → Even ((24 * n + 1).factorization p)) →
    (n.sqrt ^ 2 = n → ¬ (24 * n + 1).Prime) →
    (∏ p ∈ (24 * n + 1).primeFactors.filter (fun p => p % 24 < 12),
      ((24 * n + 1).factorization p + 1)) < (if n.sqrt ^ 2 = n then 5 else 3) →
    ∃ x : ℕ, 1 ≤ x ∧ x ^ 3 < n ∧
      let r := n - x ^ 3
      let N := 24 * r + 1
      (∀ p ∈ N.primeFactors, 12 ≤ p % 24 → Even (N.factorization p)) ∧
      (r.sqrt ^ 2 = r → ¬ N.Prime)

/-- Positive-cube multiplicity on the generic `B(n) = 0` bulk for cubic-descent-free `n > 2056`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2056 < n →
    (∀ k m : ℕ, 1 < k → 1 ≤ m → 24 * n + 1 = k ^ 3 * (24 * m + 1) →
      ∃ p ∈ k.primeFactors, 12 ≤ p % 24 ∧ Odd (k.factorization p)) →
    ((∃ p ∈ (24 * n + 1).primeFactors, 12 ≤ p % 24 ∧ Odd ((24 * n + 1).factorization p)) ∨
      (n.sqrt ^ 2 = n ∧ (24 * n + 1).Prime)) →
    (∃ x₁ x₂ : ℕ, 1 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ^ 3 < n ∧
      (let r₁ := n - x₁ ^ 3
       let N₁ := 24 * r₁ + 1
       (∀ p ∈ N₁.primeFactors, 12 ≤ p % 24 → Even (N₁.factorization p)) ∧
       (r₁.sqrt ^ 2 = r₁ → ¬ N₁.Prime)) ∧
      (let r₂ := n - x₂ ^ 3
       let N₂ := 24 * r₂ + 1
       (∀ p ∈ N₂.primeFactors, 12 ≤ p % 24 → Even (N₂.factorization p)) ∧
       (r₂.sqrt ^ 2 = r₂ → ¬ N₂.Prime))) ∨
    (∃ x : ℕ, 1 ≤ x ∧ x ^ 3 < n ∧
      let r := n - x ^ 3
      let N := 24 * r + 1
      (∀ p ∈ N.primeFactors, 12 ≤ p % 24 → Even (N.factorization p)) ∧
      (if r.sqrt ^ 2 = r then 5 else 3) ≤
        ∏ p ∈ N.primeFactors.filter (fun p => p % 24 < 12), (N.factorization p + 1))

theorem main : H1 → H2 → OMA.R_oeis_a262816_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hle : n ≤ 2056
    · exact small_cases n hn1 hle
    · have hgt : 2056 < n := by omega
      have hnot : n ∉ ({1, 4, 216} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_neg hnot]
      by_cases hdesc : ∃ k m : ℕ, 1 < k ∧ 1 ≤ m ∧ 24 * n + 1 = k ^ 3 * (24 * m + 1) ∧
          ∀ p ∈ k.primeFactors, 12 ≤ p % 24 → Even (k.factorization p)
      · rcases hdesc with ⟨k, m, hk, hm1, hm, hgood⟩
        have hk3 : 8 ≤ k ^ 3 := by
          have : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
          omega
        have hmn : m < n := by nlinarith
        exact cubic_descent_step hk hm1 hm hgood (ih m hmn hm1)
      · have hfree : ∀ k m : ℕ, 1 < k → 1 ≤ m → 24 * n + 1 = k ^ 3 * (24 * m + 1) →
            ∃ p ∈ k.primeFactors, 12 ≤ p % 24 ∧ Odd (k.factorization p) := by
          intro k m hk hm1 hm
          by_contra hall
          push Not at hall
          refine hdesc ⟨k, m, hk, hm1, hm, fun p hp h12 => ?_⟩
          exact Nat.not_odd_iff_even.mp (hall p hp h12)
        by_cases hx0_ge2 :
            let N := 24 * n + 1
            let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
            2 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if n.sqrt ^ 2 = n then 1 else 0)
        · exact sum_ge_two_of_one (x := 0) (by omega) (by simpa using hx0_ge2)
        · by_cases hx0_ge1 :
              let N := 24 * n + 1
              let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
              1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if n.sqrt ^ 2 = n then 1 else 0)
          · have hpos := (Theory24.positive n).mp hx0_ge1
            have hlt : (∏ p ∈ (24 * n + 1).primeFactors.filter (fun p => p % 24 < 12),
                ((24 * n + 1).factorization p + 1)) < (if n.sqrt ^ 2 = n then 5 else 3) := by
              by_contra hge
              push Not at hge
              exact hx0_ge2 ((Theory24.ge_two n).mpr ⟨hpos.2.1, hge⟩)
            rcases h1 n hgt hfree hpos.2.1 hpos.2.2 hlt with ⟨x, hx1, hxlt, hin, hnp⟩
            have hbx :
                let r := n - x ^ 3
                let N := 24 * r + 1
                let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
                1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) :=
              (Theory24.positive (n - x ^ 3)).mpr ⟨by omega, hin, hnp⟩
            exact sum_ge_two_of_pair (x₁ := 0) (x₂ := x) (by omega) (by omega) hxlt.le
              (by simpa using hx0_ge1) hbx
          · have hbad : (∃ p ∈ (24 * n + 1).primeFactors,
                12 ≤ p % 24 ∧ Odd ((24 * n + 1).factorization p)) ∨
                (n.sqrt ^ 2 = n ∧ (24 * n + 1).Prime) := by
              by_contra hnbad
              push Not at hnbad
              refine hx0_ge1 ((Theory24.positive n).mpr ⟨by omega, fun p hp h12 => ?_, fun hsq => hnbad.2 hsq⟩)
              exact Nat.not_odd_iff_even.mp (hnbad.1 p hp h12)
            rcases h2 n hgt hfree hbad with
              ⟨x₁, x₂, hx₁, hxlt, hx₂, ⟨hin₁, hnp₁⟩, ⟨hin₂, hnp₂⟩⟩ |
              ⟨x, hx1, hxlt, hin, hprod⟩
            · have hx₁_lt : x₁ ^ 3 < n := lt_trans (Nat.pow_lt_pow_left hxlt (by decide)) hx₂
              have hb₁ :
                  let r := n - x₁ ^ 3
                  let N := 24 * r + 1
                  let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
                  1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) :=
                (Theory24.positive (n - x₁ ^ 3)).mpr ⟨by omega, hin₁, hnp₁⟩
              have hb₂ :
                  let r := n - x₂ ^ 3
                  let N := 24 * r + 1
                  let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
                  1 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) :=
                (Theory24.positive (n - x₂ ^ 3)).mpr ⟨by omega, hin₂, hnp₂⟩
              exact sum_ge_two_of_pair (by omega) hx₁_lt.le hx₂.le hb₁ hb₂
            · have hbx :
                  let r := n - x ^ 3
                  let N := 24 * r + 1
                  let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
                  2 ≤ (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0) :=
                (Theory24.ge_two (n - x ^ 3)).mpr ⟨hin, hprod⟩
              exact sum_ge_two_of_one hxlt.le hbx

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a262816_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hmain
    refine ⟨?_, ?_⟩
    · intro n hgt _ _ _ hlt
      have hsum := hmain n (by omega)
      have hnot : n ∉ ({1, 4, 216} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_neg hnot] at hsum
      let S := (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n)
      let f : ℕ → ℕ := fun t =>
        let r := n - t ^ 3
        let N := 24 * r + 1
        let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
        (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)
      have h0mem : 0 ∈ S := cube_mem_filter (by omega)
      have hsplit : f 0 + ∑ t ∈ S.erase 0, f t = ∑ t ∈ S, f t := Finset.add_sum_erase S f h0mem
      have hf0_lt2 : ¬ 2 ≤ f 0 := by
        intro hge2
        have hge := (Theory24.ge_two n).mp (by simpa [f] using hge2)
        exact not_le_of_gt hlt hge.2
      have herase_ne : ∑ t ∈ S.erase 0, f t ≠ 0 := by
        change 2 ≤ ∑ t ∈ S, f t at hsum
        omega
      rcases Finset.exists_ne_zero_of_sum_ne_zero herase_ne with ⟨x, hxmem, hfx⟩
      have hxne : x ≠ 0 := (Finset.mem_erase.mp hxmem).1
      have hxcube : x ^ 3 ≤ n := (Finset.mem_filter.mp (Finset.mem_erase.mp hxmem).2).2
      have hpos := (Theory24.positive (n - x ^ 3)).mp (by dsimp only [f] at hfx; omega)
      exact ⟨x, by omega, by omega, hpos.2.1, hpos.2.2⟩
    · intro n hgt _ hbad
      have hsum := hmain n (by omega)
      have hnot : n ∉ ({1, 4, 216} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_neg hnot] at hsum
      let S := (Finset.range (n + 1)).filter (fun t => t ^ 3 ≤ n)
      let f : ℕ → ℕ := fun t =>
        let r := n - t ^ 3
        let N := 24 * r + 1
        let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
        (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)
      have h0mem : 0 ∈ S := cube_mem_filter (by omega)
      have hsplit : f 0 + ∑ t ∈ S.erase 0, f t = ∑ t ∈ S, f t := Finset.add_sum_erase S f h0mem
      have hf0_zero : f 0 = 0 := by
        by_contra hne
        have hge1 : 1 ≤ f 0 := by omega
        have hpos := (Theory24.positive n).mp (by simpa [f] using hge1)
        rcases hbad with ⟨p, hp, h12, hodd⟩ | ⟨hsq, hpr⟩
        · exact Nat.not_odd_iff_even.mpr (hpos.2.1 p hp h12) hodd
        · exact hpos.2.2 hsq hpr
      have herase_ge2 : 2 ≤ ∑ t ∈ S.erase 0, f t := by
        change 2 ≤ ∑ t ∈ S, f t at hsum
        omega
      by_cases hbig : ∃ x ∈ S.erase 0, 2 ≤ f x
      · rcases hbig with ⟨x, hxmem, hfx⟩
        have hxne : x ≠ 0 := (Finset.mem_erase.mp hxmem).1
        have hxcube : x ^ 3 ≤ n := (Finset.mem_filter.mp (Finset.mem_erase.mp hxmem).2).2
        have hpos := (Theory24.positive (n - x ^ 3)).mp (by dsimp only [f] at hfx; omega)
        have hg2 := (Theory24.ge_two (n - x ^ 3)).mp hfx
        exact Or.inr ⟨x, by omega, by omega, hg2.1, hg2.2⟩
      · push Not at hbig
        let T := (S.erase 0).filter (fun t => 1 ≤ f t)
        have hsum_le : ∑ t ∈ S.erase 0, f t ≤ T.card := by
          calc ∑ t ∈ S.erase 0, f t
              = ∑ t ∈ T, f t := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt => ?_
                simp only [T, Finset.mem_filter] at hnt
                have : ¬ 1 ≤ f t := fun h => hnt ⟨ht, h⟩
                omega
            _ ≤ ∑ _t ∈ T, 1 := Finset.sum_le_sum fun t ht => by
                have := hbig t (Finset.mem_filter.mp ht).1
                omega
            _ = T.card := by simp
        have hTcard : 1 < T.card := by omega
        rcases Finset.one_lt_card.mp hTcard with ⟨a, ha, b, hb, hab⟩
        have ha_m := Finset.mem_filter.mp ha
        have hb_m := Finset.mem_filter.mp hb
        have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha_m.1).1
        have hb_ne : b ≠ 0 := (Finset.mem_erase.mp hb_m.1).1
        have ha_c : a ^ 3 ≤ n := (Finset.mem_filter.mp (Finset.mem_erase.mp ha_m.1).2).2
        have hb_c : b ^ 3 ≤ n := (Finset.mem_filter.mp (Finset.mem_erase.mp hb_m.1).2).2
        have ha_p := (Theory24.positive (n - a ^ 3)).mp ha_m.2
        have hb_p := (Theory24.positive (n - b ^ 3)).mp hb_m.2
        rcases lt_or_gt_of_ne hab with hlt | hgt'
        · exact Or.inl ⟨a, b, by omega, hlt, by omega, ⟨ha_p.2.1, ha_p.2.2⟩, ⟨hb_p.2.1, hb_p.2.2⟩⟩
        · exact Or.inl ⟨b, a, by omega, hgt', by omega, ⟨hb_p.2.1, hb_p.2.2⟩, ⟨ha_p.2.1, ha_p.2.2⟩⟩

end OMA.R_oeis_a262816_R1_H2_R1
