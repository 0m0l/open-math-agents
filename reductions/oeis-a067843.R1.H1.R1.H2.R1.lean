import OMAReductions.R_oeis_a067843_R1_H1_R1
import Mathlib

-- Credit: @para1lel
-- For the residual equation of @MarvinRem (#111625), use the exclusion
-- of simultaneous divisors 5 and 11 in @Aeronix-Liu (#221307) for all
-- support primes. Five branches raise the exclusion threshold to 1024.
-- The Euler certificate extends #268401, following @ordinarybob (#141272)
-- and the trial-sieve idea of @jiyongparkphysics (#249145).
-- The last two primes are recovered from one small divisor of AB-3(B-A).

namespace OMA.R_oeis_a067843_R1_H1_R1_H2_R1
open Finset

def H1 : Prop := ∀ S : Finset ℕ, 1023 ≤ S.card → Odd S.card →
  (∀ p ∈ S, Nat.Prime p ∧ p%6 = 5) → (∀ p ∈ S, ∀ q ∈ S, p%q ≠ 1) →
  5 ∈ S →
  let A := ∏ p ∈ S, p
  let B := 2 * ∏ p ∈ S, (p-1)
  let C := B-A
  let M := A*B-3*C
  A < B → ∀ d ∈ M.divisors, d < M/d → C ∣ d+B → C ∣ M/d+B →
    let x := (d+B)/C
    let y := (M/d+B)/C
    (∀ p ∈ S, p < x) → x < y → x % 6 = 5 → y % 6 = 5 →
    ¬ (x.Prime ∧ y.Prime)

def H2 : Prop := ∀ S : Finset ℕ, 1023 ≤ S.card → Odd S.card →
  (∀ p ∈ S, Nat.Prime p ∧ p%6 = 5) → (∀ p ∈ S, ∀ q ∈ S, p%q ≠ 1) →
  5 ∉ S →
  let A := ∏ p ∈ S, p
  let B := 2 * ∏ p ∈ S, (p-1)
  let C := B-A
  let M := A*B-3*C
  A < B → ∀ d ∈ M.divisors, d < M/d → C ∣ d+B → C ∣ M/d+B →
    let x := (d+B)/C
    let y := (M/d+B)/C
    (∀ p ∈ S, p < x) → x < y → x % 6 = 5 → y % 6 = 5 →
    ¬ (x.Prime ∧ y.Prime)

-- Parity and totient lemmas by @MBimrose, receipt 37878.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a067843.R1.H1.R2.lean#L279-L297 (via LTS Wiki)
lemma totient_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]

lemma prod_modEq_three {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = g x % 3) :
    (∏ x ∈ s, f x) % 3 = (∏ x ∈ s, g x) % 3 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.ModEq.mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma prod_mod_three_of_one {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  have h1 : (∏ x ∈ s, f x) % 3 = (∏ _x ∈ s, (1 : ℕ)) % 3 :=
    prod_modEq_three (g := fun _ => 1) (fun x hx => by rw [h x hx])
  have h2 : (∏ _x ∈ s, (1 : ℕ)) = 1 := by simp
  rw [h2] at h1
  rwa [show (1 : ℕ) % 3 = 1 by norm_num] at h1

lemma totient_mod_three {N : ℕ} (hsq : Squarefree N)
    (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) : Nat.totient N % 3 = 1 := by
  rw [totient_eq_prod_of_squarefree hsq]
  refine prod_mod_three_of_one ?_
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have := hmod p hp
  omega

lemma odd_card_primeFactors {N : ℕ} (hN : N = 2 * Nat.totient N + 3)
    (hsq : Squarefree N) (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) :
    Odd N.primeFactors.card := by
  have hphi : Nat.totient N % 3 = 1 := totient_mod_three hsq hmod
  have hNmod : N % 3 = 2 := by omega
  have hprod : (∏ p ∈ N.primeFactors, p) = N :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hmodprod : (∏ p ∈ N.primeFactors, p) % 3 = 2 ^ N.primeFactors.card % 3 := by
    simpa using (prod_modEq_three (s := N.primeFactors) (f := fun p => p)
      (g := fun _ => 2) hmod)
  rw [hprod, hNmod] at hmodprod
  have hz : (2 : ZMod 3) ^ N.primeFactors.card = 2 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod 3)) hmodprod.symm
    simpa using hc
  rw [show (2 : ZMod 3) = -1 by decide, neg_one_pow_eq_ite] at hz
  by_cases he : Even N.primeFactors.card
  · rw [if_pos he] at hz
    exact ((by decide : (1 : ZMod 3) ≠ 2) hz).elim
  · exact Nat.not_even_iff_odd.mp he

theorem half_certificate {number slack : ℕ} (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, 1 < divisor ∧ divisor ≤ D)
    (outside : ∀ divisor ∈ number.primeFactors, divisor ∉ initial → D ≤ divisor)
    (size : number.primeFactors.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * D ^ slack <
      2 * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : number < 2 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have hd : 0 < D := by omega
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      2 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 2 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (number.primeFactors \ initial).card ≤ (initial \ number.primeFactors).card + slack := by
    have left := card_sdiff_add_card_inter initial number.primeFactors
    have right := card_sdiff_add_card_inter number.primeFactors initial
    rw [inter_comm] at right; omega
  have missingBound : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) ≤ cutoff ^ (initial \ number.primeFactors).card := by
    calc
      _ ≤ ∏ _divisor ∈ initial \ number.primeFactors, cutoff := by
        apply prod_le_prod
        · intro divisor mem; exact nonneg (Nat.zero_lt_of_lt (small divisor (mem_sdiff.mp mem).1).1)
        · intro divisor mem
          obtain ⟨gt, bound⟩ := small divisor (mem_sdiff.mp mem).1
          exact mono (Nat.zero_lt_of_lt gt) bound
      _ = _ := by simp
  have lowerDiff : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) * cutoff ^ slack ≤
      ∏ divisor ∈ number.primeFactors \ initial, weight divisor := calc
    _ ≤ cutoff ^ (initial \ number.primeFactors).card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos slack)
    _ = cutoff ^ ((initial \ number.primeFactors).card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (number.primeFactors \ initial).card :=
      pow_le_pow_of_le_one cutpos cutle extraSize
    _ = ∏ _divisor ∈ number.primeFactors \ initial, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => cutpos)
      intro divisor mem
      have bound := outside divisor (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
      exact mono hd bound
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 2 * number.totient by linarith only [formula, multiplied])


theorem trial_prime (ds : List ℕ) (q : ℕ) (hq : q.Prime) :
    (ds.any (fun d => decide (1 < d) && decide (d < q) && q % d == 0)) = false := by
  rw [Bool.eq_false_iff]
  intro bad
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega


/-- If a prime divides N then no prime in its support is 1 modulo it. -/
theorem avoid {N : ℕ} (he : N = 2 * N.totient + 3) {p : ℕ} (hp : p ∈ N.primeFactors)
    (d : ℕ) (hd : d ∈ N.primeFactors) (hd5 : 5 ≤ d) : p % d ≠ 1 := by
  intro heq
  have hdt : d ∣ p - 1 := by
    have h := Nat.mod_add_div p d
    exact ⟨p / d, by omega⟩
  have hpt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at hpt
  have hd3 := OMA.R_oeis_a067843_R1_H1_R1.dvd_three_of_dvd he
    (Nat.dvd_of_mem_primeFactors hd) (hdt.trans hpt)
  have := Nat.le_of_dvd (by decide : 0 < 3) hd3
  omega

/-- Sieve the progression 6i+5. A retained composite is harmless, and
no prime in the support can be removed by trial division. -/
theorem bound_from_sieve {N : ℕ} (he : N = 2 * N.totient + 3)
    (hr : ∀ p ∈ N.primeFactors, p%6 = 5) (n L : ℕ) (allowed : ℕ → Bool)
    (ha : ∀ p ∈ N.primeFactors, allowed p = true)
    (ds : List ℕ)
    (hc : let D := 6*n+5
          let l := ((List.range n).map (fun i => 6*i+5)).filter fun q =>
            allowed q && !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
          l.length + L = 1024 ∧ l.prod * D^L < 2*(l.map (fun q => q-1)).prod*(D-1)^L) :
    1024 < N.primeFactors.card := by
  let D := 6*n+5
  let l := ((List.range n).map (fun i => 6*i+5)).filter fun q =>
    allowed q && !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
  have inj : Function.Injective (fun i : ℕ => 6*i+5) := by
    intro x y h
    change 6*x+5 = 6*y+5 at h
    omega
  have hl : l.Nodup := (List.nodup_range.map inj).filter _
  have hs (q : ℕ) (hq : q ∈ l.toFinset) : 1 < q ∧ q ≤ D := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    unfold D; omega
  have ho (q : ℕ) (hq : q ∈ N.primeFactors) (hnot : q ∉ l.toFinset) : D ≤ q := by
    by_contra! h
    have hmod := hr q hq
    apply hnot
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨q/6, List.mem_range.mpr (by unfold D at h; omega), by omega⟩
    · simp [ha q hq, trial_prime ds q (Nat.prime_of_mem_primeFactors hq)]
  by_contra! h
  have size : N.primeFactors.card ≤ l.toFinset.card + L := by
    rw [List.toFinset_card_of_nodup hl, hc.1]; exact h
  have hcert : (∏ q ∈ l.toFinset, q)*D^L < 2*(∏ q ∈ l.toFinset, (q-1))*(D-1)^L := by
    rw [List.prod_toFinset _ hl, List.prod_toFinset _ hl, List.map_id']
    exact hc.2
  have := half_certificate (slack := L) D (by unfold D; omega) l.toFinset
    (by omega : 0 < N) hs ho size hcert
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem count {N : ℕ} (he : N = 2*N.totient+3)
    (hr : ∀ p ∈ N.primeFactors, p%6 = 5) : 1024 < N.primeFactors.card := by
  by_cases h5 : 5 ∈ N.primeFactors
  · have f5 := fun p (hp : p ∈ N.primeFactors) => avoid he hp 5 h5 (by decide)
    by_cases h17 : 17 ∈ N.primeFactors
    · have f17 := fun p (hp : p ∈ N.primeFactors) => avoid he hp 17 h17 (by decide)
      by_cases h23 : 23 ∈ N.primeFactors
      · have f23 := fun p (hp : p ∈ N.primeFactors) => avoid he hp 23 h23 (by decide)
        exact bound_from_sieve he hr 2820 360
          (fun p => p%5 != 1 && p%17 != 1 && p%23 != 1)
          (fun p hp => by simp [f5 p hp, f17 p hp, f23 p hp])
          [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
          (by decide +kernel)
      · exact bound_from_sieve he hr 1800 559
          (fun p => p%5 != 1 && p%17 != 1 && p != 23)
          (fun p hp => by
            have hn : p ≠ 23 := by rintro rfl; contradiction
            simp [f5 p hp, f17 p hp, hn])
          [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
          (by decide +kernel)
    · exact bound_from_sieve he hr 1900 504 (fun p => p%5 != 1 && p != 17)
        (fun p hp => by
          have hn : p ≠ 17 := by rintro rfl; contradiction
          simp [f5 p hp, hn])
        [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
        (by decide +kernel)
  · by_cases h11 : 11 ∈ N.primeFactors
    · exact bound_from_sieve he hr 1200 604 (fun p => p != 5 && p%11 != 1)
        (fun p hp => by
          have hn : p ≠ 5 := by rintro rfl; contradiction
          simp [hn, avoid he hp 11 h11 (by decide)])
        [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
        (by decide +kernel)
    · exact bound_from_sieve he hr 950 647 (fun p => p != 5 && p != 11)
        (fun p hp => by
          have hn : p ≠ 5 := by rintro rfl; contradiction
          have hm : p ≠ 11 := by rintro rfl; contradiction
          simp [hn, hm])
        [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
        (by decide +kernel)

/-- The two largest factors correspond to complementary divisors of a number
computed from the prefix alone. The smaller divisor fixes both factors. -/
theorem smoothed_pair {A B x y : ℕ} (hb : 2 ≤ B) (hx : 5 ≤ x) (hxy : x < y)
    (he : A*x*y = B*(x-1)*(y-1)+3) :
    let C := B-A
    let M := A*B-3*C
    A < B ∧ ∃ d ∈ M.divisors, d < M/d ∧ C ∣ d+B ∧ C ∣ M/d+B ∧
      (d+B)/C = x ∧ (M/d+B)/C = y := by
  let C := B-A
  have hbx : B+3 < B*x := by nlinarith
  have h : A*x*y+B*x+B*y = B*x*y+B+3 := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ x by omega)
    have h2 := Nat.sub_add_cancel (show 1 ≤ y by omega)
    have h3 : B*((x-1)+1)*((y-1)+1) = B*x*y := by rw [h1,h2]
    nlinarith only [he,h3,congrArg (B * ·) h1,congrArg (B * ·) h2]
  have hab : A < B := by
    by_contra! hle
    have := Nat.mul_le_mul_right y (Nat.mul_le_mul_right x hle)
    omega
  have hc : A+C = B := Nat.add_sub_of_le hab.le
  have ht : C*x*y+B+3 = B*x+B*y := by
    nlinarith only [h,congrArg (fun z => z*x*y) hc]
  have hs : B < C*x := by
    by_contra! hle
    have := Nat.mul_le_mul_right y hle
    omega
  have cp : 0 < C := by omega
  have lt := Nat.mul_lt_mul_of_pos_left hxy cp
  let d := C*x-B
  let e := C*y-B
  have hd : d+B = C*x := Nat.sub_add_cancel hs.le
  have hE : e+B = C*y := Nat.sub_add_cancel (by omega)
  have fac : d*e + 3*C = A*B := by
    have hm : (d+B)*(e+B) + C*(B+3) = B*((d+B)+(e+B)) := by
      rw [hd,hE]
      nlinarith only [congrArg (C * ·) ht]
    nlinarith only [hm,congrArg (B * ·) hc]
  have dp : 0 < d := by omega
  have ep : 0 < e := by omega
  have hM : A*B-3*C = d*e := by omega
  refine ⟨hab, d, ?_, ?_⟩
  · rw [Nat.mem_divisors, hM]
    exact ⟨dvd_mul_right d e, (Nat.mul_pos dp ep).ne'⟩
  · rw [Nat.div_eq_of_eq_mul_right dp hM]
    exact ⟨by omega, ⟨x,hd⟩, ⟨y,hE⟩, Nat.div_eq_of_eq_mul_right cp hd,
      Nat.div_eq_of_eq_mul_right cp hE⟩

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H1_R1.H2 := by
  intro h₁ h₂ N hsq _ hmod _ he
  have hr : ∀ p ∈ N.primeFactors, p%6 = 5 := by
    intro p hp
    have hne : p ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hp; omega
    have := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne)
    have := hmod p hp
    omega
  have hcount := count he hr
  have hodd := Nat.odd_iff.mp (odd_card_primeFactors he hsq hmod)
  have hn := card_pos.mp (show 0 < N.primeFactors.card by omega)
  let y := N.primeFactors.max' hn
  have hy : y ∈ N.primeFactors := max'_mem _ _
  let T := N.primeFactors.erase y
  have ht : T.card = N.primeFactors.card-1 := card_erase_of_mem hy
  have htpos := card_pos.mp (show 0 < T.card by omega)
  let x := T.max' htpos
  have hx : x ∈ T := max'_mem _ _
  have hxn := (mem_erase.mp hx).2
  have hxy : x < y := lt_max'_of_mem_erase_max' _ _ hx
  let S := T.erase x
  have hs : S.card = T.card-1 := card_erase_of_mem hx
  have sub : S ⊆ N.primeFactors := fun _ hp => (mem_erase.mp (mem_erase.mp hp).2).2
  have good : ∀ p ∈ S, Nat.Prime p ∧ p%6 = 5 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (sub hp), hr p (sub hp)⟩
  have sep : ∀ p ∈ S, ∀ q ∈ S, p%q ≠ 1 := fun _ hp _ hq =>
    avoid he (sub hp) _ (sub hq) (by have := (good _ hq).2; omega)
  have top : ∀ p ∈ S, p < x := fun _ hp => lt_max'_of_mem_erase_max' _ _ hp
  let A := ∏ p ∈ S, p
  let B := 2 * ∏ p ∈ S, (p-1)
  have hb : 2 ≤ B := Nat.le_mul_of_pos_right _ (prod_pos fun p hp => by
    have := (good p hp).2; omega)
  have heads (f : ℕ → ℕ) : (∏ p ∈ S, f p) * f x * f y = ∏ p ∈ N.primeFactors, f p := by
    rw [show (∏ p ∈ S, f p) * f x = ∏ p ∈ T, f p from prod_erase_mul T f hx]
    exact prod_erase_mul _ f hy
  have e : A*x*y = B*(x-1)*(y-1)+3 := by
    calc
      _ = N := (heads (fun p => p)).trans (Nat.prod_primeFactors_of_squarefree hsq)
      _ = 2*N.totient+3 := he
      _ = _ := by
        rw [totient_eq_prod_of_squarefree hsq, ← heads (fun p => p-1)]
        dsimp only [B]; ring
  have hx6 := hr x hxn
  have hy6 := hr y hy
  obtain ⟨hab,d,hd,hlt,hdiv,hdiv',dx,dy⟩ := smoothed_pair hb (by omega) hxy e
  have size : 1023 ≤ S.card := by omega
  have parity : Odd S.card := Nat.odd_iff.mpr (by omega)
  have no := if h : 5 ∈ S then h₁ S size parity good sep h hab d hd hlt hdiv hdiv'
    else h₂ S size parity good sep h hab d hd hlt hdiv hdiv'
  dsimp only at no
  rw [dx,dy] at no
  exact no top hxy hx6 hy6 ⟨Nat.prime_of_mem_primeFactors hxn, Nat.prime_of_mem_primeFactors hy⟩

end OMA.R_oeis_a067843_R1_H1_R1_H2_R1
