import OMAReductions.R_oeis_a067730_R1_H2_R1_H2_R1

-- Reduction oeis-a067730.R1.H2.R1.H2.R1.H2.R1 of step oeis-a067730.R1.H2.R1.H2.R1.H2
-- Credit: @Cameron-Lyons

/-!
# Four-prime successors in A067730

For an even solution in this branch we prove that 7 divides the successor,
its fourth prime is 11, 13, 17 or 19, and the predecessor has exactly three
distinct prime factors. Its largest prime occurs to an odd power. We also bound the
other two primes and restrict the squarefree part of the successor.

The proof uses the Euler bound of @Iraeeee (PR 8908), divisor monotonicity
of @davidNbreslauer (PR 118619), and the branch of @vincentmele (PR 177935).
Related work on different branches includes PR 231124 by @bdolan02 and
PR 276497 by @vovakirdan. The statement was supplied by @chmillera-hub.

Primes are padded above n+1 when needed. Truncation raises their Euler
factors, so finite comparisons give necessary conditions even for unbounded
primes and exponents. If n-1=l*x² and n+1=r*y² with l,r squarefree, then
n²-l*r*(x*y)²=1. For each surviving discriminant we certify a fundamental
unit and use the trace recurrence modulo small integers or a finite cycle.
All the finite comparisons are checked by the kernel.
-/

namespace OMA.R_oeis_a067730_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset OMA.OddSigmaHelpers
open OMA.R_oeis_a067730_R1_H2_R1 (mono_divisor)

/-- The remaining successor support with fourth prime 11. -/
def H1 : Prop := ∀ n a b c r y : ℕ, 470 < n → Even n → (¬4∣n) →
    (∀ q : ℕ, q.Prime → 2 < q → q ≤ 23 → ¬q∣n) →
    11 ≤ a → a < b → b < c →
    (n-1).primeFactors = {a,b,c} → Odd ((n-1).factorization c) →
    (n+1).primeFactors = {3,5,7,11} → n+1 = y^2*r →
    ((a = 13 ∧ b ≤ 199 ∧ r ∈ ([7,11,15,1155] : List ℕ)) ∨
      (a = 17 ∧ b ≤ 61 ∧ r ∈ ([15,35,55,1155] : List ℕ)) ∨
      (a = 19 ∧ b ≤ 53 ∧ r ∈ ([3,15,231,1155] : List ℕ)) ∨
      (a = 23 ∧ b ≤ 43 ∧ r ∈ ([3,35,55,231] : List ℕ)) ∨
      (a = 29 ∧ b ≤ 37 ∧ r ∈ ([15,55] : List ℕ))) →
    sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

/-- The remaining successor support with fourth prime 13. -/
def H2 : Prop := ∀ n a b c r y : ℕ, 470 < n → Even n → (¬4∣n) →
    (∀ q : ℕ, q.Prime → 2 < q → q ≤ 23 → ¬q∣n) →
    11 ≤ a → a < b → b < c →
    (n-1).primeFactors = {a,b,c} → Odd ((n-1).factorization c) →
    (n+1).primeFactors = {3,5,7,13} → n+1 = y^2*r →
    ((a = 11 ∧ b ≤ 67 ∧ r ∈ ([7,35,39,195] : List ℕ)) ∨
      (a = 17 ∧ b ≤ 31 ∧ r ∈ ([15,35,195,455] : List ℕ)) ∨
      (a = 19 ∧ b ≤ 29 ∧ r ∈ ([3,15,455] : List ℕ))) →
    sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

/-- The remaining successor support with fourth prime 17. -/
def H3 : Prop := ∀ n a b c r y : ℕ, 470 < n → Even n → (¬4∣n) →
    (∀ q : ℕ, q.Prime → 2 < q → q ≤ 23 → ¬q∣n) →
    11 ≤ a → a < b → b < c →
    (n-1).primeFactors = {a,b,c} → Odd ((n-1).factorization c) →
    (n+1).primeFactors = {3,5,7,17} → n+1 = y^2*r →
    ((a = 11 ∧ b = 13 ∧ r ∈ ([7,255] : List ℕ))) →
    sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

/-- The remaining successor support with fourth prime 19. -/
def H4 : Prop := ∀ n a b c r y : ℕ, 470 < n → Even n → (¬4∣n) →
    (∀ q : ℕ, q.Prime → 2 < q → q ≤ 23 → ¬q∣n) →
    11 ≤ a → a < b → b < c →
    (n-1).primeFactors = {a,b,c} → Odd ((n-1).factorization c) →
    (n+1).primeFactors = {3,5,7,19} → n+1 = y^2*r →
    ((a = 11 ∧ b = 13 ∧ r ∈ ([7,19] : List ℕ))) →
    sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

open Pell Pell.Solution₁

-- Pell traces and fundamental units for the predecessor branch.
private lemma trace_step {d : ℤ} (a : Solution₁ d) (k : ℕ) :
    (a^(k+2)).x = 2*a.x*(a^(k+1)).x - (a^k).x := by
  rw [pow_succ, x_mul, pow_succ, x_mul, y_mul]
  linear_combination (a^k).x * (-a.prop)

private lemma trace_even {d : ℤ} (a : Solution₁ d) (k : ℕ) :
    (a^(2*k)).x % 2 = 1 := by
  rw [two_mul, pow_add, x_mul]
  have h := (a^k).prop_y
  rw [sq, sq] at h
  rw [h]
  omega

-- The positive generator has x at least m. This bounds the index of a candidate unit.
private lemma generator_test {d : ℤ} (u : Solution₁ d)
    (hx : 1 < u.x) (hy : 0 < u.y) (m : ℤ) (hm : 1 < m) (hb : m^2 ≤ d+1)
    (k₀ : ℕ) (hu : u.x < m^k₀)
    (check : ∀ a : Solution₁ d, ∀ j : ℕ, j < k₀ → (a^j).x = u.x → j=1) :
    IsFundamental u := by
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare
    (d_pos_of_one_lt_x hx) (d_nonsquare_of_one_lt_x hx)
  obtain ⟨k,hk⟩ := ha.eq_pow_of_nonneg (a:=u) (by omega) hy.le
  have hm' : m ≤ a.x := by
    have ht := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ a.y^2 by
      have := ha.2.1
      nlinarith) ha.d_pos.le
    by_contra! h
    nlinarith [a.prop, ha.1]
  have bound (j : ℕ) : m^j ≤ (a^j).x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : 0 ≤ (a^j).y := by
        cases j with
        | zero => simp
        | succ i => exact (y_pow_succ_pos ha.x_pos ha.2.1 i).le
      rw [pow_succ, pow_succ, x_mul]
      exact le_add_of_le_of_nonneg (mul_le_mul ih hm' (by omega) (x_pow_pos ha.x_pos j).le)
        (mul_nonneg ha.d_pos.le (mul_nonneg hj ha.2.1.le))
  have hsmall : k < k₀ := by
    by_contra! h
    have h' := (pow_le_pow_right₀ hm.le h).trans (bound k)
    rw [← hk] at h'
    omega
  have h1 := check a k hsmall (congrArg Solution₁.x hk.symm)
  rw [hk, h1, pow_one]
  exact ha

private lemma small_generator {d : ℤ} (u : Solution₁ d)
    (hx : 1 < u.x) (hy : 0 < u.y) (he : u.x % 2 = 0)
    (m : ℤ) (hm : 1 < m) (hb : m^2 ≤ d+1) (hu : u.x < m^3) :
    IsFundamental u := by
  apply generator_test u hx hy m hm hb 3 hu
  intro a j hj heq
  have h0 : (a^0).x % 2 = 1 := trace_even a 0
  have h2 : (a^2).x % 2 = 1 := trace_even a 1
  interval_cases j <;> omega

private lemma large_generator :
    IsFundamental (Solution₁.mk 1815985002068014634 2572425745603689
      (d:=498355) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 700 (by decide) (by decide) 7 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x % 2 = 1 := trace_even a 0
  have h2 : (a^2).x % 2 = 1 := trace_even a 1
  have h4 : (a^4).x % 2 = 1 := trace_even a 2
  have h6 : (a^6).x % 2 = 1 := trace_even a 3
  have h3 : (a^3).x ≠ 1815985002068014634 := by
    have nh : ∀ t : ZMod 7, 4*t^3-3*t ≠ 1815985002068014634 := by decide
    have hx : (a^3).x = 4*a.x^3-3*a.x := by
      rw [trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 7)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) hh
  have h5 : (a^5).x ≠ 1815985002068014634 := by
    have nh : ∀ t : ZMod 29, 16*t^5-20*t^3+5*t ≠ 1815985002068014634 := by decide
    have hx : (a^5).x = 16*a.x^5-20*a.x^3+5*a.x := by
      rw [trace_step a 3, trace_step a 2, trace_step a 1, trace_step a 0,
        pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 29)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 29) hh
  interval_cases j <;> omega

private lemma pell_one (n y : ℕ) (hn : 1 < n) (he : Even n)
    (h : n^2 = 1+1956955*y^2) : 41 ∣ n := by
  let u := Solution₁.mk 1447874 1035 (d:=1956955) (by decide)
  have gen := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    (by dsimp [u]) 1300 (by decide) (by decide) (by dsimp [u]; decide)
  let a := Solution₁.mk n y (d:=1956955) (by zify at h; linarith)
  obtain ⟨k, hk⟩ := gen.eq_pow_of_nonneg (a:=a)
    (show (0:ℤ) < n by omega) (show (0:ℤ) ≤ y by omega)
  have orbit (j : ℕ) : (u^j).x % 41 = 0 ∨ (u^j).x % 2 = 1 := by
    induction j using Nat.twoStepInduction with
    | zero => simp
    | one => rw [pow_one]; left; rfl
    | more j ih _ =>
      rw [trace_step, show u.x = 1447874 from rfl]
      omega
  have e := orbit k
  rw [← hk, show a.x = n from rfl] at e
  rw [Nat.even_iff] at he
  omega

private lemma pell_two (n y : ℕ) (hn : 1 < n) (hd : 13 ∣ n+1)
    (h : n^2 = 1+555*y^2) : 31 ∣ n+1 := by
  let u := Solution₁.mk 1814 77 (d:=555) (by decide)
  have gen := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    (by dsimp [u]) 23 (by decide) (by decide) (by dsimp [u]; decide)
  let a := Solution₁.mk n y (d:=555) (by zify at h; linarith)
  obtain ⟨k,hk⟩ := gen.eq_pow_of_nonneg (a:=a)
    (show (0:ℤ) < n by omega) (show (0:ℤ) ≤ y by omega)
  have orbit (j : ℕ) : (u^j).x % 403 = 1 ∨ (u^j).x % 403 = 202 ∨
      (u^j).x % 403 = 201 ∨ (u^j).x % 403 = 402 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 => simp
      | 1 => rw [pow_one]; right; left; rfl
      | 2 => rw [trace_step u 0, pow_zero, x_one, pow_one, show u.x=1814 from rfl]; decide
      | j+3 =>
        have h0 := ih j (by omega)
        rw [trace_step u (j+1), trace_step u j, show u.x=1814 from rfl]
        omega
  have e := orbit k
  rw [← hk, show a.x = n from rfl] at e
  omega

private lemma pell_three (n y : ℕ) (hn : 1 < n)
    (h : n^2 = 1+498355*y^2) : 23 ∣ n-1 := by
  let u := Solution₁.mk 1815985002068014634 2572425745603689 (d:=498355) (by decide)
  let a := Solution₁.mk n y (d:=498355) (by zify at h; linarith)
  obtain ⟨k,hk⟩ := large_generator.eq_pow_of_nonneg (a:=a)
    (show (0:ℤ) < n by omega) (show (0:ℤ) ≤ y by omega)
  have orbit (j : ℕ) : (u^j).x % 23 = 1 := by
    induction j using Nat.twoStepInduction with
    | zero => simp
    | one => rw [pow_one]; rfl
    | more j ih ih' =>
      rw [trace_step, show u.x = 1815985002068014634 from rfl]
      omega
  change a = u^k at hk
  have e := orbit k
  rw [← hk, show a.x = n from rfl] at e
  omega

-- Recover the prime supports, padding any unused slots with primes larger than n+1.
private lemma increasing_pair (s : Finset ℕ) (hs : s.card = 2) :
    ∃ a b : ℕ, a < b ∧ s = {a,b} := by
  obtain ⟨a,b,h,hs'⟩ := card_eq_two.mp hs
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨a,b,h,hs'⟩
  · exact ⟨b,a,h,hs'.trans (Finset.pair_comm _ _)⟩

private lemma distinct_sides (n p : ℕ) (hn : 1 < n) (hp : p ∈ (n-1).primeFactors)
    (hp' : p ∈ (n+1).primeFactors) (he : Even n) : False := by
  have dp := Nat.dvd_of_mem_primeFactors hp
  have dp' := Nat.dvd_of_mem_primeFactors hp'
  have dd : p ∣ 2 := by
    simpa only [show n+1-(n-1) = 2 by omega] using Nat.dvd_sub dp' dp
  have : p = 2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp dd
  rw [this] at dp'
  rw [Nat.even_iff] at he
  omega

set_option maxHeartbeats 600000 in
private lemma split_support (n : ℕ) (hn : 470<n) (he : Even n)
    (hl : (n-1).primeFactors.card ≤ 3) (hr : (n+1).primeFactors.card = 4)
    (h3 : 3 ∣ n+1) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n-1) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      11 ≤ a ∧ a < b ∧ 11 ≤ c ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (n+1).primeFactors = {3,5,c,d} ∧ (n-1).primeFactors ⊆ {7,a,b} ∧
      (b < 53 → (n-1).primeFactors = {7,a,b}) := by
  have h3' := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3),h3,by omega⟩
  have h5' := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,by omega⟩
  have h7' := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 7),h7,by omega⟩
  have h2 : (¬ 2 ∣ n+1) ∧ (¬ 2 ∣ n-1) := by rw [Nat.even_iff] at he; omega
  let S := ((n+1).primeFactors.erase 3).erase 5
  have ss : S.card = 2 := by
    dsimp [S]
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,h5'⟩),
      card_erase_of_mem h3',hr]
  obtain ⟨c,d,hcd,hS⟩ := increasing_pair S ss
  have high : ∀ p ∈ ({c,d} : Finset ℕ), p.Prime ∧ 11 ≤ p ∧ p ∣ n+1 := by
    intro p hp
    rw [← hS] at hp
    obtain ⟨ne5,hp⟩ := mem_erase.mp hp
    obtain ⟨ne3,hp⟩ := mem_erase.mp hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    refine ⟨pp, ?_, dv⟩
    have ne7 : p ≠ 7 := by
      rintro rfl
      exact distinct_sides _ _ (by omega) h7' hp he
    have ne2 : p ≠ 2 := by rintro rfl; exact h2.1 dv
    by_contra! hc
    interval_cases p <;> contradiction
  obtain ⟨cp,c0,cdiv⟩ := high c (by simp)
  obtain ⟨dp,d0,ddiv⟩ := high d (by simp)
  have hR : (n+1).primeFactors = {3,5,c,d} := by
    rw [show ({3,5,c,d} : Finset ℕ) = insert 3 (insert 5 S) by rw [hS]]
    dsimp [S]
    rw [insert_erase (mem_erase.mpr ⟨by decide,h5'⟩),insert_erase h3']
  obtain ⟨p,pl,pp⟩ := Nat.exists_infinite_primes (n+2)
  obtain ⟨q,ql,qp⟩ := Nat.exists_infinite_primes (p+1)
  let T := (n-1).primeFactors.erase 7
  have tc : T.card ≤ 2 := by
    dsimp [T]
    rw [card_erase_of_mem h7']
    omega
  have big : 2 ≤ (T ∪ {p,q}).card := by
    have pq : p ≠ q := by omega
    exact le_trans (by simp [pq] : 2 ≤ ({p,q} : Finset ℕ).card)
      (card_le_card (subset_union_right (s₁ := T)))
  obtain ⟨U,tu,ut,uc⟩ := exists_subsuperset_card_eq
    (show T ⊆ T ∪ {p,q} from subset_union_left) tc big
  obtain ⟨a,b,hab,hU⟩ := increasing_pair U uc
  have asc (z : ℕ) (hz : z ∈ U) :
      z.Prime ∧ 11 ≤ z ∧ z ≠ c ∧ z ≠ d ∧ (z < 53 → z ∈ T) := by
    have notR (zl : n+1<z) : z≠c ∧ z≠d := by
      have := Nat.le_of_dvd (by omega : 0<n+1) cdiv
      have := Nat.le_of_dvd (by omega : 0<n+1) ddiv
      omega
    rcases mem_union.mp (ut hz) with ht | hx
    · obtain ⟨hne,hz'⟩ := mem_erase.mp ht
      have pr := Nat.prime_of_mem_primeFactors hz'
      have hnot : z ∉ (n+1).primeFactors := fun hx =>
        distinct_sides n z (by omega) hz' hx he
      simp only [hR,mem_insert,mem_singleton,not_or] at hnot
      refine ⟨pr, ?_, hnot.2.2.1, hnot.2.2.2, fun _ => ht⟩
      have ne2 : z ≠ 2 := by rintro rfl; exact h2.2 (Nat.dvd_of_mem_primeFactors hz')
      obtain ⟨ne3,ne5,_⟩ := hnot
      by_contra! hc
      interval_cases z <;> contradiction
    · simp only [mem_insert,mem_singleton] at hx
      have nz : n+1 < z := by omega
      exact ⟨by rcases hx with rfl | rfl <;> assumption, by omega,
        (notR nz).1,(notR nz).2,by intro; omega⟩
  obtain ⟨ap,a0,ac,ad,at'⟩ := asc a (by simp [hU])
  obtain ⟨bp,_,bc,bd,bt'⟩ := asc b (by simp [hU])
  rw [hU] at tu
  have ha : (n-1).primeFactors ⊆ {7,a,b} := by
    convert Finset.insert_subset_insert (a:=7) tu using 1
    exact (insert_erase h7').symm
  refine ⟨a,b,c,d,ap,bp,cp,dp,a0,hab,c0,hcd,ac,ad,bc,bd,hR,ha,?_⟩
  intro hsmall
  exact Subset.antisymm ha (by
    have ma := (mem_erase.mp (at' (by omega))).2
    have mb := (mem_erase.mp (bt' hsmall)).2
    simp [insert_subset_iff, h7', ma, mb])

-- The six divisors of 4m used here give a strict bound even after replacing n by n+1.
private lemma sigma_base (n : ℕ) (hn : 470 < n) (he : Even n) :
    7*(n+1) < 2*sigma 1 (2*n) := by
  obtain ⟨m,rfl⟩ := he
  have hm : 4 < m := by omega
  have hh : ({1,2,4,m,2*m,4*m} : Finset ℕ) ⊆ (4*m).divisors := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact ⟨2*m,by ring⟩
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨2,by ring⟩
    · exact dvd_rfl
  have h := sum_le_sum_of_subset (f := fun d : ℕ => d) hh
  simp only [sum_insert (by simp; omega : (1:ℕ) ∉ ({2,4,m,2*m,4*m} : Finset ℕ)),
    sum_insert (by simp; omega : (2:ℕ) ∉ ({4,m,2*m,4*m} : Finset ℕ)),
    sum_insert (by simp; omega : (4:ℕ) ∉ ({m,2*m,4*m} : Finset ℕ)),
    sum_insert (by simp; omega : m ∉ ({2*m,4*m} : Finset ℕ)),
    sum_insert (by simp; omega : 2*m ∉ ({4*m} : Finset ℕ)), sum_singleton] at h
  rw [show 2*(m+m)=4*m by omega, sigma_one_apply]
  omega

-- For any cap B ≥ 2 the truncated prime gives a valid upper weight.
private lemma euler (B : ℕ) (hB : 2 ≤ B) (m : ℕ) (hm : m ≠ 0) (s : Finset ℕ)
    (sub : m.primeFactors ⊆ s) (large : ∀ p ∈ s, 2 ≤ p) :
    (sigma 1 m : ℚ) ≤ (∏ p ∈ s, ((min p B : ℕ) : ℚ) / (((min p B : ℕ) : ℚ)-1)) * m := by
  let w := fun p : ℕ => ((min p B : ℕ) : ℚ) / (((min p B : ℕ) : ℚ)-1)
  have maj (p : ℕ) (h : 2 ≤ p) : 1 ≤ w p ∧ w p + p ≤ w p * p := by
    have lo : 2 ≤ ((min p B : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ min p B by omega)
    have hi : ((min p B : ℕ) : ℚ) ≤ p := by exact_mod_cast min_le_left p B
    have hp : 0 < ((min p B : ℕ) : ℚ)-1 := by linarith
    dsimp [w]
    constructor <;> field_simp <;> linarith
  have le := sigma_upper hm w (fun p hp => maj p (large p (sub hp)))
  have inc : ∏ p ∈ m.primeFactors, w p ≤ ∏ p ∈ s, w p :=
    prod_le_prod_of_subset_of_one_le sub
      (fun p hp => zero_le_one.trans (maj p (large p (sub hp))).1)
      (fun p hp _ => (maj p (large p hp)).1)
  exact le.trans (mul_le_mul_of_nonneg_right inc (by positivity))

private lemma upper (n a b c d : ℕ) (hn : 470 < n)
    (ha : 11 ≤ a) (hab : a < b) (hc : 11 ≤ c) (hcd : c < d)
    (hs : (n-1).primeFactors ⊆ {7,a,b}) (ht : (n+1).primeFactors = {3,5,c,d})
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) :
    let f := fun i : ℕ => (i:ℚ)/((i:ℚ)-1)
    (sigma 1 (2*n) : ℚ) ≤ (n+1 : ℚ) * (7/6 * (f (min a 53) * f (min b 53)) +
      15/8 * (f (min c 53) * f (min d 53))) := by
  have L := euler 53 (by decide) _ (by omega) _ hs (by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    omega)
  have R := euler 53 (by decide) (n+1) (by omega) {3,5,c,d} (by rw [ht]) (by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    omega)
  rw [prod_insert (by simp; omega : 7 ∉ ({a,b} : Finset ℕ)),
    prod_insert (by simp; omega : a ∉ ({b} : Finset ℕ)), prod_singleton] at L
  rw [prod_insert (by simp; omega : 3 ∉ ({5,c,d} : Finset ℕ)),
    prod_insert (by simp; omega : 5 ∉ ({c,d} : Finset ℕ)),
    prod_insert (by simp; omega : c ∉ ({d} : Finset ℕ)), prod_singleton] at R
  norm_num [-Nat.cast_min, Nat.cast_sub (show 1 ≤ n by omega)] at L R
  have ma : 2 ≤ ((min a 53 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ min a 53 by omega)
  have mb : 2 ≤ ((min b 53 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ min b 53 by omega)
  have nn : 0 ≤ ((min a 53 : ℕ) : ℚ)/(((min a 53 : ℕ) : ℚ)-1) *
      (((min b 53 : ℕ) : ℚ)/(((min b 53 : ℕ) : ℚ)-1)) :=
    mul_nonneg (div_nonneg (by positivity) (by linarith)) (div_nonneg (by positivity) (by linarith))
  rw [← heq, Nat.cast_add]
  dsimp only
  linarith only [L,R,nn]

private lemma clear_factors {a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h : 7/2 < (7/6 : ℚ) * (a/((a:ℚ)-1) * (b/((b:ℚ)-1))) +
      15/8 * (c/((c:ℚ)-1) * (d/((d:ℚ)-1)))) :
    84*(a-1)*(b-1)*(c-1)*(d-1) < 28*a*b*(c-1)*(d-1) + 45*c*d*(a-1)*(b-1) := by
  have pa : (0:ℚ) < a-1 := by exact sub_pos.mpr (by exact_mod_cast ha)
  have pb : (0:ℚ) < b-1 := by exact sub_pos.mpr (by exact_mod_cast hb)
  have pc : (0:ℚ) < c-1 := by exact sub_pos.mpr (by exact_mod_cast hc)
  have pd : (0:ℚ) < d-1 := by exact sub_pos.mpr (by exact_mod_cast hd)
  field_simp at h
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 1 ≤ b by omega),
    Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_sub (show 1 ≤ d by omega)]
  linarith only [h]

-- When 7 divides n−1, only eighteen supports pass the Euler bound.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private lemma bound_table :
    ∀ a ∈ ([11,13,17,19,23,29,31,37,41,43,47,53] : List ℕ),
    ∀ b ∈ ([11,13,17,19,23,29,31,37,41,43,47,53] : List ℕ),
    ∀ c ∈ ([11,13,17,19,23,29,31,37,41,43,47,53] : List ℕ),
    ∀ d ∈ ([11,13,17,19,23,29,31,37,41,43,47,53] : List ℕ),
    (a < b ∨ b = 53) → (c < d ∨ d = 53) →
    (a ≠ c ∨ a = 53) → (a ≠ d ∨ a = 53) → (b ≠ c ∨ b = 53) → (b ≠ d ∨ b = 53) →
    84*(a-1)*(b-1)*(c-1)*(d-1) < 28*a*b*(c-1)*(d-1) + 45*c*d*(a-1)*(b-1) →
    (a,b,c,d) ∈ [(17,19,11,13), (17,23,11,13), (17,29,11,13),
      (17,31,11,13), (17,37,11,13), (17,41,11,13),
      (17,43,11,13), (17,47,11,13), (19,23,11,13),
      (19,29,11,13), (19,31,11,13), (19,37,11,13),
      (13,19,11,17), (13,23,11,17), (13,29,11,17),
      (13,17,11,19), (11,19,13,17), (11,17,13,19)] := by decide +kernel

-- Taking squarefree parts leaves three discriminants.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma square_table :
    ∀ t ∈ ([(17,19,11,13), (17,23,11,13), (17,29,11,13),
      (17,31,11,13), (17,37,11,13), (17,41,11,13),
      (17,43,11,13), (17,47,11,13), (19,23,11,13),
      (19,29,11,13), (19,31,11,13), (19,37,11,13),
      (13,19,11,17), (13,23,11,17), (13,29,11,17),
      (13,17,11,19), (11,19,13,17), (11,17,13,19)] : List (ℕ × ℕ × ℕ × ℕ)),
    let (a,b,c,d) := t
    ∀ L ∈ ({7,a,b} : Finset ℕ).powerset, ∀ R ∈ ({3,5,c,d} : Finset ℕ).powerset,
    let l := ∏ p ∈ L, p
    let r := ∏ p ∈ R, p
    l % 4 = 1 → (l+2) % 8 = r % 8 →
    (∃ z : Fin 3, (l*z.val^2+2)%3=0) →
    (∃ z : Fin 5, (l*z.val^2+2)%5=0) →
    (∃ z : Fin c, (l*z.val^2+2)%c=0) →
    (∃ z : Fin d, (l*z.val^2+2)%d=0) →
    (∃ z : Fin 7, r*z.val^2%7=2) →
    (∃ z : Fin a, r*z.val^2%a=2) →
    (∃ z : Fin b, r*z.val^2%b=2) →
    (l=2737 ∧ r=715 ∧ a=17 ∧ b=23 ∧ c=11 ∧ d=13) ∨
    (l=37 ∧ r=15 ∧ c=11 ∧ d=13) ∨
    (l=697 ∧ r=715 ∧ a=17 ∧ b=41) := by decide +kernel

private lemma cap_prime (z : ℕ) (pr : z.Prime) (lo : 11 ≤ z) :
    min z 53 ∈ ([11,13,17,19,23,29,31,37,41,43,47,53] : List ℕ) := by
  by_cases h : z ≤ 53
  · rw [min_eq_left h]
    interval_cases z <;> first | contradiction | decide
  rw [min_eq_right (by omega)]
  decide

set_option maxHeartbeats 600000 in
private lemma narrow_L (n a b c d : ℕ) (hn : 470<n) (he : Even n)
    (ap : a.Prime) (bp : b.Prime) (cp : c.Prime) (dp : d.Prime)
    (ha : 11 ≤ a) (hab : a < b) (hc : 11 ≤ c) (hcd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hs : (n-1).primeFactors ⊆ {7,a,b}) (ht : (n+1).primeFactors = {3,5,c,d})
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) :
    b < 53 ∧ (a,b,c,d) ∈ [(17,19,11,13), (17,23,11,13), (17,29,11,13),
      (17,31,11,13), (17,37,11,13), (17,41,11,13),
      (17,43,11,13), (17,47,11,13), (19,23,11,13),
      (19,29,11,13), (19,31,11,13), (19,37,11,13),
      (13,19,11,17), (13,23,11,17), (13,29,11,17),
      (13,17,11,19), (11,19,13,17), (11,17,13,19)] := by
  have lo : (7:ℚ)*(n+1) < 2*(sigma 1 (2*n):ℚ) := by exact_mod_cast sigma_base n hn he
  have up := upper _ _ _ _ _ hn ha hab hc hcd hs ht heq
  dsimp only at up
  have h := clear_factors (a:=min a 53) (b:=min b 53) (c:=min c 53) (d:=min d 53)
    (by omega) (by omega) (by omega) (by omega)
    ((mul_lt_mul_iff_right₀ (show (0:ℚ) < n+1 by positivity)).mp (by linarith only [lo,up]))
  have T := bound_table _ (cap_prime a ap ha) _ (cap_prime b bp (by omega))
    _ (cap_prime c cp hc) _ (cap_prime d dp (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  have short : ∀ t ∈ ([(17,19,11,13), (17,23,11,13), (17,29,11,13),
      (17,31,11,13), (17,37,11,13), (17,41,11,13),
      (17,43,11,13), (17,47,11,13), (19,23,11,13),
      (19,29,11,13), (19,31,11,13), (19,37,11,13),
      (13,19,11,17), (13,23,11,17), (13,29,11,17),
      (13,17,11,19), (11,19,13,17), (11,17,13,19)] : List (ℕ × ℕ × ℕ × ℕ)),
      let (i,j,k,l) := t
      i < 53 ∧ j < 53 ∧ k < 53 ∧ l < 53 := by decide +kernel
  have bounded := short _ T
  dsimp only at bounded
  rw [min_eq_left (show a ≤ 53 by omega), min_eq_left (show b ≤ 53 by omega),
      min_eq_left (show c ≤ 53 by omega), min_eq_left (show d ≤ 53 by omega)] at T
  exact ⟨by omega,T⟩

private lemma square_residue (z q : ℕ) (h : ¬ 2 ∣ z^2*q) : z^2%8=1 := by
  have odd : ¬ 2 ∣ z := fun h' => h (dvd_mul_of_dvd_left (dvd_pow h' (by decide : 2 ≠ 0)) _)
  rw [Nat.pow_mod]
  have b : z%8 < 8 := Nat.mod_lt _ (by decide)
  generalize he : z%8 = k at b ⊢
  interval_cases k <;> omega

private lemma residue_pair {n x y l r : ℕ} (hn : 470<n) (he : Even n) (h4 : ¬4∣n)
    (hx : x^2*l=n-1) (hy : y^2*r=n+1) :
    l%4=1 ∧ (l+2)%8=r%8 := by
  rw [Nat.even_iff] at he
  have hx' := square_residue x l (by omega)
  have hy' := square_residue y r (by omega)
  have ha := congrArg (fun z : ℕ => z%8) hx
  have hb := congrArg (fun z : ℕ => z%8) hy
  rw [Nat.mul_mod,hx',one_mul,Nat.mod_mod] at ha
  rw [Nat.mul_mod,hy',one_mul,Nat.mod_mod] at hb
  omega

private lemma mod_plus {n x l p : ℕ} (hn : 470<n) (hx : x^2*l=n-1)
    (hp : p ∈ (n+1).primeFactors) : ∃ z : Fin p, (l*z.val^2+2)%p=0 := by
  refine ⟨⟨x%p, Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos⟩, ?_⟩
  have h := (((Nat.mod_modEq x p).pow 2).mul_left l).add_right 2
  rw [mul_comm l (x^2), hx, show n-1+2=n+1 by omega] at h
  exact Eq.trans (h.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)))
    (Nat.zero_mod _)

private lemma mod_minus {n y r p : ℕ} (hn : 470<n) (hy : y^2*r=n+1)
    (hp : p ∈ (n-1).primeFactors) (hp' : 2<p) : ∃ z : Fin p, r*z.val^2%p=2 := by
  refine ⟨⟨y%p, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have h := ((Nat.mod_modEq y p).pow 2).mul_left r
  rw [mul_comm r (y^2), hy, show n+1=n-1+2 by omega] at h
  have minus := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)).add_right 2
  rw [zero_add] at minus
  exact Eq.trans (h.trans minus) (Nat.mod_eq_of_lt hp')

private lemma pell_equation {n x y l r : ℕ} (hn : 470<n)
    (hx : x^2*l=n-1) (hy : y^2*r=n+1) :
    n^2 = 1+(l*r)*(x*y)^2 := by
  have h : (l*r)*(x*y)^2=(n-1)*(n+1) := by rw [← hx,← hy]; ring
  rw [h]
  zify [show 1 ≤ n by omega]
  ring

private lemma short_square {m l x : ℕ} (hm : 0 < m) (hx : x^2*l=m)
    (s : Finset ℕ) (hs : m.primeFactors=s) : l.primeFactors ∈ s.powerset := by
  rw [← hs]
  exact mem_powerset.mpr (Nat.primeFactors_mono ⟨x^2, hx.symm.trans (mul_comm _ _)⟩ hm.ne')

private lemma impossible_41 (n : ℕ) (hn : 470<n) (he : Even n)
    (hs : (n-1).primeFactors ⊆ {7,17,23}) (ht : (n+1).primeFactors = {3,5,11,13})
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) (hx : 41 ∣ n) : False := by
  rw [Nat.even_iff] at he
  have lo : (2*(n:ℚ))*294 ≤ 164*(sigma 1 (2*n):ℚ) := by
    have m := mono_divisor (N:=2*n) (d:=164) (by omega) (by omega)
    rw [show sigma 1 164 = 294 by decide] at m
    exact_mod_cast m
  have up := upper n 17 23 11 13 hn (by decide) (by decide) (by decide) (by decide) hs ht heq
  norm_num at up
  linarith [show (470:ℚ)<n by exact_mod_cast hn]

-- This disposes of the entire branch where 7 divides n−1.
set_option maxHeartbeats 900000 in
private lemma seven_left (n : ℕ) (hn : 470<n) (he : Even n)
    (hl : (n-1).primeFactors.card ≤ 3) (hr : (n+1).primeFactors.card = 4)
    (h4 : ¬4∣n) (h3 : 3 ∣ n+1) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n-1)
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) : False := by
  obtain ⟨a,b,c,d,ap,bp,cp,dp,ha,hab,hc,hcd,ac,ad,bc,bd,ht,hs,small⟩ :=
    split_support n hn he hl hr h3 h5 h7
  obtain ⟨hb,T⟩ := narrow_L n a b c d hn he ap bp cp dp ha hab hc hcd ac ad bc bd hs ht heq
  have hS := small hb
  obtain ⟨l,x,_,_,hx,ls⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n-1 by omega)
  obtain ⟨r,y,_,_,hy,rs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n+1 by omega)
  have U := square_table (a,b,c,d) T _ (short_square (by omega) hx _ hS)
    _ (short_square (by omega) hy _ ht)
  dsimp only at U
  rw [Nat.prod_primeFactors_of_squarefree ls,Nat.prod_primeFactors_of_squarefree rs] at U
  obtain ⟨e1,e2⟩ := residue_pair hn he h4 hx hy
  have m := U e1 e2 (mod_plus hn hx (by simp [ht])) (mod_plus hn hx (by simp [ht]))
    (mod_plus hn hx (by simp [ht])) (mod_plus hn hx (by simp [ht]))
    (mod_minus hn hy (by simp [hS]) (by decide)) (mod_minus hn hy (by simp [hS]) (by omega))
    (mod_minus hn hy (by simp [hS]) (by omega))
  have pell := pell_equation hn hx hy
  clear U T small
  have hn1 : 1 < n := by omega
  have hn0 : n-1 ≠ 0 := by omega
  rcases m with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact impossible_41 n hn he hs ht heq (pell_one n (x*y) hn1 he pell)
  · have th : 13 ∣ n+1 := Nat.dvd_of_mem_primeFactors (by simp [ht])
    have h31 := pell_two n (x*y) hn1 th pell
    have bad := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 31), h31, Nat.succ_ne_zero n⟩
    simp [ht] at bad
  · have h23 := pell_three n (x*y) hn1 pell
    have bad := hs (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 23), h23, hn0⟩)
    simp at bad

-- From now on 7 divides n+1.
private lemma increasing_triple (s : Finset ℕ) (hs : s.card=3) :
    ∃ a b c : ℕ, a<b ∧ b<c ∧ s={a,b,c} := by
  let a := s.min' (card_pos.mp (by omega))
  have h : a ∈ s := min'_mem _ _
  obtain ⟨b,c,hbc,ht⟩ := increasing_pair (s.erase a) (by rw [card_erase_of_mem h,hs])
  obtain ⟨ne,hb⟩ := mem_erase.mp (show b ∈ s.erase a by simp [ht])
  have ab := lt_of_le_of_ne (min'_le s b hb) ne.symm
  exact ⟨a,b,c,ab,hbc,by rw [← ht,insert_erase h]⟩

private lemma big_primes {z n p u v w : ℕ} (hn : 470<n) (hu : n+2 ≤ u)
    (hv : u+1 ≤ v) (hw : v+1 ≤ w) (pu : u.Prime) (pv : v.Prime) (pw : w.Prime)
    (hp : p ≤ n+1) (hz : z ∈ ({u,v,w} : Finset ℕ)) :
    z.Prime ∧ 11 ≤ z ∧ z ≠ p ∧ (z < 211 → z ∈ (n-1).primeFactors) := by
  simp only [mem_insert,mem_singleton] at hz
  exact ⟨by rcases hz with rfl|rfl|rfl <;> assumption, by omega, by omega, by intro; omega⟩

private lemma above_seven (z : ℕ) (pr : z.Prime)
    (h2 : z ≠ 2) (h3 : z ≠ 3) (h5 : z ≠ 5) (h7 : z ≠ 7) : 11 ≤ z := by
  by_contra! h
  interval_cases z <;> contradiction

set_option maxHeartbeats 900000 in
private lemma split_right (n : ℕ) (hn : 470<n) (he : Even n)
    (hl : (n-1).primeFactors.card ≤ 3) (hr : (n+1).primeFactors.card = 4)
    (h3 : 3 ∣ n+1) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n+1) :
    ∃ p a b c : ℕ, p.Prime ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
      11 ≤ p ∧ 11 ≤ a ∧ a < b ∧ b < c ∧ a ≠ p ∧ b ≠ p ∧ c ≠ p ∧
      (n+1).primeFactors = {3,5,7,p} ∧ (n-1).primeFactors ⊆ {a,b,c} ∧
      (a < 211 → a ∈ (n-1).primeFactors) ∧ (b < 211 → b ∈ (n-1).primeFactors) ∧
      (c < 211 → (n-1).primeFactors = {a,b,c}) := by
  have h3' := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3),h3,by omega⟩
  have h5' := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,by omega⟩
  have h7' := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 7),h7,by omega⟩
  have h2 : (¬ 2 ∣ n+1) ∧ (¬ 2 ∣ n-1) := by rw [Nat.even_iff] at he; omega
  let S := (((n+1).primeFactors.erase 3).erase 5).erase 7
  have h57 := mem_erase.mpr ⟨(by decide : 5 ≠ 3),h5'⟩
  have h77 := mem_erase.mpr ⟨(by decide : 7 ≠ 5),mem_erase.mpr ⟨(by decide : 7 ≠ 3),h7'⟩⟩
  have ss : S.card = 1 := by
    dsimp [S]
    rw [card_erase_of_mem h77,card_erase_of_mem h57,card_erase_of_mem h3',hr]
  obtain ⟨p,hS⟩ := card_eq_one.mp ss
  have pm : p ∈ S := by simp [hS]
  obtain ⟨ne7,pm⟩ := mem_erase.mp pm
  obtain ⟨ne5,pm⟩ := mem_erase.mp pm
  obtain ⟨ne3,pm⟩ := mem_erase.mp pm
  have pp := Nat.prime_of_mem_primeFactors pm
  have ph : 11 ≤ p := by
    have ne2 : p ≠ 2 := by rintro rfl; exact h2.1 (Nat.dvd_of_mem_primeFactors pm)
    exact above_seven _ pp ne2 ne3 ne5 ne7
  have hR : (n+1).primeFactors = {3,5,7,p} := by
    rw [← hS]
    dsimp [S]
    rw [insert_erase h77,insert_erase h57,insert_erase h3']
  obtain ⟨u,hu,pu⟩ := Nat.exists_infinite_primes (n+2)
  obtain ⟨v,hv,pv⟩ := Nat.exists_infinite_primes (u+1)
  obtain ⟨w,hw,pw⟩ := Nat.exists_infinite_primes (v+1)
  let T := (n-1).primeFactors
  have big : 3 ≤ (T ∪ {u,v,w}).card := by
    have h : 3 ≤ ({u,v,w} : Finset ℕ).card := by
      simp [show u ≠ v by omega,show u ≠ w by omega,show v ≠ w by omega]
    exact h.trans (card_le_card (subset_union_right (s₁ := T)))
  obtain ⟨U,tu,ut,uc⟩ := exists_subsuperset_card_eq
    (show T ⊆ T ∪ {u,v,w} from subset_union_left) hl big
  obtain ⟨a,b,c,hab,hbc,hU⟩ := increasing_triple U uc
  have asc (z : ℕ) (hz : z ∈ U) : z.Prime ∧ 11 ≤ z ∧ z ≠ p ∧ (z < 211 → z ∈ T) := by
    rcases mem_union.mp (ut hz) with ht | hx
    · have pr := Nat.prime_of_mem_primeFactors ht
      have hnot : z ∉ (n+1).primeFactors := fun h => distinct_sides n z (by omega) ht h he
      simp only [hR,mem_insert,mem_singleton,not_or] at hnot
      obtain ⟨n3,n5,n7,np⟩ := hnot
      refine ⟨pr, ?_, np, fun _ => ht⟩
      have ne2 : z ≠ 2 := by rintro rfl; exact h2.2 (Nat.dvd_of_mem_primeFactors ht)
      exact above_seven _ pr ne2 n3 n5 n7
    · have := Nat.le_of_dvd (by omega : 0<n+1) (Nat.dvd_of_mem_primeFactors pm)
      exact big_primes hn hu hv hw pu pv pw this hx
  obtain ⟨ap,a0,an,at'⟩ := asc a (by simp [hU])
  obtain ⟨bp,_,bn,bt'⟩ := asc b (by simp [hU])
  obtain ⟨cp,_,cn,ct'⟩ := asc c (by simp [hU])
  rw [hU] at tu
  refine ⟨p,a,b,c,pp,ap,bp,cp,ph,a0,hab,hbc,an,bn,cn,hR,tu,at',bt',?_⟩
  intro hc
  exact Subset.antisymm tu (by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨at' (by omega),bt' (by omega),ct' hc⟩)

-- For the larger successor primes, separate two unbounded families from 57 finite supports.
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
private lemma right_table :
    ∀ p ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83] : List ℕ),
    ∀ a ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83] : List ℕ), (a ≠ p ∨ a=83) →
    ∀ b ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83] : List ℕ), (b ≠ p ∨ b=83) → (a<b ∨ b=83) →
    ∀ c ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83] : List ℕ), (c ≠ p ∨ c=83) → (b<c ∨ c=83) →
    56*(a-1)*(b-1)*(c-1)*(p-1) < 16*a*b*c*(p-1) + 35*p*(a-1)*(b-1)*(c-1) →
    (p=11 ∧ a≤29) ∨ (p=13 ∧ a≤19 ∧ b≤71) ∨
    ((p=17 ∨ p=19) ∧ a=11 ∧ b=13) ∨
    (p<83 ∧ a<83 ∧ b<83 ∧ c<83 ∧ (p,a,b,c) ∈ [(17,11,19,23), (17,11,19,29), (17,11,19,31), (17,11,19,37),
      (17,11,19,41), (17,11,19,43), (17,11,19,47), (17,11,19,53),
      (17,11,19,59), (17,11,19,61), (17,11,19,67), (17,11,19,71),
      (17,11,19,73), (17,11,19,79), (17,11,23,29), (17,11,23,31),
      (17,11,23,37), (17,11,23,41), (17,11,23,43), (17,11,29,31),
      (17,13,19,23), (17,13,19,29), (17,13,19,31), (19,11,17,23),
      (19,11,17,29), (19,11,17,31), (19,11,17,37), (19,11,17,41),
      (19,11,17,43), (19,11,17,47), (19,11,17,53), (19,11,23,29),
      (19,13,17,23), (19,13,17,29), (23,11,13,17), (23,11,13,19),
      (23,11,13,29), (23,11,13,31), (23,11,13,37), (23,11,13,41),
      (23,11,13,43), (23,11,13,47), (23,11,13,53), (23,11,17,19),
      (23,13,17,19), (29,11,13,17), (29,11,13,19), (29,11,13,23),
      (31,11,13,17), (31,11,13,19), (31,11,13,23), (37,11,13,17),
      (37,11,13,19), (41,11,13,17), (41,11,13,19), (43,11,13,17),
      (47,11,13,17)]) := by decide +kernel

-- Tests at the primes in the two supports leave seven discriminants.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private lemma right_square :
    ∀ t ∈ ([(17,11,19,23), (17,11,19,29), (17,11,19,31), (17,11,19,37),
      (17,11,19,41), (17,11,19,43), (17,11,19,47), (17,11,19,53),
      (17,11,19,59), (17,11,19,61), (17,11,19,67), (17,11,19,71),
      (17,11,19,73), (17,11,19,79), (17,11,23,29), (17,11,23,31),
      (17,11,23,37), (17,11,23,41), (17,11,23,43), (17,11,29,31),
      (17,13,19,23), (17,13,19,29), (17,13,19,31), (19,11,17,23),
      (19,11,17,29), (19,11,17,31), (19,11,17,37), (19,11,17,41),
      (19,11,17,43), (19,11,17,47), (19,11,17,53), (19,11,23,29),
      (19,13,17,23), (19,13,17,29), (23,11,13,17), (23,11,13,19),
      (23,11,13,29), (23,11,13,31), (23,11,13,37), (23,11,13,41),
      (23,11,13,43), (23,11,13,47), (23,11,13,53), (23,11,17,19),
      (23,13,17,19), (29,11,13,17), (29,11,13,19), (29,11,13,23),
      (31,11,13,17), (31,11,13,19), (31,11,13,23), (37,11,13,17),
      (37,11,13,19), (41,11,13,17), (41,11,13,19), (43,11,13,17),
      (47,11,13,17)] : List (ℕ × ℕ × ℕ × ℕ)),
    let (p,a,b,c) := t
    ∀ L ∈ ({a,b,c} : Finset ℕ).powerset, ∀ R ∈ ({3,5,7,p} : Finset ℕ).powerset,
    let l := ∏ q ∈ L, q
    let r := ∏ q ∈ R, q
    l % 4 = 1 → (l+2) % 8 = r % 8 →
    (∃ z : Fin 3, (l*z.val^2+2)%3=0) →
    (∃ z : Fin 5, (l*z.val^2+2)%5=0) →
    (∃ z : Fin 7, (l*z.val^2+2)%7=0) →
    (∃ z : Fin p, (l*z.val^2+2)%p=0) →
    (∃ z : Fin a, r*z.val^2%a=2) →
    (∃ z : Fin b, r*z.val^2%b=2) →
    (∃ z : Fin c, r*z.val^2%c=2) →
    (l=817 ∧ r=51) ∨ (l=1273 ∧ r=51) ∨
    (l=13 ∧ r=255 ∧ b=19 ∧ c≤31) ∨ (l=13 ∧ r=15) ∨
    (l=517 ∧ r=7) ∨ (l=13 ∧ r=3255 ∧ p=31) ∨ (l=13 ∧ r=1295) := by decide +kernel

private lemma clear_right {a b c p : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hp : 2 ≤ p)
    (h : 7/2 < ((a:ℚ)/(a-1)) * (b/((b:ℚ)-1) * (c/((c:ℚ)-1))) +
      35/16 * (p/((p:ℚ)-1))) :
    56*(a-1)*(b-1)*(c-1)*(p-1) < 16*a*b*c*(p-1) + 35*p*(a-1)*(b-1)*(c-1) := by
  have pa : (0:ℚ) < a-1 := by exact sub_pos.mpr (by exact_mod_cast ha)
  have pb : (0:ℚ) < b-1 := by exact sub_pos.mpr (by exact_mod_cast hb)
  have pc : (0:ℚ) < c-1 := by exact sub_pos.mpr (by exact_mod_cast hc)
  have pp : (0:ℚ) < p-1 := by exact sub_pos.mpr (by exact_mod_cast hp)
  field_simp at h
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 1 ≤ b by omega),
    Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_sub (show 1 ≤ p by omega)]
  linarith only [h]

set_option maxHeartbeats 550000 in
private lemma right_ineq (n p a b c B : ℕ) (hn : 470 < n) (he : Even n)
    (hp : 11 ≤ p) (ha : 11 ≤ a) (hab : a < b) (hbc : b < c) (hB : 7 ≤ B)
    (hs : (n-1).primeFactors ⊆ {a,b,c}) (ht : (n+1).primeFactors = {3,5,7,p})
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) :
    let i := min a B
    let j := min b B
    let k := min c B
    let z := min p B
    56*(i-1)*(j-1)*(k-1)*(z-1) < 16*i*j*k*(z-1) + 35*z*(i-1)*(j-1)*(k-1) := by
  have L := euler B (by omega) _ (by omega) _ hs (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    omega)
  have R := euler B (by omega) (n+1) (by omega) {3,5,7,p} (by rw [ht]) (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    omega)
  rw [prod_insert (by simp; omega : a ∉ ({b,c} : Finset ℕ)),
    prod_insert (by simp; omega : b ∉ ({c} : Finset ℕ)), prod_singleton] at L
  rw [prod_insert (by simp; omega : 3 ∉ ({5,7,p} : Finset ℕ)),
    prod_insert (by simp; omega : 5 ∉ ({7,p} : Finset ℕ)),
    prod_insert (by simp; omega : 7 ∉ ({p} : Finset ℕ)), prod_singleton] at R
  rw [min_eq_left (show 3 ≤ B by omega), min_eq_left (show 5 ≤ B by omega), min_eq_left hB] at R
  norm_num [-Nat.cast_min, Nat.cast_sub (show 1 ≤ n by omega)] at L R
  have pos (i : ℕ) (hi : 2 ≤ i) : 0 ≤ (i:ℚ)/((i:ℚ)-1) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast show 1 ≤ i by omega))
  have nn := mul_nonneg (pos (min a B) (by omega))
    (mul_nonneg (pos (min b B) (by omega)) (pos (min c B) (by omega)))
  have lo : (7:ℚ)*(n+1) < 2*(sigma 1 (2*n):ℚ) := by exact_mod_cast sigma_base n hn he
  rw [← heq, Nat.cast_add] at lo
  apply clear_right (by omega) (by omega) (by omega) (by omega)
  apply (mul_lt_mul_iff_right₀ (show (0:ℚ) < n+1 by positivity)).mp
  linarith only [lo,L,R,nn]

private lemma cap_right (z : ℕ) (pr : z.Prime) (lo : 11 ≤ z) :
    min z 83 ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83] : List ℕ) := by
  by_cases h : z ≤ 83
  · rw [min_eq_left h]
    interval_cases z <;> first | contradiction | decide
  rw [min_eq_right (by omega)]
  decide

-- Congruence obstructions for the finite supports with 7 dividing n+1.
private lemma tiny_generator {d : ℤ} (u : Solution₁ d)
    (hx : 1 < u.x) (hy : 0 < u.y) (m : ℤ) (hm : 1 < m) (hb : m^2 ≤ d+1)
    (hu : u.x < m^2) : IsFundamental u := by
  apply generator_test u hx hy m hm hb 2 hu
  intro a j hj heq
  interval_cases j
  · rw [pow_zero, x_one] at heq
    omega
  · rfl

private lemma seven_exponents :
    IsFundamental (Solution₁.mk 5917473546326 98365325535 (d:=3619) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 60 (by decide) (by decide) 8 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x % 2 = 1 := trace_even a 0
  have h2 : (a^2).x % 2 = 1 := trace_even a 1
  have h4 : (a^4).x % 2 = 1 := trace_even a 2
  have h6 : (a^6).x % 2 = 1 := trace_even a 3
  have h3 : (a^3).x ≠ 5917473546326 := by
    have nh : ∀ t : ZMod 19, 4*t^3-3*t ≠ 5917473546326 := by decide
    have hx : (a^3).x = 4*a.x^3-3*a.x := by
      rw [trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 19)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 19) hh
  have h5 : (a^5).x ≠ 5917473546326 := by
    have nh : ∀ t : ZMod 61, 16*t^5-20*t^3+5*t ≠ 5917473546326 := by decide
    have hx : (a^5).x = 16*a.x^5-20*a.x^3+5*a.x := by
      rw [trace_step a 3, trace_step a 2, trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 61)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 61) hh
  have h7 : (a^7).x ≠ 5917473546326 := by
    have nh : ∀ t : ZMod 13, 64*t^7-112*t^5+56*t^3-7*t ≠ 5917473546326 := by decide
    have hx : (a^7).x = 64*a.x^7-112*a.x^5+56*a.x^3-7*a.x := by
      rw [trace_step a 5, trace_step a 4, trace_step a 3, trace_step a 2, trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 13)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 13) hh

  interval_cases j <;> omega

private lemma pell_rep {d n y : ℕ} (u : Solution₁ (d:ℤ)) (hu : IsFundamental u)
    (hn : 470 < n) (h : n^2=1+d*y^2) : ∃ k : ℕ, (u^k).x = n := by
  let a := Solution₁.mk n y (d:=(d:ℤ)) (by zify at h; linarith)
  obtain ⟨k,hk⟩ := hu.eq_pow_of_nonneg (a:=a)
    (show (0:ℤ) < n by omega) (show (0:ℤ) ≤ y by omega)
  exact ⟨k, by rw [← hk]; rfl⟩

private lemma odd_rep {d n y : ℕ} (u : Solution₁ (d:ℤ)) (hu : IsFundamental u)
    (hn : 470 < n) (he : Even n) (h : n^2=1+d*y^2) : ∃ k : ℕ, (u^(2*k+1)).x = n := by
  obtain ⟨j,hj⟩ := pell_rep u hu hn h
  rcases Nat.even_or_odd j with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [← two_mul] at hj
    have e := trace_even u k
    rw [hj] at e
    rw [Nat.even_iff] at he
    omega
  · exact ⟨k,hj⟩

private lemma odd_base {d : ℤ} (u : Solution₁ d) (h : u.x%2=1) (j : ℕ) :
    (u^(2*j+1)).x%2=1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,trace_step, mul_assoc]
    omega

private lemma factor_seven {d : ℤ} (u : Solution₁ d) (h : 7 ∣ u.x) (j : ℕ) :
    7 ∣ (u^(2*j+1)).x := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,trace_step]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) ih

private lemma forbidden17 (n y : ℕ) (hn : 470<n) (he : Even n) (h : n^2=1+42315*y^2) :
    17 ∣ n+1 := by
  let u := Solution₁.mk 940694 4573 (d:=42315) (by decide)
  have hu := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    (by dsimp [u]) 200 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := odd_rep (d:=42315) u hu hn he h
  have recu (i : ℕ) : (u^(2*i)).x%17=1 ∧ (u^(2*i+1)).x%17=16 := by
    induction i with
    | zero => constructor <;> rfl
    | succ i ih =>
      rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=2*i+1+2 by omega,
        trace_step u (2*i+1), trace_step u (2*i), show u.x=940694 by rfl]
      omega
  have e := (recu k).2
  rw [hk] at e
  omega

private lemma forbidden5 (n y : ℕ) (hn : 470<n) (h : n^2=1+3619*y^2) :
    5 ∣ n-1 := by
  let u := Solution₁.mk 5917473546326 98365325535 (d:=3619) (by decide)
  obtain ⟨k,hk⟩ := pell_rep (d:=3619) u seven_exponents hn h
  have recu (i : ℕ) : (u^i).x%5=1 := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => rw [pow_one]; rfl
    | more i h0 h1 =>
      rw [trace_step, show u.x=5917473546326 by rfl]
      omega
  have e := recu k
  rw [hk] at e
  omega

private lemma forbidden19 (n y : ℕ) (hn : 470<n) (h19 : 19 ∣ n-1)
    (h : n^2=1+3315*y^2) : 24989 ∣ n-1 := by
  let u := Solution₁.mk 12494 217 (d:=3315) (by decide)
  have hu := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    (by dsimp [u]) 57 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := pell_rep (d:=3315) u hu hn h
  let S : List (ℤ × ℤ) :=
    [(1,12494),(12494,262384),(262384,49979),(49979,387329),(387329,387329),
     (387329,49979),(49979,262384),(262384,12494),(12494,1)]
  have step : ∀ t ∈ S, (t.2, (24988*t.2-t.1)%474791) ∈ S := by
    dsimp [S]
    decide +kernel
  have final : ∀ t ∈ S, t.1 % 19 = 1 → t.1 % 24989 = 1 := by
    dsimp [S]
    decide +kernel
  have orbit (i : ℕ) : ((u^i).x%474791, (u^(i+1)).x%474791) ∈ S := by
    induction i with
    | zero => exact List.mem_cons_self
    | succ i ih =>
      have h := step _ ih
      dsimp only at h
      rw [trace_step u i,show u.x=12494 by rfl,show (2:ℤ)*12494=24988 by rfl]
      have hz : (24988*(u^(i+1)).x - (u^i).x)%474791 =
          (24988*((u^(i+1)).x%474791) - (u^i).x%474791)%474791 := by
        simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]
      rw [hz]
      exact h
  have e := final _ (orbit k)
  dsimp only at e
  rw [hk] at e
  omega

private lemma bad_41667 (n y : ℕ) (hn : 470<n) (he : Even n) (h : n^2=1+41667*y^2) :
    False := by
  let u := Solution₁.mk 1633 8 (d:=41667) (by decide)
  have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    200 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := odd_rep (d:=41667) u hu hn he h
  have e := odd_base u (by dsimp [u]) k
  rw [hk] at e
  rw [Nat.even_iff] at he
  omega

private lemma bad_16835 (n y : ℕ) (hn : 470<n) (he : Even n) (h : n^2=1+16835*y^2) :
    False := by
  let u := Solution₁.mk 519 4 (d:=16835) (by decide)
  have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    125 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := odd_rep (d:=16835) u hu hn he h
  have e := odd_base u (by dsimp [u]) k
  rw [hk] at e
  rw [Nat.even_iff] at he
  omega

private lemma bad_64923 (n y : ℕ) (hn : 470<n) (he : Even n) (h : n^2=1+64923*y^2) :
    7 ∣ n := by
  let u := Solution₁.mk 1274 5 (d:=64923) (by decide)
  have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    250 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := odd_rep (d:=64923) u hu hn he h
  have e := factor_seven u (by dsimp [u]; decide) k
  rw [hk] at e
  omega

private lemma bad_195 (n y : ℕ) (hn : 470<n) (he : Even n) (h : n^2=1+195*y^2) :
    7 ∣ n := by
  let u := Solution₁.mk 14 1 (d:=195) (by decide)
  have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    13 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := odd_rep (d:=195) u hu hn he h
  have e := factor_seven u (by dsimp [u]; decide) k
  rw [hk] at e
  omega

private lemma exclude_24989 (n a c y : ℕ) (hn : 470<n)
    (hs : (n-1).primeFactors = {a,19,c}) (ha : a<19) (hc : c≤31)
    (h : n^2=1+3315*y^2) : False := by
  have d : 19 ∣ n-1 := Nat.dvd_of_mem_primeFactors (by simp [hs])
  have hq := forbidden19 n y hn d h
  have pr : Nat.Prime 24989 := by norm_num
  have bad := Nat.mem_primeFactors.mpr ⟨pr,hq,by omega⟩
  simp only [hs,mem_insert,mem_singleton] at bad
  omega

set_option maxHeartbeats 800000 in
private lemma exclude_right (n p a b c : ℕ) (hn : 470<n) (he : Even n)
    (h4 : ¬4∣n) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n+1)
    (ha : 11 ≤ a) (hab : a < b) (hbc : b < c)
    (hs : (n-1).primeFactors = {a,b,c}) (ht : (n+1).primeFactors = {3,5,7,p})
    (T : (p,a,b,c) ∈ [(17,11,19,23), (17,11,19,29), (17,11,19,31), (17,11,19,37),
      (17,11,19,41), (17,11,19,43), (17,11,19,47), (17,11,19,53),
      (17,11,19,59), (17,11,19,61), (17,11,19,67), (17,11,19,71),
      (17,11,19,73), (17,11,19,79), (17,11,23,29), (17,11,23,31),
      (17,11,23,37), (17,11,23,41), (17,11,23,43), (17,11,29,31),
      (17,13,19,23), (17,13,19,29), (17,13,19,31), (19,11,17,23),
      (19,11,17,29), (19,11,17,31), (19,11,17,37), (19,11,17,41),
      (19,11,17,43), (19,11,17,47), (19,11,17,53), (19,11,23,29),
      (19,13,17,23), (19,13,17,29), (23,11,13,17), (23,11,13,19),
      (23,11,13,29), (23,11,13,31), (23,11,13,37), (23,11,13,41),
      (23,11,13,43), (23,11,13,47), (23,11,13,53), (23,11,17,19),
      (23,13,17,19), (29,11,13,17), (29,11,13,19), (29,11,13,23),
      (31,11,13,17), (31,11,13,19), (31,11,13,23), (37,11,13,17),
      (37,11,13,19), (41,11,13,17), (41,11,13,19), (43,11,13,17),
      (47,11,13,17)]) : False := by
  have ha' : 2 < a := by omega
  have hb' : 2 < b := by omega
  have hc' : 2 < c := by omega
  obtain ⟨l,x,_,_,hx,ls⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n-1 by omega)
  obtain ⟨r,y,_,_,hy,rs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n+1 by omega)
  have U := right_square (p,a,b,c) T _ (short_square (by omega) hx _ hs)
    _ (short_square (by omega) hy _ ht)
  dsimp only at U
  rw [Nat.prod_primeFactors_of_squarefree ls,Nat.prod_primeFactors_of_squarefree rs] at U
  obtain ⟨e1,e2⟩ := residue_pair hn he h4 hx hy
  have m := U e1 e2 (mod_plus hn hx (by simp [ht])) (mod_plus hn hx (by simp [ht]))
    (mod_plus hn hx (by simp [ht])) (mod_plus hn hx (by simp [ht]))
    (mod_minus hn hy (by simp [hs]) ha') (mod_minus hn hy (by simp [hs]) hb')
    (mod_minus hn hy (by simp [hs]) hc')
  have pell := pell_equation hn hx hy
  clear U T
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,hc⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bad_41667 n (x*y) hn he pell
  · have := bad_64923 n (x*y) hn he pell
    omega
  · exact exclude_24989 n a c (x*y) hn hs hab hc pell
  · have := bad_195 n (x*y) hn he pell
    omega
  · have := forbidden5 n (x*y) hn pell
    omega
  · have h17 := forbidden17 n (x*y) hn he pell
    have bad := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),h17,Nat.succ_ne_zero n⟩
    simp [ht] at bad
  · exact bad_16835 n (x*y) hn he pell

set_option maxHeartbeats 700000 in
private lemma narrow_R (n p a b c : ℕ) (hn : 470<n) (he : Even n)
    (h4 : ¬4∣n) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n+1)
    (pp : p.Prime) (ap : a.Prime) (bp : b.Prime) (cp : c.Prime)
    (hp : 11 ≤ p) (ha : 11 ≤ a) (hab : a < b) (hbc : b < c)
    (an : a ≠ p) (bn : b ≠ p) (cn : c ≠ p)
    (hs : (n-1).primeFactors ⊆ {a,b,c}) (ht : (n+1).primeFactors = {3,5,7,p})
    (small : c < 211 → (n-1).primeFactors = {a,b,c})
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) :
    (p=11 ∧ a≤29) ∨ (p=13 ∧ a≤19 ∧ b≤71) ∨ ((p=17 ∨ p=19) ∧ a=11 ∧ b=13) := by
  have I := right_ineq n p a b c 83 hn he hp ha hab hbc (by decide) hs ht heq
  have J := right_table _ (cap_right p pp hp) _ (cap_right a ap ha) (by omega)
    _ (cap_right b bp (by omega)) (by omega) (by omega)
    _ (cap_right c cp (by omega)) (by omega) (by omega) I
  clear I
  rcases J with h|h|h|⟨p',a',b',c',T⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · rw [min_eq_left (show p ≤ 83 by omega), min_eq_left (show a ≤ 83 by omega),
        min_eq_left (show b ≤ 83 by omega), min_eq_left (show c ≤ 83 by omega)] at T
    exact (exclude_right n p a b c hn he h4 h5 h7 ha hab hbc (small (by omega)) ht T).elim

-- Bound the middle prime of n−1 by replacing its largest Euler factor with the middle one.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
private lemma pair_table :
    ∀ p ∈ ([11,13,17,19] : List ℕ),
    ∀ a ∈ ([11,13,17,19,23,29] : List ℕ),
    ∀ b ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211] : List ℕ),
    a < b → a ≠ p → b ≠ p →
    ((p=11 ∧ a≤29) ∨ (p=13 ∧ a≤19 ∧ b≤71) ∨ ((p=17 ∨ p=19) ∧ a=11 ∧ b=13)) →
    56*(a-1)*(b-1)*(b-1)*(p-1) < 16*a*b*b*(p-1) + 35*p*(a-1)*(b-1)*(b-1) →
    b < 211 ∧ (p,a,b) ∈ [(11,13,17), (11,13,19), (11,13,23), (11,13,29), (11,13,31),
      (11,13,37), (11,13,41), (11,13,43), (11,13,47), (11,13,53),
      (11,13,59), (11,13,61), (11,13,67), (11,13,71), (11,13,73),
      (11,13,79), (11,13,83), (11,13,89), (11,13,97), (11,13,101),
      (11,13,103), (11,13,107), (11,13,109), (11,13,113), (11,13,127),
      (11,13,131), (11,13,137), (11,13,139), (11,13,149), (11,13,151),
      (11,13,157), (11,13,163), (11,13,167), (11,13,173), (11,13,179),
      (11,13,181), (11,13,191), (11,13,193), (11,13,197), (11,13,199),
      (11,17,19), (11,17,23), (11,17,29), (11,17,31), (11,17,37),
      (11,17,41), (11,17,43), (11,17,47), (11,17,53), (11,17,59),
      (11,17,61), (11,17,67), (11,19,23), (11,19,29), (11,19,31),
      (11,19,37), (11,19,41), (11,19,43), (11,19,47), (11,19,53),
      (11,23,29), (11,23,31), (11,23,37), (11,23,41), (11,23,43),
      (11,29,31), (11,29,37), (13,11,17), (13,11,19), (13,11,23),
      (13,11,29), (13,11,31), (13,11,37), (13,11,41), (13,11,43),
      (13,11,47), (13,11,53), (13,11,59), (13,11,61), (13,11,67),
      (13,11,71), (13,17,19), (13,17,23), (13,17,29), (13,17,31),
      (13,19,23), (13,19,29), (17,11,13), (19,11,13)] := by decide +kernel

-- If the largest prime is absent from the squarefree part, there are twelve possibilities.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
private lemma pair_square :
    ∀ t ∈ ([(11,13,17), (11,13,19), (11,13,23), (11,13,29), (11,13,31),
      (11,13,37), (11,13,41), (11,13,43), (11,13,47), (11,13,53),
      (11,13,59), (11,13,61), (11,13,67), (11,13,71), (11,13,73),
      (11,13,79), (11,13,83), (11,13,89), (11,13,97), (11,13,101),
      (11,13,103), (11,13,107), (11,13,109), (11,13,113), (11,13,127),
      (11,13,131), (11,13,137), (11,13,139), (11,13,149), (11,13,151),
      (11,13,157), (11,13,163), (11,13,167), (11,13,173), (11,13,179),
      (11,13,181), (11,13,191), (11,13,193), (11,13,197), (11,13,199),
      (11,17,19), (11,17,23), (11,17,29), (11,17,31), (11,17,37),
      (11,17,41), (11,17,43), (11,17,47), (11,17,53), (11,17,59),
      (11,17,61), (11,17,67), (11,19,23), (11,19,29), (11,19,31),
      (11,19,37), (11,19,41), (11,19,43), (11,19,47), (11,19,53),
      (11,23,29), (11,23,31), (11,23,37), (11,23,41), (11,23,43),
      (11,29,31), (11,29,37), (13,11,17), (13,11,19), (13,11,23),
      (13,11,29), (13,11,31), (13,11,37), (13,11,41), (13,11,43),
      (13,11,47), (13,11,53), (13,11,59), (13,11,61), (13,11,67),
      (13,11,71), (13,17,19), (13,17,23), (13,17,29), (13,17,31),
      (13,19,23), (13,19,29), (17,11,13), (19,11,13)] : List (ℕ × ℕ × ℕ)),
    let (p,a,b) := t
    ∀ L ∈ ({a,b} : Finset ℕ).powerset, ∀ R ∈ ({3,5,7,p} : Finset ℕ).powerset,
    let l := ∏ q ∈ L, q
    let r := ∏ q ∈ R, q
    l % 4 = 1 → (l+2) % 8 = r % 8 →
    (∃ z : Fin 3, (l*z.val^2+2)%3=0) →
    (∃ z : Fin 5, (l*z.val^2+2)%5=0) →
    (∃ z : Fin 7, (l*z.val^2+2)%7=0) →
    (∃ z : Fin p, (l*z.val^2+2)%p=0) →
    (∃ z : Fin a, r*z.val^2%a=2) →
    (∃ z : Fin b, r*z.val^2%b=2) →
    (l*r=1067 ∨ l*r=112035 ∨ l*r=15587 ∨ l*r=1636635 ∨ l*r=1099 ∨ l*r=2355 ∨ l*r=27115 ∨ l*r=7395 ∨ l*r=2451 ∨ l*r=943635) ∨
    (l=13 ∧ r=7 ∧ p=17 ∧ a=11 ∧ b=13) ∨
    (l=13 ∧ r=255 ∧ p=17 ∧ a=11 ∧ b=13) := by decide +kernel

private lemma smaller_slot {k j X Y Z : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (h : X*(k-1)<Y*k+Z*(k-1)) : X*(j-1)<Y*j+Z*(j-1) := by
  have kc : k*(j-1) ≤ j*(k-1) := by
    zify [show 1 ≤ j by omega, show 1 ≤ k by omega]
    nlinarith
  by_contra! he
  have v := Nat.mul_le_mul_right (k-1) he
  have u := Nat.mul_lt_mul_of_pos_right h (show 0 < j-1 by omega)
  have w := Nat.mul_le_mul_left Y kc
  linarith only [v,u,w]

private lemma replace_third {a b c p : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c)
    (h : 56*(a-1)*(b-1)*(c-1)*(p-1) < 16*a*b*c*(p-1) + 35*p*(a-1)*(b-1)*(c-1)) :
    56*(a-1)*(b-1)*(b-1)*(p-1) < 16*a*b*b*(p-1) + 35*p*(a-1)*(b-1)*(b-1) := by
  rw [mul_right_comm _ (c-1) (p-1),mul_right_comm _ c (p-1)] at h
  rw [mul_right_comm _ (b-1) (p-1), mul_right_comm _ b (p-1)]
  exact smaller_slot hb hbc h

set_option maxHeartbeats 1500000 in
private lemma second_prime {z : ℕ} (hp : z.Prime) (hz : 11 ≤ z) :
    min z 211 ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211] : List ℕ) := by
  by_cases h : z < 211
  · rw [min_eq_left h.le]
    have primes : ∀ i : Fin 211, i.val.Prime → 11 ≤ i.val →
        i.val ∈ ([11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211] : List ℕ) := by decide +kernel
    exact primes ⟨z,h⟩ hp hz
  rw [min_eq_right (by omega)]
  decide

set_option maxHeartbeats 500000 in
private lemma pair_bound (n p a b c : ℕ) (hn : 470<n) (he : Even n)
    (ap : a.Prime) (bp : b.Prime)
    (hp : 11 ≤ p) (ha : 11 ≤ a) (hab : a < b) (hbc : b < c)
    (an : a ≠ p) (bn : b ≠ p)
    (hs : (n-1).primeFactors ⊆ {a,b,c}) (ht : (n+1).primeFactors = {3,5,7,p})
    (heq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n))
    (h : (p=11 ∧ a≤29) ∨ (p=13 ∧ a≤19 ∧ b≤71) ∨ ((p=17 ∨ p=19) ∧ a=11 ∧ b=13)) :
    b < 211 ∧ (p,a,b) ∈ [(11,13,17), (11,13,19), (11,13,23), (11,13,29), (11,13,31),
      (11,13,37), (11,13,41), (11,13,43), (11,13,47), (11,13,53),
      (11,13,59), (11,13,61), (11,13,67), (11,13,71), (11,13,73),
      (11,13,79), (11,13,83), (11,13,89), (11,13,97), (11,13,101),
      (11,13,103), (11,13,107), (11,13,109), (11,13,113), (11,13,127),
      (11,13,131), (11,13,137), (11,13,139), (11,13,149), (11,13,151),
      (11,13,157), (11,13,163), (11,13,167), (11,13,173), (11,13,179),
      (11,13,181), (11,13,191), (11,13,193), (11,13,197), (11,13,199),
      (11,17,19), (11,17,23), (11,17,29), (11,17,31), (11,17,37),
      (11,17,41), (11,17,43), (11,17,47), (11,17,53), (11,17,59),
      (11,17,61), (11,17,67), (11,19,23), (11,19,29), (11,19,31),
      (11,19,37), (11,19,41), (11,19,43), (11,19,47), (11,19,53),
      (11,23,29), (11,23,31), (11,23,37), (11,23,41), (11,23,43),
      (11,29,31), (11,29,37), (13,11,17), (13,11,19), (13,11,23),
      (13,11,29), (13,11,31), (13,11,37), (13,11,41), (13,11,43),
      (13,11,47), (13,11,53), (13,11,59), (13,11,61), (13,11,67),
      (13,11,71), (13,17,19), (13,17,23), (13,17,29), (13,17,31),
      (13,19,23), (13,19,29), (17,11,13), (19,11,13)] := by
  have hp' : p ∈ ([11,13,17,19] : List ℕ) := by simp; omega
  have a' : a ≤ 29 := by omega
  have pa : a ∈ ([11,13,17,19,23,29] : List ℕ) := by
    interval_cases a <;> first | contradiction | decide
  have I := right_ineq n p a b c 211 hn he hp ha hab hbc (by decide) hs ht heq
  dsimp only at I
  rw [min_eq_left (show a ≤ 211 by omega), min_eq_left (show p ≤ 211 by omega)] at I
  have E := replace_third (by omega) (by omega) I
  have H := pair_table p hp' a pa _ (second_prime bp (by omega)) (by omega)
    an (by omega) (by omega) E
  have hsmall : b < 211 := by have := H.1; omega
  rw [min_eq_left hsmall.le] at H
  exact H

-- Eliminate the twelve possibilities via the trace recurrence.
private lemma fixed_trace {d q : ℤ} (u : Solution₁ d) (h : u.x ≡ 1 [ZMOD q])
    (j : ℕ) : (u^j).x ≡ 1 [ZMOD q] := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h
  | more j h0 h1 =>
    rw [trace_step,mul_assoc]
    have h' := ((h.mul h1).mul_left 2).sub h0
    exact h'

private lemma reject_trace {d n y : ℕ} (u : Solution₁ (d:ℤ)) (hu : IsFundamental u)
    (hn : 470 < n) (he : Even n) (h3 : 3 ∣ n+1) (h5 : 5 ∣ n+1)
    (h7 : 7 ∣ n+1) (h13 : ¬13∣n) (h : n^2=1+d*y^2)
    (hx : u.x%2=1 ∨ 7 ∣ u.x ∨ 13 ∣ u.x ∨ u.x%3=1 ∨ u.x%5=1) : False := by
  obtain ⟨j,hj⟩ := odd_rep u hu hn he h
  rcases hx with hx|hx|hx|hx|hx
  · have e := odd_base u hx j
    rw [hj] at e
    rw [Nat.even_iff] at he
    omega
  · have e := factor_seven u hx j
    rw [hj] at e
    omega
  · have e (m : ℕ) : 13 ∣ (u^(2*m+1)).x := by
      induction m with
      | zero => simpa using hx
      | succ m ih =>
        rw [show 2*(m+1)+1=2*m+1+2 by omega,trace_step]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _) ih
    have e' := e j
    rw [hj] at e'
    omega
  · have e : (u^(2*j+1)).x%3=1 := fixed_trace (q:=3) u hx (2*j+1)
    rw [hj] at e
    omega
  · have e : (u^(2*j+1)).x%5=1 := fixed_trace (q:=5) u hx (2*j+1)
    rw [hj] at e
    omega

private lemma gen_15587 :
    IsFundamental (Solution₁.mk 98012474 785055 (d:=15587) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 124 (by decide) (by decide) 4 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x % 2 = 1 := trace_even a 0
  have h2 : (a^2).x % 2 = 1 := trace_even a 1
  have h3 : (a^3).x ≠ 98012474 := by
    have nh : ∀ t : ZMod 19, 4*t^3-3*t ≠ 98012474 := by decide
    have hx : (a^3).x = 4*a.x^3-3*a.x := by
      rw [trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 19)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 19) hh
  interval_cases j <;> omega

private lemma gen_1636635 :
    IsFundamental (Solution₁.mk 78652001 61480 (d:=1636635) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 1279 (by decide) (by decide) 3 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x = 1 := by simp
  have h2 : (a^2).x ≠ 78652001 := by
    have nh : ∀ t : ZMod 9, 2*t^2-1 ≠ 78652001 := by decide
    have hx : (a^2).x = 2*a.x^2-1 := by
      rw [trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 9)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) hh
  interval_cases j <;> omega

private lemma gen_1099 :
    IsFundamental (Solution₁.mk 1593163815326 48057545715 (d:=1099) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 33 (by decide) (by decide) 9 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x % 2 = 1 := trace_even a 0
  have h2 : (a^2).x % 2 = 1 := trace_even a 1
  have h4 : (a^4).x % 2 = 1 := trace_even a 2
  have h6 : (a^6).x % 2 = 1 := trace_even a 3
  have h8 : (a^8).x % 2 = 1 := trace_even a 4
  have h3 : (a^3).x ≠ 1593163815326 := by
    have nh : ∀ t : ZMod 11, 4*t^3-3*t ≠ 1593163815326 := by decide
    have hx : (a^3).x = 4*a.x^3-3*a.x := by
      rw [trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 11)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 11) hh
  have h5 : (a^5).x ≠ 1593163815326 := by
    have nh : ∀ t : ZMod 29, 16*t^5-20*t^3+5*t ≠ 1593163815326 := by decide
    have hx : (a^5).x = 16*a.x^5-20*a.x^3+5*a.x := by
      rw [trace_step a 3, trace_step a 2, trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 29)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 29) hh
  have h7 : (a^7).x ≠ 1593163815326 := by
    have nh : ∀ t : ZMod 13, 64*t^7-112*t^5+56*t^3-7*t ≠ 1593163815326 := by decide
    have hx : (a^7).x = 64*a.x^7-112*a.x^5+56*a.x^3-7*a.x := by
      rw [trace_step a 5, trace_step a 4, trace_step a 3, trace_step a 2, trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 13)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 13) hh
  interval_cases j <;> omega

private lemma gen_2451 :
    IsFundamental (Solution₁.mk 6535 132 (d:=2451) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 49 (by decide) (by decide) 3 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x = 1 := by simp
  have h2 : (a^2).x ≠ 6535 := by
    have nh : ∀ t : ZMod 5, 2*t^2-1 ≠ 6535 := by decide
    have hx : (a^2).x = 2*a.x^2-1 := by
      rw [trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 5)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) hh
  interval_cases j <;> omega

private lemma gen_943635 :
    IsFundamental (Solution₁.mk 3034681 3124 (d:=943635) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 971 (by decide) (by decide) 3 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x = 1 := by simp
  have h2 : (a^2).x ≠ 3034681 := by
    have nh : ∀ t : ZMod 13, 2*t^2-1 ≠ 3034681 := by decide
    have hx : (a^2).x = 2*a.x^2-1 := by
      rw [trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 13)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 13) hh
  interval_cases j <;> omega

private lemma gen_91 :
    IsFundamental (Solution₁.mk 1574 165 (d:=91) (by decide)) := by
  apply generator_test _ (by decide) (by decide) 9 (by decide) (by decide) 4 (by decide)
  intro a j hj h
  rw [x_mk] at h
  have h0 : (a^0).x % 2 = 1 := trace_even a 0
  have h2 : (a^2).x % 2 = 1 := trace_even a 1
  have h3 : (a^3).x ≠ 1574 := by
    have nh : ∀ t : ZMod 17, 4*t^3-3*t ≠ 1574 := by decide
    have hx : (a^3).x = 4*a.x^3-3*a.x := by
      rw [trace_step a 1, trace_step a 0, pow_zero, x_one, pow_one]
      ring
    rw [hx]
    intro hh
    apply nh (a.x : ZMod 17)
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 17) hh
  interval_cases j <;> omega

set_option maxHeartbeats 600000 in
private lemma remaining_ten {n d y : ℕ} (hn : 470 < n) (he : Even n)
    (h3 : 3 ∣ n+1) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n+1) (h13 : ¬13∣n)
    (h : n^2=1+d*y^2)
    (hd : d=1067 ∨ d=112035 ∨ d=15587 ∨ d=1636635 ∨ d=1099 ∨ d=2355 ∨ d=27115 ∨ d=7395 ∨ d=2451 ∨ d=943635) : False := by
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let u := Solution₁.mk 98 3 (d:=1067) (by decide)
    have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
      32 (by decide) (by decide) (by dsimp [u]; decide)
    exact reject_trace (d:=1067) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 166354 497 (d:=112035) (by decide)
    have hu := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
      (by dsimp [u]) 334 (by decide) (by decide) (by dsimp [u]; decide)
    exact reject_trace (d:=112035) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 98012474 785055 (d:=15587) (by decide)
    have hu : IsFundamental u := gen_15587
    exact reject_trace (d:=15587) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 78652001 61480 (d:=1636635) (by decide)
    have hu : IsFundamental u := gen_1636635
    exact reject_trace (d:=1636635) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 1593163815326 48057545715 (d:=1099) (by decide)
    have hu : IsFundamental u := gen_1099
    exact reject_trace (d:=1099) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 45374 935 (d:=2355) (by decide)
    have hu := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
      (by dsimp [u]) 48 (by decide) (by decide) (by dsimp [u]; decide)
    exact reject_trace (d:=2355) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 494 3 (d:=27115) (by decide)
    have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
      164 (by decide) (by decide) (by dsimp [u]; decide)
    exact reject_trace (d:=27115) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 86 1 (d:=7395) (by decide)
    have hu := tiny_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
      86 (by decide) (by decide) (by dsimp [u]; decide)
    exact reject_trace (d:=7395) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 6535 132 (d:=2451) (by decide)
    have hu : IsFundamental u := gen_2451
    exact reject_trace (d:=2451) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)
  · let u := Solution₁.mk 3034681 3124 (d:=943635) (by decide)
    have hu : IsFundamental u := gen_943635
    exact reject_trace (d:=943635) u hu hn he h3 h5 h7 h13 h (by dsimp [u]; decide)

private lemma residue91 (n y : ℕ) (hn : 470<n) (h17 : 17 ∣ n+1)
    (h : n^2=1+91*y^2) : 1049 ∣ n+1 := by
  let u := Solution₁.mk 1574 165 (d:=91) (by decide)
  have hu : IsFundamental u := gen_91
  obtain ⟨k,hk⟩ := pell_rep (d:=91) u hu hn h
  let S : List (ℤ × ℤ) :=
    [(1,1574), (1574,15210), (15210,15734), (15734,11014),
      (11014,6819), (6819,2099), (2099,2623), (2623,16259),
      (16259,17832), (17832,16259), (16259,2623), (2623,2099),
      (2099,6819), (6819,11014), (11014,15734), (15734,15210),
      (15210,1574), (1574,1)]
  have step : ∀ t ∈ S, (t.2, (3148*t.2-t.1)%17833) ∈ S := by
    dsimp [S]
    decide +kernel
  have final : ∀ t ∈ S, t.1%17=16 → t.1%1049=1048 := by
    dsimp [S]
    decide +kernel
  have orbit (i : ℕ) : ((u^i).x%17833, (u^(i+1)).x%17833) ∈ S := by
    induction i with
    | zero => exact List.mem_cons_self
    | succ i ih =>
      have h := step _ ih
      dsimp only at h
      rw [trace_step u i,show u.x=1574 by rfl,show (2:ℤ)*1574=3148 by rfl]
      have hz : (3148*(u^(i+1)).x - (u^i).x)%17833 =
          (3148*((u^(i+1)).x%17833) - (u^i).x%17833)%17833 := by
        simp only [Int.sub_emod,Int.mul_emod,Int.emod_emod]
      rw [hz]
      exact h
  have e := final _ (orbit k)
  dsimp only at e
  rw [hk] at e
  omega

set_option maxHeartbeats 500000 in
private lemma residue3315 (n y : ℕ) (hn : 470<n) (h11 : 11 ∣ n-1)
    (h : n^2=1+3315*y^2) : 31 ∣ n-1 ∧ 56765921 ∣ n-1 := by
  let u := Solution₁.mk 12494 217 (d:=3315) (by decide)
  have hu := small_generator u (by dsimp [u]; decide) (by dsimp [u]; decide)
    (by dsimp [u]) 57 (by decide) (by decide) (by dsimp [u]; decide)
  obtain ⟨k,hk⟩ := pell_rep (d:=3315) u hu hn h
  let S : List (ℤ × ℤ) :=
    [(1,12494), (12494,312200071), (312200071,312200071), (312200071,12494),
      (12494,1)]
  have step : ∀ t ∈ S, (t.2, (24988*t.2-t.1)%19357179061) ∈ S := by
    dsimp [S]
    decide +kernel
  have final : ∀ t ∈ S, t.1%11=1 → t.1%31=1 ∧ t.1%56765921=1 := by
    dsimp [S]
    decide +kernel
  have orbit (i : ℕ) : ((u^i).x%19357179061, (u^(i+1)).x%19357179061) ∈ S := by
    induction i with
    | zero => exact List.mem_cons_self
    | succ i ih =>
      have h := step _ ih
      dsimp only at h
      rw [trace_step u i,show u.x=12494 by rfl,show (2:ℤ)*12494=24988 by rfl]
      have hz : (24988*(u^(i+1)).x - (u^i).x)%19357179061 =
          (24988*((u^(i+1)).x%19357179061) - (u^i).x%19357179061)%19357179061 := by
        simp only [Int.sub_emod,Int.mul_emod,Int.emod_emod]
      rw [hz]
      exact h
  have e := final _ (orbit k)
  dsimp only at e
  rw [hk, Int.emod_emod_of_dvd _ (by decide : (11:ℤ) ∣ 19357179061),
    Int.emod_emod_of_dvd _ (by decide : (31:ℤ) ∣ 19357179061),
    Int.emod_emod_of_dvd _ (by decide : (56765921:ℤ) ∣ 19357179061)] at e
  have hn0 : 1 ≤ n := by omega
  have em : (n:ℤ) ≡ 1 [ZMOD 11] := by
    exact Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd' hn0).mpr h11).symm
  obtain ⟨h31,hq⟩ := e em
  constructor
  · exact (Nat.modEq_iff_dvd' hn0).mp ((Int.natCast_modEq_iff (a:=n) (b:=1) (n:=31)).mp h31).symm
  · exact (Nat.modEq_iff_dvd' hn0).mp ((Int.natCast_modEq_iff (a:=n) (b:=1) (n:=56765921)).mp hq).symm

private lemma rule31 {n c : ℕ} (hn : 470<n) (hs : (n-1).primeFactors ⊆ {11,13,c})
    (h : 31 ∣ n-1 ∧ 56765921 ∣ n-1) : False := by
  have h0 : n-1 ≠ 0 := by omega
  have hit := hs (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 31),h.1,h0⟩)
  simp only [mem_insert,mem_singleton] at hit
  have hc : c=31 := by omega
  rw [hc] at hs
  have pr := Nat.minFac_prime (by decide : 56765921 ≠ 1)
  have d := Nat.minFac_dvd 56765921
  have bad := hs (Nat.mem_primeFactors.mpr ⟨pr,dvd_trans d h.2,h0⟩)
  simp only [mem_insert,mem_singleton] at bad
  rcases bad with e|e|e <;> rw [e] at d <;> norm_num at d

private lemma odd_factor {m l x c : ℕ} (hm : x^2*l=m) (hl : Squarefree l) (hx : 0<x)
    (hc : c ∈ l.primeFactors) : Odd (m.factorization c) := by
  obtain ⟨cp,cd,h0⟩ := Nat.mem_primeFactors.mp hc
  rw [← hm,Nat.factorization_mul (by positivity) h0,Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_one_of_squarefree hl cp cd]
  exact ⟨_,rfl⟩

-- The largest slot is genuine and must occur to an odd power.
set_option maxHeartbeats 900000 in
private lemma odd_largest (n p a b c : ℕ) (hn : 470<n) (he : Even n)
    (h4 : ¬4∣n) (h3 : 3 ∣ n+1) (h5 : 5 ∣ n+1) (h7 : 7 ∣ n+1) (h13 : ¬13∣n)
    (ha : 11 ≤ a) (hab : a < b)
    (hs : (n-1).primeFactors ⊆ {a,b,c}) (ht : (n+1).primeFactors = {3,5,7,p})
    (ma : a ∈ (n-1).primeFactors) (mb : b ∈ (n-1).primeFactors)
    (T : (p,a,b) ∈ [(11,13,17), (11,13,19), (11,13,23), (11,13,29), (11,13,31),
      (11,13,37), (11,13,41), (11,13,43), (11,13,47), (11,13,53),
      (11,13,59), (11,13,61), (11,13,67), (11,13,71), (11,13,73),
      (11,13,79), (11,13,83), (11,13,89), (11,13,97), (11,13,101),
      (11,13,103), (11,13,107), (11,13,109), (11,13,113), (11,13,127),
      (11,13,131), (11,13,137), (11,13,139), (11,13,149), (11,13,151),
      (11,13,157), (11,13,163), (11,13,167), (11,13,173), (11,13,179),
      (11,13,181), (11,13,191), (11,13,193), (11,13,197), (11,13,199),
      (11,17,19), (11,17,23), (11,17,29), (11,17,31), (11,17,37),
      (11,17,41), (11,17,43), (11,17,47), (11,17,53), (11,17,59),
      (11,17,61), (11,17,67), (11,19,23), (11,19,29), (11,19,31),
      (11,19,37), (11,19,41), (11,19,43), (11,19,47), (11,19,53),
      (11,23,29), (11,23,31), (11,23,37), (11,23,41), (11,23,43),
      (11,29,31), (11,29,37), (13,11,17), (13,11,19), (13,11,23),
      (13,11,29), (13,11,31), (13,11,37), (13,11,41), (13,11,43),
      (13,11,47), (13,11,53), (13,11,59), (13,11,61), (13,11,67),
      (13,11,71), (13,17,19), (13,17,23), (13,17,29), (13,17,31),
      (13,19,23), (13,19,29), (17,11,13), (19,11,13)]) :
    (n-1).primeFactors = {a,b,c} ∧ Odd ((n-1).factorization c) := by
  obtain ⟨l,x,_,xp,hx,ls⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n-1 by omega)
  obtain ⟨r,y,_,_,hy,rs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n+1 by omega)
  have aux := mem_powerset.mp (short_square (by omega) hx _ rfl)
  by_cases hc : c ∈ l.primeFactors
  · have mc := aux hc
    exact ⟨Subset.antisymm hs (by simp [insert_subset_iff,ma,mb,mc]),odd_factor hx ls xp hc⟩
  have hsub : l.primeFactors ⊆ {a,b} := by
    intro q hq
    have h := hs (aux hq)
    have ne : q ≠ c := by rintro rfl; exact hc hq
    simp only [mem_insert,mem_singleton] at h ⊢
    exact h.imp_right fun t => t.resolve_right ne
  have h2a : 2<a := by omega
  have h2b : 2<b := by omega
  have U := pair_square (p,a,b) T _ (mem_powerset.mpr hsub) _ (short_square (by omega) hy _ ht)
  dsimp only at U
  rw [Nat.prod_primeFactors_of_squarefree ls,Nat.prod_primeFactors_of_squarefree rs] at U
  obtain ⟨e1,e2⟩ := residue_pair hn he h4 hx hy
  have H := U e1 e2 (mod_plus hn hx (by simp [ht])) (mod_plus hn hx (by simp [ht]))
    (mod_plus hn hx (by simp [ht])) (mod_plus hn hx (by simp [ht]))
    (mod_minus hn hy ma h2a) (mod_minus hn hy mb h2b)
  have pell := pell_equation hn hx hy
  clear U T
  exfalso
  rcases H with h | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact remaining_ten hn he h3 h5 h7 h13 pell h
  · have d17 : 17 ∣ n+1 := Nat.dvd_of_mem_primeFactors (by simp [ht])
    have d := residue91 n (x*y) hn d17 pell
    have bad := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 1049),d,Nat.succ_ne_zero n⟩
    simp [ht] at bad
  · have d := residue3315 n (x*y) hn (Nat.dvd_of_mem_primeFactors ma) pell
    exact rule31 hn hs d

-- The two smaller genuine primes impose extra conditions on the squarefree successor part.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
private lemma right_shapes :
    ∀ t ∈ ([(11,13,17), (11,13,19), (11,13,23), (11,13,29), (11,13,31),
      (11,13,37), (11,13,41), (11,13,43), (11,13,47), (11,13,53),
      (11,13,59), (11,13,61), (11,13,67), (11,13,71), (11,13,73),
      (11,13,79), (11,13,83), (11,13,89), (11,13,97), (11,13,101),
      (11,13,103), (11,13,107), (11,13,109), (11,13,113), (11,13,127),
      (11,13,131), (11,13,137), (11,13,139), (11,13,149), (11,13,151),
      (11,13,157), (11,13,163), (11,13,167), (11,13,173), (11,13,179),
      (11,13,181), (11,13,191), (11,13,193), (11,13,197), (11,13,199),
      (11,17,19), (11,17,23), (11,17,29), (11,17,31), (11,17,37),
      (11,17,41), (11,17,43), (11,17,47), (11,17,53), (11,17,59),
      (11,17,61), (11,17,67), (11,19,23), (11,19,29), (11,19,31),
      (11,19,37), (11,19,41), (11,19,43), (11,19,47), (11,19,53),
      (11,23,29), (11,23,31), (11,23,37), (11,23,41), (11,23,43),
      (11,29,31), (11,29,37), (13,11,17), (13,11,19), (13,11,23),
      (13,11,29), (13,11,31), (13,11,37), (13,11,41), (13,11,43),
      (13,11,47), (13,11,53), (13,11,59), (13,11,61), (13,11,67),
      (13,11,71), (13,17,19), (13,17,23), (13,17,29), (13,17,31),
      (13,19,23), (13,19,29), (17,11,13), (19,11,13)] : List (ℕ × ℕ × ℕ)),
    let (p,a,b) := t
    ∀ R ∈ ({3,5,7,p} : Finset ℕ).powerset,
    let r := ∏ q ∈ R, q
    r%4=3 →
    (∃ z : Fin a, r*z.val^2%a=2) →
    (∃ z : Fin b, r*z.val^2%b=2) →
    (p = 11 ∧ ((a = 13 ∧ b ≤ 199 ∧ r ∈ ([7,11,15,1155] : List ℕ)) ∨
      (a = 17 ∧ b ≤ 61 ∧ r ∈ ([15,35,55,1155] : List ℕ)) ∨
      (a = 19 ∧ b ≤ 53 ∧ r ∈ ([3,15,231,1155] : List ℕ)) ∨
      (a = 23 ∧ b ≤ 43 ∧ r ∈ ([3,35,55,231] : List ℕ)) ∨
      (a = 29 ∧ b ≤ 37 ∧ r ∈ ([15,55] : List ℕ)))) ∨
    (p = 13 ∧ ((a = 11 ∧ b ≤ 67 ∧ r ∈ ([7,35,39,195] : List ℕ)) ∨
      (a = 17 ∧ b ≤ 31 ∧ r ∈ ([15,35,195,455] : List ℕ)) ∨
      (a = 19 ∧ b ≤ 29 ∧ r ∈ ([3,15,455] : List ℕ)))) ∨
    (p = 17 ∧ ((a = 11 ∧ b = 13 ∧ r ∈ ([7,255] : List ℕ)))) ∨
    (p = 19 ∧ ((a = 11 ∧ b = 13 ∧ r ∈ ([7,19] : List ℕ)))) := by decide +kernel

set_option maxHeartbeats 500000 in
private lemma finish_shapes {n p a b : ℕ} (hn : 470 < n)
    (he : Even n) (h4 : ¬4∣n) (ha : 11 ≤ a) (hab : a < b)
    (ht : (n+1).primeFactors = {3,5,7,p})
    (ma : a ∈ (n-1).primeFactors) (mb : b ∈ (n-1).primeFactors)
    (T : (p,a,b) ∈ [(11,13,17), (11,13,19), (11,13,23), (11,13,29), (11,13,31),
      (11,13,37), (11,13,41), (11,13,43), (11,13,47), (11,13,53),
      (11,13,59), (11,13,61), (11,13,67), (11,13,71), (11,13,73),
      (11,13,79), (11,13,83), (11,13,89), (11,13,97), (11,13,101),
      (11,13,103), (11,13,107), (11,13,109), (11,13,113), (11,13,127),
      (11,13,131), (11,13,137), (11,13,139), (11,13,149), (11,13,151),
      (11,13,157), (11,13,163), (11,13,167), (11,13,173), (11,13,179),
      (11,13,181), (11,13,191), (11,13,193), (11,13,197), (11,13,199),
      (11,17,19), (11,17,23), (11,17,29), (11,17,31), (11,17,37),
      (11,17,41), (11,17,43), (11,17,47), (11,17,53), (11,17,59),
      (11,17,61), (11,17,67), (11,19,23), (11,19,29), (11,19,31),
      (11,19,37), (11,19,41), (11,19,43), (11,19,47), (11,19,53),
      (11,23,29), (11,23,31), (11,23,37), (11,23,41), (11,23,43),
      (11,29,31), (11,29,37), (13,11,17), (13,11,19), (13,11,23),
      (13,11,29), (13,11,31), (13,11,37), (13,11,41), (13,11,43),
      (13,11,47), (13,11,53), (13,11,59), (13,11,61), (13,11,67),
      (13,11,71), (13,17,19), (13,17,23), (13,17,29), (13,17,31),
      (13,19,23), (13,19,29), (17,11,13), (19,11,13)]) :
    ∃ r y : ℕ, n+1=y^2*r ∧ ((p = 11 ∧ ((a = 13 ∧ b ≤ 199 ∧ r ∈ ([7,11,15,1155] : List ℕ)) ∨
      (a = 17 ∧ b ≤ 61 ∧ r ∈ ([15,35,55,1155] : List ℕ)) ∨
      (a = 19 ∧ b ≤ 53 ∧ r ∈ ([3,15,231,1155] : List ℕ)) ∨
      (a = 23 ∧ b ≤ 43 ∧ r ∈ ([3,35,55,231] : List ℕ)) ∨
      (a = 29 ∧ b ≤ 37 ∧ r ∈ ([15,55] : List ℕ)))) ∨
    (p = 13 ∧ ((a = 11 ∧ b ≤ 67 ∧ r ∈ ([7,35,39,195] : List ℕ)) ∨
      (a = 17 ∧ b ≤ 31 ∧ r ∈ ([15,35,195,455] : List ℕ)) ∨
      (a = 19 ∧ b ≤ 29 ∧ r ∈ ([3,15,455] : List ℕ)))) ∨
    (p = 17 ∧ ((a = 11 ∧ b = 13 ∧ r ∈ ([7,255] : List ℕ)))) ∨
    (p = 19 ∧ ((a = 11 ∧ b = 13 ∧ r ∈ ([7,19] : List ℕ))))) := by
  obtain ⟨r,y,_,_,hy,rs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<n+1 by omega)
  have U := right_shapes (p,a,b) T _ (short_square (by omega) hy _ ht)
  dsimp only at U
  rw [Nat.prod_primeFactors_of_squarefree rs] at U
  have hr : r % 4 = 3 := by
    rw [Nat.even_iff] at he
    have s := square_residue y r (by omega)
    have hh := congrArg (fun i : ℕ => i%8) hy
    rw [Nat.mul_mod,s,one_mul,Nat.mod_mod] at hh
    omega
  exact ⟨r,y,hy.symm,U hr (mod_minus hn hy ma (by omega)) (mod_minus hn hy mb (by omega))⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a067730_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hn he hl hr h4 hrough hshape heq
  obtain ⟨h3,h5,h7⟩ := hshape
  rcases h7 with h7|h7
  · exact seven_left n hn he hl hr h4 h3 h5 h7 heq
  obtain ⟨p,a,b,c,pp,ap,bp,cp,hp,ha,hab,hbc,an,bn,cn,ht,hs,smallA,smallB,smallC⟩ :=
    split_right n hn he hl hr h3 h5 h7
  have S := narrow_R n p a b c hn he h4 h5 h7 pp ap bp cp hp ha hab hbc an bn cn hs ht smallC heq
  obtain ⟨bnd,T⟩ := pair_bound n p a b c hn he ap bp hp ha hab hbc an bn hs ht heq S
  have ma := smallA (lt_trans hab bnd)
  have mb := smallB bnd
  have h13 := hrough 13 (by decide) (by decide) (by decide)
  obtain ⟨hS,odd⟩ := odd_largest n p a b c hn he h4 h3 h5 h7 h13 ha hab hs ht ma mb T
  obtain ⟨r,y,hy,F⟩ := finish_shapes hn he h4 ha hab ht ma mb T
  clear T
  rcases F with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact h₁ n a b c r y hn he h4 hrough ha hab hbc hS odd ht hy h heq
  · exact h₂ n a b c r y hn he h4 hrough ha hab hbc hS odd ht hy h heq
  · exact h₃ n a b c r y hn he h4 hrough ha hab hbc hS odd ht hy h heq
  · exact h₄ n a b c r y hn he h4 hrough ha hab hbc hS odd ht hy h heq

end OMA.R_oeis_a067730_R1_H2_R1_H2_R1_H2_R1
