import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1
-- Credit: @para1lel
-- H3 := ∀ b q : ℕ, 9 ≤ b.factorization 3 → b.factorization 3 < 24 →     1 < b → q.Prime → 3 ≤ q → b.Coprime q →     (∀ p ∈ b.primeFactors, p < q) →     let n := b*q     n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →     (¬ (n.primeFactors.card ≤ 4 ∨       (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧         b = 3^u * 5^v * 17^w * 233^x))) →     let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)     let P := ∑ d ∈ b.properDivisors, (d : ℤ)     let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x     let G : ℤ := Nat.gcd (sigma 1 b) (2*b)     (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →     G ∣ E → 0 < E →     (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →     2 ≤ (b : ℤ)-P →       (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →       (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →       E < L ∧ G < L) →     ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/- The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.ThreeHighSingle
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if m%n = 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (¬ Nat.gcd (2*m) s ∣ z) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   decide (0 < a ∧ 0 < b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    decide (cap ≤ x) || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if m*(i*u)^(i+1) < 10^21 then (i+1)*u else ceiling m u i

def rough (p : ℕ) : Bool :=
  if p ≤ 101 then decide (Nat.gcd p 210 = 1) else decide (Nat.gcd p (Nat.factorial 101) = 1)

def testRange (lo hi : ℕ) (f : ℕ → Bool) := (List.range (hi-lo)).all fun i => f (lo+i)

def noSuffix (s lo a b top : ℕ) : Bool :=
  decide (top ≤ 4) && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    decide (y < lo^2 ∨ Nat.gcd y (min (lo-1) 101).factorial ≠ 1)

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  decide (2*m ≤ s) ||
  (let a := s/(2*m-s)+1
   let lo := max q a
   (decide ((s-z)%(2*m-s) ≠ 0 ∨ (s-z)/(2*m-s) < q ∨ 10^21 ≤ m*((s-z)/(2*m-s)))) &&
   (decide (10^21 ≤ m*lo^2) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    decide (220000000000 ≤ m ∨ 2*m ≤ s) ||
    (decide (13365 ≤ m ∧ s+1152 ≤ 2*m) &&
     (List.range (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)-b)).all fun j =>
       let t := b+j
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scan (C : Case) := (List.range 15).all fun a =>
  let h := 3^(a+9)
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 (a+9)) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 6 (C.q+2) m s &&
    (C.gaps.all fun z => decide (4 ∣ s ∧ z%4≠2) || decide (¬Nat.gcd (2*m) s ∣ z) || walk z 12 (C.q+2) m s)
theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  split <;> simp only [decide_eq_true_eq,hp.coprime_iff_not_dvd]
  · have dv : 210 ∣ Nat.factorial 7 := by decide
    exact fun h => (not_le.mpr lb) (hp.dvd_factorial.mp (h.trans dv))
  · exact fun h => by have := hp.dvd_factorial.mp h; omega

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  have h := List.all_eq_true.mp ok (t-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lb] using h

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      rw [div] at ok
      omega
    | cons x xs =>
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square := (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
        (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [decide_eq_true_eq,he] at w
        have low2 : (max b (s/(2*m-s)+1))^2 ≤ number ((t,e)::(p,j)::xs) :=
          (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega

theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) : 13365 ≤ m ∧ s+1152≤2*m := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<220000000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := List.all_eq_true.mp (ok.resolve_left (by omega)).2 (t-b) (List.mem_range.mpr (by omega))
    simp only [Nat.add_sub_of_le tlo,Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 243*C.p*C.q

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 5 ≤ C.p ∧ 7 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 7 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 10) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 1215*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 303≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case5_7 : Case := ⟨5,7,[2]⟩
def case5_11 : Case := ⟨5,11,[2, 7, 22]⟩
def case5_13 : Case := ⟨5,13,[2, 7, 11]⟩
def case5_17 : Case := ⟨5,17,[2, 7, 11]⟩
def case5_19 : Case := ⟨5,19,[2, 7, 11, 26]⟩
def case5_23 : Case := ⟨5,23,[2, 7, 11, 22, 34]⟩
def case5_29 : Case := ⟨5,29,[2, 7, 11, 22, 26, 67]⟩
def case5_31 : Case := ⟨5,31,[2, 7, 11, 22, 26, 38]⟩
def case5_37 : Case := ⟨5,37,[2, 7, 11, 22, 26, 34, 71]⟩
def case5_41 : Case := ⟨5,41,[2, 7, 11, 22, 26, 34, 38, 67, 79]⟩
def case5_43 : Case := ⟨5,43,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_47 : Case := ⟨5,47,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_53 : Case := ⟨5,53,[2, 7, 11, 22, 26, 34, 38, 79]⟩
def case5_59 : Case := ⟨5,59,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_61 : Case := ⟨5,61,[2, 7, 11, 22, 26, 34, 38, 83]⟩
def case5_67 : Case := ⟨5,67,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_71 : Case := ⟨5,71,[2, 7, 11, 22, 26, 34, 38, 67]⟩
def case5_73 : Case := ⟨5,73,[2, 7, 11, 22, 26, 34, 38, 67, 71, 107]⟩
def case5_79 : Case := ⟨5,79,[2, 7, 11, 22, 26, 34, 38, 67, 71]⟩
def case5_83 : Case := ⟨5,83,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 202]⟩
def case5_89 : Case := ⟨5,89,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 115]⟩
def case5_97 : Case := ⟨5,97,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 119]⟩
def case5_101 : Case := ⟨5,101,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 103]⟩
def case5_103 : Case := ⟨5,103,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 206, 218]⟩
def case7_11 : Case := ⟨7,11,[2, 5, 6, 26]⟩
def case7_13 : Case := ⟨7,13,[2, 5, 6, 15, 18]⟩
def case7_17 : Case := ⟨7,17,[2, 5, 6, 14, 15, 23]⟩
def case7_19 : Case := ⟨7,19,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_23 : Case := ⟨7,23,[2, 5, 6, 14, 15, 18]⟩
def case7_29 : Case := ⟨7,29,[2, 5, 6, 14, 15, 18, 23, 26]⟩
def case7_31 : Case := ⟨7,31,[2, 5, 6, 14, 15, 18, 23, 26, 45, 54]⟩
def case7_37 : Case := ⟨7,37,[2, 5, 6, 14, 15, 18, 23, 26, 42]⟩
def case7_41 : Case := ⟨7,41,[2, 5, 6, 14, 15, 18, 23, 26, 86]⟩
def case7_43 : Case := ⟨7,43,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45, 69]⟩
def case7_47 : Case := ⟨7,47,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45, 53, 62]⟩
def case7_53 : Case := ⟨7,53,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45, 50]⟩
def case11_13 : Case := ⟨11,13,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35, 68]⟩
def case11_17 : Case := ⟨11,17,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49, 76]⟩
def case11_19 : Case := ⟨11,19,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]⟩
def case11_23 : Case := ⟨11,23,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49, 52, 55, 58, 88]⟩
def case11_29 : Case := ⟨11,29,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 35, 55, 58, 78, 106]⟩
def case11_31 : Case := ⟨11,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 49, 66, 86, 89, 98]⟩
def case11_37 : Case := ⟨11,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 32, 35, 55, 59, 62, 66, 86, 89, 116]⟩
def case13_17 : Case := ⟨13,17,[2, 5, 6, 7, 8, 11, 15, 19, 24, 32, 35, 38, 46]⟩
def case13_19 : Case := ⟨13,19,[2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 34, 38, 54]⟩
def case13_23 : Case := ⟨13,23,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 29, 34, 38, 47, 57, 58, 68, 77]⟩
def case13_29 : Case := ⟨13,29,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24, 34, 35, 47, 58, 63, 74, 86, 102, 203]⟩
def case13_31 : Case := ⟨13,31,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24, 29, 33, 38, 46, 60, 63, 77, 99]⟩
def case17_19 : Case := ⟨17,19,[2, 5, 6, 7, 8, 11, 14, 15, 16, 24, 25, 33, 34, 35, 38, 41, 42, 43, 62, 65, 92, 119, 122, 143, 146]⟩
def case17_23 : Case := ⟨17,23,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 25, 34, 38, 42, 46, 58, 65, 66, 115]⟩
def case17_29 : Case := ⟨17,29,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 23, 24, 25, 34, 35, 43, 62, 67, 70, 75, 103]⟩
def case17_31 : Case := ⟨17,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 23, 24, 25, 33, 38, 42, 46, 50, 65, 66, 73, 74, 89, 131]⟩
def case19_23 : Case := ⟨19,23,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 25, 34, 38, 41, 44, 48, 64, 65, 68, 71, 74, 75, 215, 245]⟩
def case19_29 : Case := ⟨19,29,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 24, 25, 26, 34, 35, 43, 44, 45, 53, 54, 62, 63, 64, 71, 72, 73, 74, 83, 92, 102, 242]⟩
def case19_31 : Case := ⟨19,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 24, 25, 26, 33, 38, 42, 45, 48, 52, 64, 65, 72, 73, 74, 75, 83, 95, 99, 114, 126, 145, 176, 195]⟩
def case23_29 : Case := ⟨23,29,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 34, 43, 44, 45, 46, 47, 48, 49, 58, 67, 71, 74, 75, 76, 77, 86, 103, 226, 254, 310]⟩
def casesList := [case5_7, case5_11, case5_13, case5_17, case5_19, case5_23, case5_29, case5_31, case5_37, case5_41, case5_43, case5_47, case5_53, case5_59, case5_61, case5_67, case5_71, case5_73, case5_79, case5_83, case5_89, case5_97, case5_101, case5_103, case7_11, case7_13, case7_17, case7_19, case7_23, case7_29, case7_31, case7_37, case7_41, case7_43, case7_47, case7_53, case11_13, case11_17, case11_19, case11_23, case11_29, case11_31, case11_37, case13_17, case13_19, case13_23, case13_29, case13_31, case17_19, case17_23, case17_29, case17_31, case19_23, case19_29, case19_31, case23_29]


theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  have bound := (bootstrap_bound (ok h) df h).2
  have d : 1152≤2*m-s := by omega
  nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 13, 2 ≤ r ∧
    a*b*tailMinimum c r ≤ 50805263425290860 ∧
    4*((a-1)*(b-1)*tailDen c r) < 3*(a*b*tailNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 13)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 50805263425290860)
    (hi : 4*number ((p,i)::(q,j)::xs) < 3*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (tailMinimum_le_number fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (4:ℚ)/3 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 3]; exact hi : 4*number ys < divisorSum ys*3)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (tail_prod_upper ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, tailUpper_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(tailDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (tailDen_pos ac xs.length)
  have ub : (4:ℚ)/3 < (↑a*↑b*↑(tailNum c xs.length))/(↑(a-1)*↑(b-1)*↑(tailDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem candidates : ∀ p ∈ List.range 28, 5 ≤ p → p.Prime →
    ∀ q ∈ List.range 104, p+2 ≤ q → q.Prime →
      possiblePair p q (q+2) →
      ∃ C ∈ casesList, p=C.p ∧ q=C.q := by decide +kernel

theorem chooseCase {p q : ℕ} (pl : 5 ≤ p) (pp : p.Prime) (pq : p+2 ≤ q) (qp : q.Prime)
    (poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c) :
    ∃ C ∈ casesList, p=C.p ∧ q=C.q := by
  have pu : p < 28 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 28 30 32) (poss 28 30 32 (by decide) (by decide) (by decide)
      bad (by omega) (by omega))
  have qu : q < 104 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 5 104 106) (poss 5 104 106 (by decide) (by decide) (by decide)
      pl bad (by omega))
  exact candidates p (List.mem_range.mpr pu) pl pp q (List.mem_range.mpr qu)
    pq qp (poss p q _ (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl)
theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 9≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 50805263425290860 ∧ 4*number xs < 3*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : 9≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have powCap : 19683 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) a9
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a5 : 5≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-5)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-5))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-5))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=243*3^(a-5) := by
    rw [show (243:ℕ)=3^5 by decide,←pow_add,show 5+(a-5)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {a i j : ℕ} (hm : Seeded C) (ok : scan C = true)
    (a9 : 9≤a) (au : a<24) (ip : 0 < i) (jp : 0 < j)
    (lt : 3^a*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^a*C.p^i*C.q^j
    let s := powerSum 3 a*powerSum C.p i*powerSum C.q j
    bootstrap 6 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have h := List.all_eq_true.mp ok (a-9) (List.mem_range.mpr (by omega))
  simp only [show a-9+9=a by omega] at h
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^a*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have a₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) h
  have a₂ := powers_sound (by omega) jp (by positivity) cap small a₁
  simp only [Bool.and_eq_true] at a₂
  refine ⟨a₂.1,?_⟩
  intro z hz mod4 dvd
  have x := List.all_eq_true.mp a₂.2 z hz
  simp only [Bool.or_eq_true,decide_eq_true_eq] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v);exact u (mod4 h);exact v dvd)

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : scan C = true) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (a9 : 9≤a) (au : a<24) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^a*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^a*C.p^i*C.q^j
    let s := powerSum 3 a*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=a) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK a9 au ip jp cap
  have init := first_lift (a:=a) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*9^6 := by
    have v : 19683≤3^a := Nat.pow_le_pow_right (by decide : 0<3) a9
    have h : 688905 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 19683≤powerSum 3 a := (Nat.pow_le_pow_right (by decide : 0<3) a9).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 a*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    {n p q t i j e : ℕ} {xs : Coordinates} (a9 : 9≤n.factorization 3) (au : n.factorization 3<24)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim a9 coords
  have lu : xs.length+1 < 13 := by
    by_contra! bad
    have ub := tailMinimum_le_number fit
    have ld : 15≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (tailMinimum_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ tailMinimum 5 15≤50805263425290860) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  obtain ⟨C,mem,rfl,rfl⟩ := chooseCase pl pp pq qp poss
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3^(n.factorization 3)*C.p^i*C.q^j*number ((t,e)::xs) := by
    simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm hc pp qp pq a9 au ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : 9≤b.factorization 3) (expU : b.factorization 3<24)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q
  change 4<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have ep : 9≤n.factorization 3 := exp3.trans
    (Nat.factorization_le_factorization_mul_left hq.ne_zero 3)
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q∣b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq,h,bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,hq.factorization]
    simp
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single :=  lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  have eu : n.factorization 3 < 24 := by
    dsimp [n]
    rw [Nat.factorization_mul bp hq.ne_zero,hq.factorization]
    simpa [q3.ne,q3.ne'] using expU
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  exact select_case certificate ep eu bound odd abundant primitive coords tail
    single (by simp only [List.length_cons] at len;omega)


set_option maxHeartbeats 0 in
theorem seed5_7 : Seeded case5_7 :=
  start (g:=2) (k:=13) (n:=2127) (last:=7)
    (L:=[1, 3, 5, 7]) (D:=[9, 15, 21, 27, 35, 45, 63, 81, 105, 135, 189, 243, 315, 405, 567]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_11 : Seeded case5_11 :=
  start (g:=22) (k:=81) (n:=3342) (last:=33)
    (L:=[1, 3, 5, 9, 11, 15, 27, 33]) (D:=[45, 55, 81, 99, 135, 165, 243, 297, 405, 495, 891, 1215]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_13 : Seeded case5_13 :=
  start (g:=11) (k:=61) (n:=3949) (last:=27)
    (L:=[1, 3, 5, 9, 13, 15, 27]) (D:=[39, 45, 65, 81, 117, 135, 195, 243, 351, 405, 585, 1053, 1215]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_17 : Seeded case5_17 :=
  start (g:=11) (k:=38) (n:=5164) (last:=17)
    (L:=[1, 3, 5, 9, 15, 17]) (D:=[27, 45, 51, 81, 85, 135, 153, 243, 255, 405, 459, 765, 1215, 1377]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_19 : Seeded case5_19 :=
  start (g:=26) (k:=97) (n:=5772) (last:=45)
    (L:=[1, 3, 5, 9, 15, 19, 27, 45]) (D:=[57, 81, 95, 135, 171, 243, 285, 405, 513, 855, 1215, 1539, 2565]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_23 : Seeded case5_23 :=
  start (g:=34) (k:=162) (n:=6987) (last:=69)
    (L:=[1, 3, 5, 9, 15, 23, 27, 45, 69]) (D:=[81, 115, 135, 207, 243, 345, 405, 621, 1035, 1215, 1863, 3105]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_29 : Seeded case5_29 :=
  start (g:=67) (k:=234) (n:=8809) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 81, 87]) (D:=[135, 145, 243, 261, 405, 435, 783, 1215, 1305, 2349, 3915]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_31 : Seeded case5_31 :=
  start (g:=38) (k:=178) (n:=9417) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 31, 45, 81]) (D:=[93, 135, 155, 243, 279, 405, 465, 837, 1215, 1395, 2511, 4185]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_37 : Seeded case5_37 :=
  start (g:=71) (k:=262) (n:=11239) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 81, 111]) (D:=[135, 185, 243, 333, 405, 555, 999, 1215, 1665, 2997, 4995]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_41 : Seeded case5_41 :=
  start (g:=79) (k:=270) (n:=12454) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 81, 123]) (D:=[135, 205, 243, 369, 405, 615, 1107, 1215, 1845, 3321, 5535]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_43 : Seeded case5_43 :=
  start (g:=38) (k:=190) (n:=13062) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 81]) (D:=[129, 135, 215, 243, 387, 405, 645, 1161, 1215, 1935, 3483, 5805]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_47 : Seeded case5_47 :=
  start (g:=38) (k:=194) (n:=14277) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 81]) (D:=[135, 141, 235, 243, 405, 423, 705, 1215, 1269, 2115, 3807, 6345]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_53 : Seeded case5_53 :=
  start (g:=79) (k:=294) (n:=16099) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 81, 135]) (D:=[159, 243, 265, 405, 477, 795, 1215, 1431, 2385, 4293, 7155]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_59 : Seeded case5_59 :=
  start (g:=38) (k:=125) (n:=17922) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[81, 135, 177, 243, 295, 405, 531, 885, 1215, 1593, 2655, 4779, 7965]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_61 : Seeded case5_61 :=
  start (g:=83) (k:=298) (n:=18529) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 81, 135]) (D:=[183, 243, 305, 405, 549, 915, 1215, 1647, 2745, 4941, 8235]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_67 : Seeded case5_67 :=
  start (g:=38) (k:=133) (n:=20352) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[81, 135, 201, 243, 335, 405, 603, 1005, 1215, 1809, 3015, 5427, 9045]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_71 : Seeded case5_71 :=
  start (g:=67) (k:=324) (n:=21567) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 81, 135]) (D:=[213, 243, 355, 405, 639, 1065, 1215, 1917, 3195, 5751, 9585]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_73 : Seeded case5_73 :=
  start (g:=107) (k:=505) (n:=22174) (last:=219)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 81, 135, 219]) (D:=[243, 365, 405, 657, 1095, 1215, 1971, 3285, 5913, 9855]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_79 : Seeded case5_79 :=
  start (g:=71) (k:=328) (n:=23997) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 81, 135]) (D:=[237, 243, 395, 405, 711, 1185, 1215, 2133, 3555, 6399, 10665]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_83 : Seeded case5_83 :=
  start (g:=202) (k:=693) (n:=25212) (last:=249)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 83, 135, 243, 249]) (D:=[405, 415, 747, 1215, 1245, 2241, 3735, 6723, 11205]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_89 : Seeded case5_89 :=
  start (g:=115) (k:=537) (n:=27034) (last:=243)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 89, 135, 243]) (D:=[267, 405, 445, 801, 1215, 1335, 2403, 4005, 7209, 12015]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_97 : Seeded case5_97 :=
  start (g:=119) (k:=541) (n:=29464) (last:=243)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 97, 135, 243]) (D:=[291, 405, 485, 873, 1215, 1455, 2619, 4365, 7857, 13095]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_101 : Seeded case5_101 :=
  start (g:=103) (k:=561) (n:=30679) (last:=243)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 101, 135, 243]) (D:=[303, 405, 505, 909, 1215, 1515, 2727, 4545, 8181, 13635]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed5_103 : Seeded case5_103 :=
  start (g:=218) (k:=757) (n:=31287) (last:=309)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 103, 135, 243, 309]) (D:=[405, 515, 927, 1215, 1545, 2781, 4635, 8343, 13905]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_11 : Seeded case7_11 :=
  start (g:=26) (k:=148) (n:=4678) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 27, 33, 63]) (D:=[77, 81, 99, 189, 231, 243, 297, 567, 693, 891, 1701]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_13 : Seeded case7_13 :=
  start (g:=18) (k:=62) (n:=5529) (last:=27)
    (L:=[1, 3, 7, 9, 13, 21, 27]) (D:=[39, 63, 81, 91, 117, 189, 243, 273, 351, 567, 819, 1053, 1701]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_17 : Seeded case7_17 :=
  start (g:=23) (k:=112) (n:=7230) (last:=51)
    (L:=[1, 3, 7, 9, 17, 21, 27, 51]) (D:=[63, 81, 119, 153, 189, 243, 357, 459, 567, 1071, 1377, 1701, 3213]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_19 : Seeded case7_19 :=
  start (g:=45) (k:=161) (n:=8080) (last:=63)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 63]) (D:=[81, 133, 171, 189, 243, 399, 513, 567, 1197, 1539, 1701, 3591]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_23 : Seeded case7_23 :=
  start (g:=18) (k:=204) (n:=9781) (last:=69)
    (L:=[1, 3, 7, 9, 21, 23, 27, 63, 69]) (D:=[81, 161, 189, 207, 243, 483, 567, 621, 1449, 1701, 1863, 4347]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_29 : Seeded case7_29 :=
  start (g:=26) (k:=133) (n:=12333) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 29, 63]) (D:=[81, 87, 189, 203, 243, 261, 567, 609, 783, 1701, 1827, 2349, 5481]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_31 : Seeded case7_31 :=
  start (g:=54) (k:=188) (n:=13183) (last:=81)
    (L:=[1, 3, 7, 9, 21, 27, 31, 63, 81]) (D:=[93, 189, 217, 243, 279, 567, 651, 837, 1701, 1953, 2511, 5859]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_37 : Seeded case7_37 :=
  start (g:=42) (k:=125) (n:=15735) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 37, 63]) (D:=[81, 111, 189, 243, 259, 333, 567, 777, 999, 1701, 2331, 2997, 6993]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_41 : Seeded case7_41 :=
  start (g:=86) (k:=289) (n:=17436) (last:=123)
    (L:=[1, 3, 7, 9, 21, 27, 41, 63, 81, 123]) (D:=[189, 243, 287, 369, 567, 861, 1107, 1701, 2583, 3321, 7749]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_43 : Seeded case7_43 :=
  start (g:=69) (k:=314) (n:=18286) (last:=129)
    (L:=[1, 3, 7, 9, 21, 27, 43, 63, 81, 129]) (D:=[189, 243, 301, 387, 567, 903, 1161, 1701, 2709, 3483, 8127]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_47 : Seeded case7_47 :=
  start (g:=62) (k:=337) (n:=19987) (last:=141)
    (L:=[1, 3, 7, 9, 21, 27, 47, 63, 81, 141]) (D:=[189, 243, 329, 423, 567, 987, 1269, 1701, 2961, 3807, 8883]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed7_53 : Seeded case7_53 :=
  start (g:=50) (k:=133) (n:=22539) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 53, 63]) (D:=[81, 159, 189, 243, 371, 477, 567, 1113, 1431, 1701, 3339, 4293, 10017]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_13 : Seeded case11_13 :=
  start (g:=68) (k:=247) (n:=8688) (last:=99)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 81, 99]) (D:=[117, 143, 243, 297, 351, 429, 891, 1053, 1287, 2673, 3159]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_17 : Seeded case11_17 :=
  start (g:=76) (k:=255) (n:=11361) (last:=99)
    (L:=[1, 3, 9, 11, 17, 27, 33, 51, 81, 99]) (D:=[153, 187, 243, 297, 459, 561, 891, 1377, 1683, 2673, 4131]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_19 : Seeded case11_19 :=
  start (g:=35) (k:=124) (n:=12697) (last:=57)
    (L:=[1, 3, 9, 11, 19, 27, 33, 57]) (D:=[81, 99, 171, 209, 243, 297, 513, 627, 891, 1539, 1881, 2673, 4617]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_23 : Seeded case11_23 :=
  start (g:=88) (k:=474) (n:=15370) (last:=207)
    (L:=[1, 3, 9, 11, 23, 27, 33, 69, 81, 99, 207]) (D:=[243, 253, 297, 621, 759, 891, 1863, 2277, 2673, 5589]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_29 : Seeded case11_29 :=
  start (g:=106) (k:=516) (n:=19380) (last:=243)
    (L:=[1, 3, 9, 11, 27, 29, 33, 81, 87, 99, 243]) (D:=[261, 297, 319, 783, 891, 957, 2349, 2673, 2871, 7047, 8613]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_31 : Seeded case11_31 :=
  start (g:=98) (k:=532) (n:=20716) (last:=243)
    (L:=[1, 3, 9, 11, 27, 31, 33, 81, 93, 99, 243]) (D:=[279, 297, 341, 837, 891, 1023, 2511, 2673, 3069, 7533, 9207]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed11_37 : Seeded case11_37 :=
  start (g:=116) (k:=538) (n:=24726) (last:=243)
    (L:=[1, 3, 9, 11, 27, 33, 37, 81, 99, 111, 243]) (D:=[297, 333, 407, 891, 999, 1221, 2673, 2997, 3663, 8991, 10989]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed13_17 : Seeded case13_17 :=
  start (g:=46) (k:=194) (n:=13426) (last:=81)
    (L:=[1, 3, 9, 13, 17, 27, 39, 51, 81]) (D:=[117, 153, 221, 243, 351, 459, 663, 1053, 1377, 1989, 3159, 4131]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed13_19 : Seeded case13_19 :=
  start (g:=54) (k:=194) (n:=15006) (last:=81)
    (L:=[1, 3, 9, 13, 19, 27, 39, 57, 81]) (D:=[117, 171, 243, 247, 351, 513, 741, 1053, 1539, 2223, 3159, 4617]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed13_23 : Seeded case13_23 :=
  start (g:=77) (k:=304) (n:=18165) (last:=117)
    (L:=[1, 3, 9, 13, 23, 27, 39, 69, 81, 117]) (D:=[207, 243, 299, 351, 621, 897, 1053, 1863, 2691, 3159, 5589, 8073]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed13_29 : Seeded case13_29 :=
  start (g:=203) (k:=706) (n:=22903) (last:=261)
    (L:=[1, 3, 9, 13, 27, 29, 39, 81, 87, 117, 243, 261]) (D:=[351, 377, 783, 1053, 1131, 2349, 3159, 3393, 7047, 10179]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed13_31 : Seeded case13_31 :=
  start (g:=99) (k:=557) (n:=24483) (last:=243)
    (L:=[1, 3, 9, 13, 27, 31, 39, 81, 93, 117, 243]) (D:=[279, 351, 403, 837, 1053, 1209, 2511, 3159, 3627, 7533, 10881]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed17_19 : Seeded case17_19 :=
  start (g:=146) (k:=442) (n:=19623) (last:=171)
    (L:=[1, 3, 9, 17, 19, 27, 51, 57, 81, 153, 171]) (D:=[243, 323, 459, 513, 969, 1377, 1539, 2907, 4131, 4617, 8721]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed17_23 : Seeded case17_23 :=
  start (g:=115) (k:=525) (n:=23754) (last:=207)
    (L:=[1, 3, 9, 17, 23, 27, 51, 69, 81, 153, 207]) (D:=[243, 391, 459, 621, 1173, 1377, 1863, 3519, 4131, 5589, 10557]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed17_29 : Seeded case17_29 :=
  start (g:=103) (k:=354) (n:=29950) (last:=153)
    (L:=[1, 3, 9, 17, 27, 29, 51, 81, 87, 153]) (D:=[243, 261, 459, 493, 783, 1377, 1479, 2349, 4131, 4437, 7047, 13311]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed17_31 : Seeded case17_31 :=
  start (g:=131) (k:=577) (n:=32016) (last:=243)
    (L:=[1, 3, 9, 17, 27, 31, 51, 81, 93, 153, 243]) (D:=[279, 459, 527, 837, 1377, 1581, 2511, 4131, 4743, 7533, 14229]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed19_23 : Seeded case19_23 :=
  start (g:=245) (k:=1101) (n:=26548) (last:=437)
    (L:=[1, 3, 9, 19, 23, 27, 57, 69, 81, 171, 207, 243, 437]) (D:=[513, 621, 1311, 1539, 1863, 3933, 4617, 5589, 11799]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed19_29 : Seeded case19_29 :=
  start (g:=242) (k:=1258) (n:=33474) (last:=513)
    (L:=[1, 3, 9, 19, 27, 29, 57, 81, 87, 171, 243, 261, 513]) (D:=[551, 783, 1539, 1653, 2349, 4617, 4959, 7047, 14877]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed19_31 : Seeded case19_31 :=
  start (g:=195) (k:=818) (n:=35782) (last:=279)
    (L:=[1, 3, 9, 19, 27, 31, 57, 81, 93, 171, 243, 279]) (D:=[513, 589, 837, 1539, 1767, 2511, 4617, 5301, 7533, 15903]) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem seed23_29 : Seeded case23_29 :=
  start (g:=310) (k:=1350) (n:=40521) (last:=621)
    (L:=[1, 3, 9, 23, 27, 29, 69, 81, 87, 207, 243, 261, 621]) (D:=[667, 783, 1863, 2001, 2349, 5589, 6003, 7047, 18009]) (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_7 : scan case5_7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_11 : scan case5_11 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_13 : scan case5_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_17 : scan case5_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_19 : scan case5_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_23 : scan case5_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29 : scan case5_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_31 : scan case5_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37 : scan case5_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41 : scan case5_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43 : scan case5_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47 : scan case5_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53 : scan case5_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59 : scan case5_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61 : scan case5_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67 : scan case5_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71 : scan case5_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73 : scan case5_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_79 : scan case5_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_83 : scan case5_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_89 : scan case5_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_97 : scan case5_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_101 : scan case5_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_103 : scan case5_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_11 : scan case7_11 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_13 : scan case7_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_17 : scan case7_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_19 : scan case7_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_23 : scan case7_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_29 : scan case7_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31 : scan case7_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37 : scan case7_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_41 : scan case7_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_43 : scan case7_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_47 : scan case7_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_53 : scan case7_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13 : scan case11_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17 : scan case11_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19 : scan case11_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23 : scan case11_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29 : scan case11_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31 : scan case11_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37 : scan case11_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17 : scan case13_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19 : scan case13_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23 : scan case13_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29 : scan case13_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31 : scan case13_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19 : scan case17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23 : scan case17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29 : scan case17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_31 : scan case17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23 : scan case19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29 : scan case19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_31 : scan case19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_29 : scan case23_29 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ scan C = true := by
  simp only [casesList,List.forall_mem_cons]
  exact ⟨⟨seed5_7,scan5_7⟩,
    ⟨seed5_11,scan5_11⟩,
    ⟨seed5_13,scan5_13⟩,
    ⟨seed5_17,scan5_17⟩,
    ⟨seed5_19,scan5_19⟩,
    ⟨seed5_23,scan5_23⟩,
    ⟨seed5_29,scan5_29⟩,
    ⟨seed5_31,scan5_31⟩,
    ⟨seed5_37,scan5_37⟩,
    ⟨seed5_41,scan5_41⟩,
    ⟨seed5_43,scan5_43⟩,
    ⟨seed5_47,scan5_47⟩,
    ⟨seed5_53,scan5_53⟩,
    ⟨seed5_59,scan5_59⟩,
    ⟨seed5_61,scan5_61⟩,
    ⟨seed5_67,scan5_67⟩,
    ⟨seed5_71,scan5_71⟩,
    ⟨seed5_73,scan5_73⟩,
    ⟨seed5_79,scan5_79⟩,
    ⟨seed5_83,scan5_83⟩,
    ⟨seed5_89,scan5_89⟩,
    ⟨seed5_97,scan5_97⟩,
    ⟨seed5_101,scan5_101⟩,
    ⟨seed5_103,scan5_103⟩,
    ⟨seed7_11,scan7_11⟩,
    ⟨seed7_13,scan7_13⟩,
    ⟨seed7_17,scan7_17⟩,
    ⟨seed7_19,scan7_19⟩,
    ⟨seed7_23,scan7_23⟩,
    ⟨seed7_29,scan7_29⟩,
    ⟨seed7_31,scan7_31⟩,
    ⟨seed7_37,scan7_37⟩,
    ⟨seed7_41,scan7_41⟩,
    ⟨seed7_43,scan7_43⟩,
    ⟨seed7_47,scan7_47⟩,
    ⟨seed7_53,scan7_53⟩,
    ⟨seed11_13,scan11_13⟩,
    ⟨seed11_17,scan11_17⟩,
    ⟨seed11_19,scan11_19⟩,
    ⟨seed11_23,scan11_23⟩,
    ⟨seed11_29,scan11_29⟩,
    ⟨seed11_31,scan11_31⟩,
    ⟨seed11_37,scan11_37⟩,
    ⟨seed13_17,scan13_17⟩,
    ⟨seed13_19,scan13_19⟩,
    ⟨seed13_23,scan13_23⟩,
    ⟨seed13_29,scan13_29⟩,
    ⟨seed13_31,scan13_31⟩,
    ⟨seed17_19,scan17_19⟩,
    ⟨seed17_23,scan17_23⟩,
    ⟨seed17_29,scan17_29⟩,
    ⟨seed17_31,scan17_31⟩,
    ⟨seed19_23,scan19_23⟩,
    ⟨seed19_29,scan19_29⟩,
    ⟨seed19_31,scan19_31⟩,
    ⟨seed23_29,scan23_29⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply,← Nat.cast_sum,s,Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T,?_,val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd,?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro b q low high hb hq _hq3 _cop largest _n bound odd abundant primitive _three many
  intro _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest low high bound odd abundant primitive card)

