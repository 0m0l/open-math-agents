import OMAReductions.R_oeis_a067992_R2_H2_R1

open scoped BigOperators

lemma totient_lower_bound {u : ℕ} (hu : 0 < u) :
    u * (2 ^ u.primeFactors.card) ^ 2 ≤ 30 * u.totient ^ 2 := by
  have small_cases : ∀ s ∈ ({2, 3, 5} : Finset ℕ).powerset,
      (∏ p ∈ s, 4 * p) ≤ 30 * ∏ p ∈ s, (p - 1) ^ 2 := by decide
  have hs : u.primeFactors.filter (· ≤ 5) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have htwo := hprime.two_le
    interval_cases p <;> norm_num at *
  have hsmall := small_cases _ (Finset.mem_powerset.mpr hs)
  have hlarge : (∏ p ∈ u.primeFactors with ¬p ≤ 5, 4 * p) ≤
      ∏ p ∈ u.primeFactors with ¬p ≤ 5, (p - 1) ^ 2 := by
    apply Finset.prod_le_prod'
    intro p hp
    have hp := (Finset.mem_filter.mp hp).2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ p by omega)
    rw [show 6 + k - 1 = k + 5 by omega]
    nlinarith
  have hprod := Nat.mul_le_mul hsmall hlarge
  rw [Nat.mul_assoc, Finset.prod_filter_mul_prod_filter_not,
    Finset.prod_filter_mul_prod_filter_not, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_pow] at hprod
  let r := ∏ p ∈ u.primeFactors, p
  let s := ∏ p ∈ u.primeFactors, (p - 1)
  let q := u / r
  have hq : q * r = u := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd u)
  have hq1 : 1 ≤ q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hq
    exact hu.ne' hq.symm
  have ht : u.totient = q * s := Nat.totient_eq_div_primeFactors_mul u
  have hpow : (2 ^ u.primeFactors.card) ^ 2 = 4 ^ u.primeFactors.card := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    u * (2 ^ u.primeFactors.card) ^ 2 = q * (4 ^ u.primeFactors.card * r) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_right_comm, hq]
    _ ≤ q * (30 * s ^ 2) := Nat.mul_le_mul_left q hprod
    _ = (30 * s ^ 2) * q := Nat.mul_comm _ _
    _ ≤ (30 * s ^ 2) * (q * q) := by
      apply Nat.mul_le_mul_left
      simpa using Nat.mul_le_mul_left q hq1
    _ = 30 * u.totient ^ 2 := by rw [ht]; ring

namespace OMA.A067992

open Finset

/-- Number of integers below v that are coprime to u. -/
def count (u v : ℕ) : ℕ := ((range v).filter (Nat.Coprime u)).card

noncomputable def density (u : ℕ) : ℚ := (u.totient : ℚ) / u

lemma lt_ceil_iff {p x v : ℕ} (hp : 0 < p) :
    x < v ⌈/⌉ p ↔ p * x < v := by
  exact lt_iff_lt_of_le_iff_le (ceilDiv_le_iff_le_mul hp)

/-- Adjoining a new prime removes exactly its multiples from the sifted interval. -/
lemma count_prime_pow_add (a p e v : ℕ) (hp : p.Prime) (ha : ¬p ∣ a) (he : 0 < e) :
    count (p ^ e * a) v + count a (v ⌈/⌉ p) = count a v := by
  have hc := (hp.coprime_iff_not_dvd.mpr ha).symm
  let s := (range v).filter (Nat.Coprime a)
  have good : s.filter (fun x => ¬p ∣ x) = (range v).filter (Nat.Coprime (p ^ e * a)) := by
    ext x
    simp [s, Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff he, hp.coprime_iff_not_dvd,
      and_comm, and_left_comm]
  have bad : s.filter (fun x => p ∣ x) =
      ((range (v ⌈/⌉ p)).filter (Nat.Coprime a)).image (fun y => p * y) := by
    ext x
    simp only [s, mem_filter, mem_range, mem_image, lt_ceil_iff hp.pos]
    constructor
    · rintro ⟨⟨hx, hcop⟩, y, rfl⟩
      exact ⟨y, ⟨hx, (Nat.coprime_mul_iff_right.mp hcop).2⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hcop⟩, rfl⟩
      exact ⟨⟨hy, hc.mul_right hcop⟩, dvd_mul_right _ _⟩
  have h := s.card_filter_add_card_filter_not (fun x => p ∣ x)
  rw [good, bad, card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hp.pos h)] at h
  exact (Nat.add_comm _ _).trans h

lemma density_prime_pow (a p e : ℕ) (hp : p.Prime) (ha : ¬p ∣ a) (he : 0 < e) :
    density (p ^ e * a) = density a * (1 - 1 / p) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hpa := (hp.coprime_iff_not_dvd.mpr ha).pow_left (e + 1)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha0' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  unfold density
  rw [Nat.totient_mul hpa, Nat.totient_prime_pow_succ hp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, pow_succ]
  field_simp

lemma ceil_bounds (v p : ℕ) (hp : 0 < p) :
    (v : ℚ) / p ≤ (v ⌈/⌉ p : ℕ) ∧ ((v ⌈/⌉ p : ℕ) : ℚ) ≤ (v : ℚ) / p + 1 := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  constructor
  · apply (div_le_iff₀ hp').mpr
    exact_mod_cast (by simpa [mul_comm] using ((ceilDiv_le_iff_le_mul hp).mp (le_refl (v ⌈/⌉ p))) : v ≤ (v ⌈/⌉ p) * p)
  · apply (Nat.cast_le.mpr ?_).trans (show (((v / p + 1 : ℕ) : ℚ)) ≤ (v : ℚ) / p + 1 by
      push_cast
      exact add_le_add_left (Nat.cast_div_le (α := ℚ) (m := v) (n := p)) 1)
    apply (ceilDiv_le_iff_le_mul hp).mpr
    have := Nat.mod_add_div v p
    have := Nat.mod_lt v hp
    nlinarith

/-- Center the rounding error at each new prime. Subtracting the two interval counts
cancels their centers, and ceiling division contributes at most one after recentering. -/
lemma count_discrepancy_centered (u : ℕ) : 0 < u → ∀ v : ℕ,
    |2 * ((count u v : ℚ) - density u * v) + (if u = 1 then 0 else 1)| ≤
      2 ^ u.primeFactors.card - 1 := by
  induction u using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    intro _ v
    simp [count, density]
  | prime_pow_mul a p e hp ha he ih =>
    intro hau v
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hz => ha (hz ▸ dvd_zero _))
    have hc := count_prime_pow_add a p e v hp ha he
    have hc' : (count (p ^ e * a) v : ℚ) = count a v - count a (v ⌈/⌉ p) := by
      apply eq_sub_of_add_eq
      exact_mod_cast hc
    have hpf : (p ^ e * a).primeFactors.card = a.primeFactors.card + 1 := by
      have hnot : p ∉ a.primeFactors := fun h => ha (Nat.dvd_of_mem_primeFactors h)
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ha0.ne', Nat.primeFactors_prime_pow he.ne' hp]
      simp [hnot]
    have dh : 0 ≤ density a := by unfold density; positivity
    have dl : density a ≤ 1 := by
      unfold density
      exact (div_le_one (by exact_mod_cast ha0)).mpr (by exact_mod_cast Nat.totient_le a)
    obtain ⟨hv, hv'⟩ := abs_le.mp (ih ha0 v)
    obtain ⟨hw, hw'⟩ := abs_le.mp (ih ha0 (v ⌈/⌉ p))
    obtain ⟨hlo,hhi⟩ := ceil_bounds v p hp.pos
    have hlow := mul_le_mul_of_nonneg_left hlo dh
    have hhigh := mul_le_mul_of_nonneg_left hhi dh
    have hbig : p ^ e * a ≠ 1 := by
      have h₁ := Nat.le_self_pow he.ne' p
      have h₂ : p ^ e ≤ p ^ e * a := Nat.le_mul_of_pos_right _ ha0
      have := hp.one_lt
      omega
    rw [hc', density_prime_pow a p e hp ha he, hpf, pow_succ, if_neg hbig]
    apply abs_le.mpr
    constructor <;> linarith [show density a * ((v : ℚ) / p) = density a * (1 / p) * v by ring]


lemma count_error {u : ℕ} (hu : 1 < u) (v : ℕ) :
    -(2 ^ u.primeFactors.card : ℚ) ≤ 2 * ((count u v : ℚ) - density u * v) ∧
    2 * ((count u v : ℚ) - density u * v) ≤ 2 ^ u.primeFactors.card := by
  have hc := abs_le.mp (count_discrepancy_centered u (by omega) v)
  rw [if_neg (by omega : u ≠ 1)] at hc
  constructor <;> linarith [hc.1, hc.2]

lemma density_mul_ge (d u : ℕ) : density d * density u ≤ density (d * u) := by
  unfold density
  rw [div_mul_div_comm, Nat.cast_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_super_multiplicative d u)
    (by positivity)

lemma error_mul_le {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    (2 : ℚ) ^ (d * u).primeFactors.card ≤
      2 ^ d.primeFactors.card * 2 ^ u.primeFactors.card := by
  rw [Nat.primeFactors_mul hd.ne' hu.ne', ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_union_le _ _)

/-- Above this threshold the totient densities give enough margin to absorb
the three discrepancy errors. The tight coefficient comes from d = 5. -/
lemma large_case {d u v : ℕ} (hd : d ∈ ({5, 8, 10, 12} : Finset ℕ)) (hu : 2 ≤ u)
    (hsize : 10 * 2 ^ u.primeFactors.card * u ≤ v * u.totient) :
    2 * count u v + 2 * count (d * u) v ≤ count (d * u) (d * v) := by
  have hd0 : 0 < d := by
    simp only [mem_insert, mem_singleton] at hd
    omega
  have hdu : 1 < d * u := by nlinarith
  have h1 := (count_error hu v).2
  have h2 := (count_error hdu v).2
  have h3 := (count_error hdu (d * v)).1
  have h4 := error_mul_le hd0 (show 0 < u by omega)
  have h5 := mul_le_mul_of_nonneg_right (density_mul_ge d u) (show (0:ℚ) ≤ v by positivity)
  have h6 : (10:ℚ) * 2 ^ u.primeFactors.card ≤ density u * v := by
    unfold density
    rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (show 0 < u by omega))]
    simpa only [mul_comm (u.totient : ℚ) (v : ℚ)] using
      (show (10:ℚ) * 2 ^ u.primeFactors.card * u ≤ v * u.totient by exact_mod_cast hsize)
  have ht : (2:ℚ) * count u v + 2 * count (d * u) v ≤ count (d * u) (d * v) := by
    push_cast at h3
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rw [show density 5 = (4:ℚ) / 5 by decide +kernel] at h5
      rw [show (5:ℕ).primeFactors.card = 1 by decide +kernel] at h4
      norm_num at h3 h4
      linarith
    · rw [show density 8 = (4:ℚ) / 8 by decide +kernel] at h5
      rw [show (8:ℕ).primeFactors.card = 1 by decide +kernel] at h4
      norm_num at h3 h4
      linarith
    · rw [show density 10 = (4:ℚ) / 10 by decide +kernel] at h5
      rw [show (10:ℕ).primeFactors.card = 2 by decide +kernel] at h4
      norm_num at h3 h4
      linarith
    · rw [show density 12 = (4:ℚ) / 12 by decide +kernel] at h5
      rw [show (12:ℕ).primeFactors.card = 2 by decide +kernel] at h4
      norm_num at h3 h4
      linarith
  exact_mod_cast ht

end OMA.A067992

namespace OMA.A067992

lemma small_modulus {u v : ℕ} (huv : u < v)
    (hsmall : v * u.totient < 10 * 2 ^ u.primeFactors.card * u)
    (hphi : u * (2 ^ u.primeFactors.card) ^ 2 ≤ 30 * u.totient ^ 2) :
    u < 3000 := by
  let w : ℕ := 2 ^ u.primeFactors.card
  have hlt : u.totient < 10 * w := by
    have lower : u.totient * u ≤ v * u.totient := by
      rw [Nat.mul_comm u.totient u]
      exact Nat.mul_le_mul_right _ huv.le
    exact Nat.lt_of_mul_lt_mul_right (lower.trans_lt hsmall)
  have hsquare : u.totient ^ 2 < (10 * w) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by decide)
  have hbound : u * w ^ 2 < 3000 * w ^ 2 := calc
    u * w ^ 2 ≤ 30 * u.totient ^ 2 := hphi
    _ < 30 * (10 * w) ^ 2 := Nat.mul_lt_mul_of_pos_left hsquare (by decide)
    _ = 3000 * w ^ 2 := by ring
  exact Nat.lt_of_mul_lt_mul_right hbound

end OMA.A067992

namespace OMA.A067992.FiniteCert

open OMA.A067992 Finset

/-- Inclusion-exclusion for a list of prime factors, with repeats allowed. -/
def sieve : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: l, x => if p ∈ l then sieve l x else sieve l x - sieve l ((x + p - 1) / p)

lemma sieve_spec (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) (x : ℕ) :
    sieve l x = count l.prod x := by
  induction l generalizing x with
  | nil => simp [sieve, count, Nat.Coprime]
  | cons p l ih =>
    have hprime := hp p (by simp)
    have htail : ∀ q ∈ l, Nat.Prime q := fun q hq => hp q (by simp [hq])
    simp only [sieve, List.prod_cons]
    split_ifs with h
    · rw [ih htail]
      unfold count
      congr 1
      ext y
      simp only [mem_filter, mem_range, Nat.coprime_mul_iff_left]
      exact and_congr_right fun _ => ⟨fun hy => ⟨hy.coprime_dvd_left (List.dvd_prod h), hy⟩, And.right⟩
    · have hd : ¬p ∣ l.prod := fun hd => h (mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hprime)
          (fun q hq => Nat.prime_iff.mp (htail q hq)) hd)
      have he := count_prime_pow_add l.prod p 1 x hprime hd (by decide)
      rw [pow_one, Nat.ceilDiv_eq_add_pred_div] at he
      rw [ih htail, ih htail]
      omega

lemma sieve_factors (u x : ℕ) (hu : u ≠ 0) : sieve u.primeFactorsList x = count u x := by
  simpa only [Nat.prod_primeFactorsList hu] using
    sieve_spec u.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h) x

lemma sieve_factors_mul (d u x : ℕ) (hd : d ≠ 0) (hu : u ≠ 0) :
    sieve (d.primeFactorsList ++ u.primeFactorsList) x = count (d*u) x := by
  rw [sieve_spec, List.prod_append, Nat.prod_primeFactorsList hd, Nat.prod_primeFactorsList hu]
  intro p hp
  rcases List.mem_append.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactorsList h

lemma count_mono (u : ℕ) {a b : ℕ} (hab : a ≤ b) : count u a ≤ count u b := by
  apply card_le_card
  exact filter_subset_filter _ (range_mono hab)

/-- For lo ≤ v ≤ hi, the left-hand side is maximized at hi and the right-hand side
is minimized at lo. Each Boolean test therefore certifies the whole interval. -/
def windows (ps qs : List ℕ) (d stop : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (stop < lo)
  | fuel + 1, lo =>
    if stop < lo then true else
      let hi := min stop (lo + lo / 32)
      decide (2 * sieve ps hi + 2 * sieve qs hi ≤ sieve qs (d*lo)) &&
        windows ps qs d stop fuel (hi+1)

lemma windows_spec (ps qs : List ℕ) (d u stop : ℕ)
    (hs : ∀ x, sieve ps x = count u x) (ht : ∀ x, sieve qs x = count (d*u) x)
    (fuel lo : ℕ) (h : windows ps qs d stop fuel lo = true) :
    ∀ v, lo ≤ v → v ≤ stop → 2 * count u v + 2 * count (d*u) v ≤ count (d*u) (d*v) := by
  induction fuel generalizing lo with
  | zero =>
    simp only [windows, decide_eq_true_eq] at h
    omega
  | succ fuel ih =>
    intro v hlo hstop
    have h₀ : ¬stop < lo := by omega
    simp only [windows, if_neg h₀, Bool.and_eq_true, decide_eq_true_eq] at h
    let hi := min stop (lo + lo/32)
    change _ ∧ windows ps qs d stop fuel (hi+1) = true at h
    by_cases hh : v ≤ hi
    · have h₁ := count_mono u hh
      have h₂ := count_mono (d*u) hh
      have h₃ := count_mono (d*u) (Nat.mul_le_mul_left d hlo)
      have he := h.1
      change 2 * sieve ps hi + 2 * sieve qs hi ≤ sieve qs (d*lo) at he
      rw [hs, ht, ht] at he
      omega
    · exact ih _ h.2 v (by omega) hstop

/-- The strict large-case complement provides an explicit upper bound on v. -/
def stopAt (u : ℕ) (ps : List ℕ) : ℕ :=
  (10 * 2 ^ ps.toFinset.card * u - 1) / sieve ps u

def testModulus (u : ℕ) : Bool :=
  let ps := u.primeFactorsList
  let stop := stopAt u ps
  if stop ≤ u then true else
    [5,8,10,12].all fun d =>
      windows ps (d.primeFactorsList ++ ps) d stop (stop+1) (u+1)

lemma modulus_spec (u : ℕ) (hu : 2 ≤ u) (h : testModulus u = true)
    (d v : ℕ) (hd : d ∈ ({5,8,10,12} : Finset ℕ)) (huv : u < v)
    (hsmall : v * u.totient < 10 * 2^u.primeFactors.card * u) :
    2 * count u v + 2 * count (d*u) v ≤ count (d*u) (d*v) := by
  have hu0 : u ≠ 0 := by omega
  have hφ : sieve u.primeFactorsList u = u.totient := sieve_factors u u hu0
  have hvstop : v ≤ stopAt u u.primeFactorsList := by
    unfold stopAt
    rw [hφ, Nat.le_div_iff_mul_le (Nat.totient_pos.mpr (by omega))]
    change v * u.totient ≤ 10 * 2^u.primeFactors.card * u - 1
    omega
  have hl : d ∈ [5,8,10,12] := by simpa using hd
  have hd0 : d ≠ 0 := by simp at hl; omega
  simp only [testModulus, if_neg (show ¬stopAt u u.primeFactorsList ≤ u by omega),
    List.all_eq_true] at h
  exact windows_spec _ _ d u _ (fun x => sieve_factors _ x hu0)
    (fun x => sieve_factors_mul d u x hd0 hu0) _ _ (h d hl) _ (by omega) hvstop


/-- Splitting by modulus keeps closed kernel reductions small. -/
def block (i : ℕ) : Bool := (List.range' (2 + 100*i) 100).all testModulus

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_0 : block 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_1 : block 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_2 : block 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_3 : block 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_4 : block 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_5 : block 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_6 : block 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_7 : block 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_8 : block 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_9 : block 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_10 : block 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_11 : block 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_12 : block 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_13 : block 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_14 : block 14 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_15 : block 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_16 : block 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_17 : block 17 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_18 : block 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_19 : block 19 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_20 : block 20 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_21 : block 21 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_22 : block 22 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_23 : block 23 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_24 : block 24 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_25 : block 25 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_26 : block 26 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_27 : block 27 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_28 : block 28 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma block_29 : block 29 = true := by decide +kernel

lemma blocks (i : ℕ) (hi : i < 30) : block i = true := by
  interval_cases i
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29

lemma finite_small (d u v : ℕ) (hd : d ∈ ({5,8,10,12} : Finset ℕ))
    (hu : 2 ≤ u) (hub : u ≤ 3000) (huv : u < v)
    (hsmall : v * u.totient < 10 * 2^u.primeFactors.card * u) :
    2 * count u v + 2 * count (d*u) v ≤ count (d*u) (d*v) := by
  let i := (u-2)/100
  have hi : i < 30 := by dsimp [i]; omega
  have hpass := blocks i hi
  have hmem : u ∈ List.range' (2 + 100*i) 100 := by
    rw [List.mem_range'_1]
    dsimp [i]
    omega
  exact modulus_spec u hu (List.all_eq_true.mp hpass u hmem) d v hd huv hsmall

end OMA.A067992.FiniteCert

theorem OMA.solution : OMA.R_oeis_a067992_R2_H2_R1.H1 := by
  intro d u v hd hu huv _
  by_cases hsize : 10 * 2 ^ u.primeFactors.card * u ≤ v * u.totient
  · exact OMA.A067992.large_case hd hu hsize
  · have hsmall := Nat.lt_of_not_ge hsize
    have hub := OMA.A067992.small_modulus huv hsmall (totient_lower_bound (by omega))
    exact OMA.A067992.FiniteCert.finite_small d u v hd hu hub.le huv hsmall

