import OMAReductions.R_oeis_a117339_R3_H2_R1

-- A117339 orbit bounds under relative separation. Credit: @fstyou.

-- oeis-a117339-scales
section

/-!
# Selecting subsequences for a finite list of divisor scales

At every finite prefix, a sequence of divisors can be classified relative
to a common scale using integer powers. This gives the subsequence
selection needed in the exact alignment argument for A117339.
-/

namespace A117339Scales

def PolynomiallyLarge (q scale : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, ∀ k : ℕ, scale k < q k ^ (m + 1)

/-- At least one of `n + 1` disjoint bands contains none of `n` entries. -/
theorem exists_empty_band (q threshold : ℕ → ℕ) (n : ℕ) (ordered : Monotone threshold) :
    ∃ m : Fin (n + 1), ∀ j < n, threshold m < q j → threshold ((m : ℕ) + 1) ≤ q j := by
  classical
  by_contra! noGap
  choose j hj past before using noGap
  let selected (m : Fin (n + 1)) : Fin n := ⟨j m, hj m⟩
  have injective : Function.Injective selected := by
    intro m t same
    have position : j m = j t := congrArg Fin.val same
    rcases lt_trichotomy m t with early | eq | late
    · have order : (m : ℕ) + 1 ≤ t := Nat.succ_le_of_lt early
      exact (((before m).trans_le (ordered order)).not_ge (position ▸ (past t).le)).elim
    · exact eq
    · have order : (t : ℕ) + 1 ≤ m := Nat.succ_le_of_lt late
      exact (((before t).trans_le (ordered order)).not_ge (position.symm ▸ (past m).le)).elim
  have impossible := Fintype.card_le_of_injective selected injective
  simp only [Fintype.card_fin] at impossible
  omega

theorem index_le_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) : k ≤ f k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self k)))

theorem PolynomiallyLarge.comp {q scale : ℕ → ℕ}
    (h : PolynomiallyLarge q scale) (f : ℕ → ℕ) :
    PolynomiallyLarge (q ∘ f) (scale ∘ f) := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, fun k => h (f k)⟩

end A117339Scales

end

-- oeis-a117339-word
section

/-!
# Coefficient bounds for finite A117339 comparison words

Divisor zero denotes a reset. For all other divisors the comparison step
is the original linear update. Integer matrices provide a positive
common denominator and explicit size bounds for the rational sums.
-/

namespace A117339Word

abbrev Integers := ℕ × ℕ
abbrev Rationals := ℚ × ℚ

def step (d : ℕ) (p : Rationals) : Rationals :=
  (p.2, if d = 0 then 0 else (p.1 + p.2) / (d : ℚ))

def integerStep (d : ℕ) (p : Integers) : Integers :=
  if d = 0 then (p.2, 0) else (d * p.2, p.1 + p.2)

def asRationals (p : Integers) (D : ℕ) : Rationals :=
  ((p.1 : ℚ) / (D : ℚ), (p.2 : ℚ) / (D : ℚ))

def denominator (word : List ℕ) : ℕ :=
  (word.map (max 1)).prod

def coefficientBound (word : List ℕ) : ℕ :=
  (word.map fun d => d + 1).prod

theorem denominator_pos (word : List ℕ) : 0 < denominator word := by
  induction word with
  | nil => decide
  | cons d w ih =>
    change 0 < max 1 d * denominator w
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)) ih

theorem denominator_le_bound (word : List ℕ) : denominator word ≤ coefficientBound word := by
  induction word with
  | nil => decide
  | cons d w ih =>
    change max 1 d * denominator w ≤ (d + 1) * coefficientBound w
    exact Nat.mul_le_mul (max_le (by omega) (by omega)) ih

private theorem step_fraction (d D : ℕ) (p : Integers) :
    step d (asRationals p D) = asRationals (integerStep d p) (max 1 d * D) := by
  by_cases h : d = 0
  · subst d
    simp [step, integerStep, asRationals]
  · have hmax : max 1 d = d := max_eq_right (by omega)
    have hq : (d : ℚ) ≠ 0 := by exact_mod_cast h
    simp only [step, h, if_false, hmax, asRationals, integerStep, Nat.cast_mul, Nat.cast_add]
    apply Prod.ext
    · exact (mul_div_mul_left _ _ hq).symm
    · rw [← add_div]
      by_cases hD : D = 0
      · simp [hD]
      · have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
        apply (eq_div_iff (mul_ne_zero hq hD')).mpr
        rw [← mul_assoc, div_mul_cancel₀ _ hq, div_mul_cancel₀ _ hD']

/-- Applying any finite word to a rational pair with a common denominator
multiplies that denominator by the product of its nonzero divisors. -/
theorem word_fraction (word : List ℕ) (p : Integers) (D : ℕ) :
    word.foldl (fun pair d => step d pair) (asRationals p D) =
      asRationals (word.foldl (fun pair d => integerStep d pair) p) (denominator word * D) := by
  induction word generalizing p D with
  | nil => simp [denominator]
  | cons d w ih =>
    simp only [List.foldl_cons, step_fraction, ih]
    change asRationals _ (denominator w * (max 1 d * D)) =
      asRationals _ (max 1 d * denominator w * D)
    rw [← Nat.mul_assoc, Nat.mul_comm (denominator w)]

private theorem integerStep_sum_le (d : ℕ) (p : Integers) :
    (integerStep d p).1 + (integerStep d p).2 ≤ (d + 1) * (p.1 + p.2) := by
  by_cases h : d = 0
  · subst d
    simp [integerStep]
  · simp only [integerStep, h, if_false, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.le_add_left _ _)) _

theorem integerWord_sum_le (word : List ℕ) (p : Integers) :
    let v := word.foldl (fun pair d => integerStep d pair) p
    v.1 + v.2 ≤ coefficientBound word * (p.1 + p.2) := by
  induction word generalizing p with
  | nil => simp [coefficientBound]
  | cons d w ih =>
    let v := w.foldl (fun pair d => integerStep d pair) (integerStep d p)
    change v.1 + v.2 ≤ (d + 1) * coefficientBound w * (p.1 + p.2)
    calc
      _ ≤ coefficientBound w * ((integerStep d p).1 + (integerStep d p).2) := ih _
      _ ≤ coefficientBound w * ((d + 1) * (p.1 + p.2)) :=
        Nat.mul_le_mul_left _ (integerStep_sum_le d p)
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (coefficientBound w)]

def sumCoefficient (word : List ℕ) : ℚ :=
  let p := word.foldl (fun p d => step d p) (1, 0)
  p.1 + p.2

/-- The coefficient of the starting carried term in a later sum has a
fraction representation with numerator and denominator at most the
product of one plus the retained divisors. -/
theorem sum_coefficient (word : List ℕ) :
    ∃ U V : ℕ, 0 < V ∧ sumCoefficient word = (U : ℚ) / (V : ℚ) ∧
      U ≤ coefficientBound word ∧ V ≤ coefficientBound word := by
  let v := word.foldl (fun pair d => integerStep d pair) (1, 0)
  let p := word.foldl (fun p d => step d p) ((1, 0) : Rationals)
  have initial : asRationals (1, 0) 1 = (1, 0) := by simp [asRationals]
  have hp : p = asRationals v (denominator word) := by
    simpa [initial] using word_fraction word (1, 0) 1
  refine ⟨v.1 + v.2, denominator word, denominator_pos word, ?_, ?_, denominator_le_bound word⟩
  · change p.1 + p.2 = _
    rw [hp]
    simp only [asRationals, Nat.cast_add, add_div]
  · simpa using integerWord_sum_le word (1, 0)

theorem coefficientBound_le_pow (word : List ℕ) (K : ℕ) (bounded : ∀ d ∈ word, d ≤ K) :
    coefficientBound word ≤ (K + 1) ^ word.length := by
  induction word with
  | nil => simp [coefficientBound]
  | cons d rest ih =>
    change (d + 1) * coefficientBound rest ≤ (K + 1) ^ (rest.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((K + 1) ^ rest.length)]
    exact Nat.mul_le_mul (Nat.succ_le_succ (bounded d (by simp)))
      (ih fun v hv => bounded v (List.mem_cons_of_mem _ hv))

/-- Clearing the ratio of two positive comparison sums costs at most the
product of the two coefficient bounds. -/
theorem clear_positive_sums (w z : List ℕ)
    (positiveW : 0 < sumCoefficient w) (positiveZ : 0 < sumCoefficient z) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (m : ℚ) * sumCoefficient w = (n : ℚ) * sumCoefficient z ∧
      m ≤ coefficientBound w * coefficientBound z ∧
      n ≤ coefficientBound w * coefficientBound z := by
  obtain ⟨uW, vW, hW, eqW, uWBound, vWBound⟩ := sum_coefficient w
  obtain ⟨uZ, vZ, hZ, eqZ, uZBound, vZBound⟩ := sum_coefficient z
  have hNuW : 0 < uW := by
    by_contra! h
    have zero : uW = 0 := by omega
    simp [eqW, zero] at positiveW
  have hNuZ : 0 < uZ := by
    by_contra! h
    have zero : uZ = 0 := by omega
    simp [eqZ, zero] at positiveZ
  have cancelW : (vW : ℚ) * sumCoefficient w = uW := by
    rw [mul_comm, eqW, div_mul_cancel₀ _ (by exact_mod_cast hW.ne')]
  have cancelZ : (vZ : ℚ) * sumCoefficient z = uZ := by
    rw [mul_comm, eqZ, div_mul_cancel₀ _ (by exact_mod_cast hZ.ne')]
  refine ⟨uZ * vW, uW * vZ, Nat.mul_pos hNuZ hW, Nat.mul_pos hNuW hZ, ?_,
    Nat.mul_comm uZ vW ▸ Nat.mul_le_mul vWBound uZBound, Nat.mul_le_mul uWBound vZBound⟩
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, cancelW, cancelZ, mul_comm]

open A117339Scales

end A117339Word

end

-- oeis-a117339-five-smooth
section

/-!
# Entry into a pair with a 5-smooth sum for A117339

This strengthens RoaringRagnar’s mod-six descent certificate for
`oeis-a117339.R2.H1` in the Left to Solve repository (commit `4ab98fc6de44`). A composite step with a largest prime
factor congruent to 1 modulo 6 divides by at least 7. A step with a largest prime factor
congruent to 5 modulo 6 divides by at least 11, once 5-smooth sums are excluded.
The two different lower bounds allow the new table to cover division by 7.
-/

namespace A117339FiveSmooth
open OMA.S_oeis_a117339

def weight (i j : Fin 6) : ℕ × ℕ :=
  ([(1, 2), (1310, 331), (1, 2), (1, 2), (1, 2), (1310, 331),
    (442, 1323), (330, 264), (263, 1020), (225, 1349), (263, 1610), (330, 444),
    (1, 2), (1336, 226), (1, 2), (1012, 1452), (1, 2), (1336, 668),
    (1, 2), (1437, 594), (1336, 1349), (1, 2), (1336, 1349), (1437, 594),
    (1, 2), (1336, 668), (1, 2), (1012, 1452), (1, 2), (1336, 226),
    (442, 1323), (330, 444), (263, 1610), (225, 1349), (263, 1020), (330, 264)] :
      List (ℕ × ℕ))[6 * i.val + j.val]!

def res (n : ℕ) : Fin 6 := ⟨n % 6, by omega⟩

def score (a b : ℕ) : ℕ :=
  let w := weight (res a) (res b)
  max (w.1 * a) (w.2 * b)

theorem limits : ∀ i j : Fin 6,
    let w := weight i j
    0 < w.1 ∧ 0 < w.2 ∧ w.1 ≤ 1610 ∧ w.2 ≤ 1610 := by decide

def fits (v w : ℕ × ℕ) (d : ℕ) : Prop :=
  10000 * w.1 ≤ 9997 * v.2 ∧ 10000 * w.2 * (v.1 + v.2) ≤ 9997 * d * v.1 * v.2

private instance (v w : ℕ × ℕ) (d : ℕ) : Decidable (fits v w d) := by
  unfold fits
  infer_instance

theorem table : ∀ i j t : Fin 6,
    let s := (i.val + j.val) % 6
    (s = t.val ∧ (t.val = 1 ∨ t.val = 5) → fits (weight i j) (weight j t) 1) ∧
    (s = t.val → fits (weight i j) (weight j t) 7) ∧
    ((s + t.val) % 6 = 0 → fits (weight i j) (weight j t) 11) := by decide

private lemma box {v w : ℕ × ℕ} {a b c d : ℕ}
    (hv₁ : 0 < v.1) (hv₂ : 0 < v.2) (hd : 0 < d)
    (hfit : fits v w d) (hc : d * c ≤ a + b) :
    10000 * max (w.1 * b) (w.2 * c) ≤ 9997 * max (v.1 * a) (v.2 * b) := by
  let m := max (v.1 * a) (v.2 * b)
  have h₁ : v.1 * a ≤ m := le_max_left _ _
  have h₂ : v.2 * b ≤ m := le_max_right _ _
  have hb : 10000 * (w.1 * b) ≤ 9997 * m := calc
    _ = (10000 * w.1) * b := by ring1
    _ ≤ (9997 * v.2) * b := Nat.mul_le_mul_right b hfit.1
    _ = 9997 * (v.2 * b) := by ring1
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
  have hscale : 0 < d * (v.1 * v.2) := Nat.mul_pos hd (Nat.mul_pos hv₁ hv₂)
  have hcp : d * (v.1 * v.2) * (10000 * (w.2 * c)) ≤
      d * (v.1 * v.2) * (9997 * m) := calc
    _ = 10000 * w.2 * (v.1 * v.2) * (d * c) := by ring1
    _ ≤ 10000 * w.2 * (v.1 * v.2) * (a + b) := Nat.mul_le_mul_left _ hc
    _ = 10000 * w.2 * (v.2 * (v.1 * a) + v.1 * (v.2 * b)) := by ring1
    _ ≤ 10000 * w.2 * (v.2 * m + v.1 * m) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
    _ = (10000 * w.2 * (v.1 + v.2)) * m := by ring1
    _ ≤ (9997 * d * v.1 * v.2) * m := Nat.mul_le_mul_right m hfit.2
    _ = _ := by ring1
  have hcb : 10000 * (w.2 * c) ≤ 9997 * m := Nat.le_of_mul_le_mul_left hcp hscale
  rcases le_total (w.1 * b) (w.2 * c) with h | h
  · simpa only [max_eq_right h] using hcb
  · simpa only [max_eq_left h] using hb

theorem primeRes (p : ℕ) (hp : p.Prime) (h : 5 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have nd2 : ¬ 2 ∣ p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  have nd3 : ¬ 3 ∣ p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  omega

theorem contraction {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (rough : ∃ p ∈ (a + b).primeFactorsList, 5 < p) :
    0 < reduceSum (a + b) ∧ 10000 * score b (reduceSum (a + b)) ≤ 9997 * score a b := by
  obtain ⟨p, hp, big⟩ := rough
  let n := a + b
  have hn : 5 < n := lt_of_lt_of_le big
    (Nat.le_of_dvd (by dsimp [n]; omega) (Nat.dvd_of_mem_primeFactorsList hp))
  let i := res a
  let j := res b
  have v := limits i j
  have sumres : (i.val + j.val) % 6 = n % 6 := (Nat.add_mod a b 6).symm
  by_cases prime : n.Prime
  · have eq : reduceSum (a + b) = n := if_pos prime
    rw [eq]
    exact ⟨by omega, box v.1 v.2.1 (by decide) ((table i j (res n)).1 ⟨sumres, primeRes n prime hn⟩)
      (by simp [n])⟩
  · have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
    let q := n.primeFactorsList.getLast ne
    have mem : q ∈ n.primeFactorsList := List.getLast_mem ne
    have pq := Nat.prime_of_mem_primeFactorsList mem
    have hle : p ≤ q := (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList n)).rel_getLast hp
    have qr := primeRes q pq (by omega)
    let c := n / q
    have hd := Nat.dvd_of_mem_primeFactorsList mem
    have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) pq.pos
    have exactProd : c * q = n := Nat.div_mul_cancel hd
    have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
      cases l <;> first | contradiction | rfl
    have eq : reduceSum (a + b) = c := by
      change (if n.Prime then n else n / n.primeFactorsList.getLastD 1) = n / n.primeFactorsList.getLast ne
      rw [if_neg prime, lastD _ ne]
    rw [eq]
    refine ⟨hc, ?_⟩
    have rem : (c % 6 * (q % 6)) % 6 = n % 6 := by rw [← Nat.mul_mod, exactProd]
    rcases qr with h | h
    · have qmin : 7 ≤ q := by omega
      have edge : (i.val + j.val) % 6 = (res c).val := by
        change (i.val + j.val) % 6 = c % 6
        rw [h] at rem
        omega
      apply box v.1 v.2.1 (by decide) ((table i j (res c)).2.1 edge)
      calc
        7 * c = c * 7 := Nat.mul_comm _ _
        _ ≤ c * q := Nat.mul_le_mul_left c qmin
        _ = a + b := exactProd
    · have qmin : 11 ≤ q := by omega
      have edge : ((i.val + j.val) % 6 + (res c).val) % 6 = 0 := by
        change ((i.val + j.val) % 6 + c % 6) % 6 = 0
        rw [h] at rem
        omega
      apply box v.1 v.2.1 (by decide) ((table i j (res c)).2.2 edge)
      calc
        11 * c = c * 11 := Nat.mul_comm _ _
        _ ≤ c * q := Nat.mul_le_mul_left c qmin
        _ = a + b := exactProd

theorem shift (a b i n : ℕ) :
    term (term a b i) (term a b (i + 1)) n = term a b (i + n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_ + _) = reduceSum (_ + _)
    rw [h₀, h₁]
    simp [Nat.add_assoc]

theorem score_le (a b : ℕ) : score a b ≤ 1610 * max a b := by
  have h := limits (res a) (res b)
  exact max_le (Nat.mul_le_mul h.2.2.1 (le_max_left _ _))
    (Nat.mul_le_mul h.2.2.2 (le_max_right _ _))

theorem score_ge (a b : ℕ) : max a b ≤ score a b := by
  let w := weight (res a) (res b)
  have hl := limits (res a) (res b)
  change max a b ≤ max (w.1 * a) (w.2 * b)
  exact max_le_max
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (Nat.succ_le_of_lt hl.1))
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt hl.2.1))

end A117339FiveSmooth

end

-- oeis-a117339-divisor-spacing
section

/-!
# Spacing of large common divisors in the A117339 recurrence

If two terms of a positive coprime orbit share a large divisor, some division
between them must be large relative to that divisor and the length of the gap.
-/

namespace A117339Spacing
open OMA.S_oeis_a117339

/-- The divisor actually used in an update, with 1 for a prime sum. -/
def stepDivisor (s : ℕ) : ℕ :=
  if s.Prime then 1 else s.primeFactorsList.getLastD 1

theorem divisor_spec {s : ℕ} (hs : 2 ≤ s) :
    0 < stepDivisor s ∧ stepDivisor s * reduceSum s = s := by
  by_cases hp : s.Prime
  · simp [stepDivisor, reduceSum, hp]
  have hne := (Nat.primeFactorsList_ne_nil s).mpr (by omega)
  have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
    cases l <;> first | contradiction | rfl
  rw [stepDivisor, reduceSum, if_neg hp, if_neg hp, lastD _ hne]
  have hm := List.getLast_mem hne
  exact ⟨(Nat.prime_of_mem_primeFactorsList hm).pos,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactorsList hm)⟩

theorem positive_term (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < term a b i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more i h₀ h₁ =>
    have h := (divisor_spec (by omega : 2 ≤ term a b i + term a b (i + 1))).2
    change 0 < reduceSum (term a b i + term a b (i + 1))
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at h
    omega

private lemma coprime_pair (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (term a b i).Coprime (term a b (i + 1)) := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    let x := term a b i
    let y := term a b (i + 1)
    have h := (divisor_spec (s := x + y) (by
      have hx := positive_term a b i ha hb
      have hy := positive_term a b (i + 1) ha hb
      dsimp [x, y]
      omega)).2
    have hy : y.Coprime (x + y) := Nat.coprime_add_self_right.mpr ih.symm
    change y.Coprime (reduceSum (x + y))
    exact Nat.Coprime.coprime_dvd_right ⟨stepDivisor (x + y), by rw [Nat.mul_comm]; exact h.symm⟩ hy

private lemma pair_coefficients (t d : ℕ → ℕ) (Q n : ℕ) (hQ : 2 ≤ Q)
    (step : ∀ i, d i * t (i + 2) = t i + t (i + 1))
    (bound : ∀ i < n, 0 < d i ∧ d i ≤ Q) :
    ∃ D A B C E : ℕ, A + B ≤ Q ^ n ∧ C + E ≤ Q ^ n ∧ 0 < E ∧
      D * t n = A * t 0 + B * t 1 ∧ D * t (n + 1) = C * t 0 + E * t 1 := by
  induction n with
  | zero => exact ⟨1, 1, 0, 0, 1, by simp, by simp, by decide, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨D, A, B, C, E, hab, hce, he, hu, hv⟩ := ih fun i hi => bound i (by omega)
    obtain ⟨hd, hdq⟩ := bound n (by omega)
    refine ⟨d n * D, d n * C, d n * E, A + C, B + E, ?_, ?_, by omega, ?_, ?_⟩
    · rw [← Nat.mul_add, pow_succ, Nat.mul_comm (Q ^ n) Q]
      exact Nat.mul_le_mul hdq hce
    · have hmul := Nat.mul_le_mul_right (Q ^ n) hQ
      rw [pow_succ, Nat.mul_comm (Q ^ n) Q]
      omega
    · calc
        (d n * D) * t (n + 1) = d n * (D * t (n + 1)) := by rw [Nat.mul_assoc]
        _ = d n * C * t 0 + d n * E * t 1 := by rw [hv]; ring1
    · calc
        (d n * D) * t (n + 2) = D * (d n * t (n + 2)) := by ac_rfl
        _ = (A + C) * t 0 + (B + E) * t 1 := by
          rw [step n, Nat.mul_add, hu, hv]
          ring1

/-- If terms at distance `n + 1` share `v`, then `v ≤ Q ^ n` when each
intervening divisor is at most `Q` and the seed pair is coprime. -/
theorem common_divisor_bound (a b i n Q v : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hQ : 2 ≤ Q)
    (bound : ∀ j < n, stepDivisor (term a b (i + j) + term a b (i + j + 1)) ≤ Q)
    (hx : v ∣ term a b i) (hy : v ∣ term a b (i + n + 1)) :
    v ≤ Q ^ n := by
  let t (j : ℕ) := term a b (i + j)
  let d (j : ℕ) := stepDivisor (t j + t (j + 1))
  have exact_update (j : ℕ) : 0 < d j ∧ d j * t (j + 2) = t j + t (j + 1) := by
    have h₀ := positive_term a b (i + j) ha hb
    have h₁ := positive_term a b (i + j + 1) ha hb
    have h := divisor_spec (s := t j + t (j + 1)) (by dsimp [t]; rw [← Nat.add_assoc]; omega)
    have hterm : t (j + 2) = reduceSum (t j + t (j + 1)) := by
      simp only [t, ← Nat.add_assoc]
      rfl
    rw [hterm]
    exact h
  obtain ⟨D, _, _, C, E, _, heq, he, _, hlast⟩ := pair_coefficients t d Q n hQ
    (fun j => (exact_update j).2) (fun j hj => ⟨(exact_update j).1, by
      simpa only [d, t, ← Nat.add_assoc] using bound j hj⟩)
  have cop : v.Coprime (t 1) := Nat.Coprime.coprime_dvd_left hx (coprime_pair a b i ha hb hc)
  have hx' : v ∣ C * t 0 := dvd_mul_of_dvd_right hx C
  have hy' : v ∣ D * t (n + 1) := dvd_mul_of_dvd_right (by simpa only [t, ← Nat.add_assoc] using hy) D
  rw [hlast] at hy'
  have hE := cop.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right hx').mpr hy')
  exact (Nat.le_of_dvd he hE).trans (by omega)

end A117339Spacing

end

-- oeis-a117339-bounded-divisors
section

/-!
# Bounded divisors and eventual periodicity for A117339

A sufficiently high block with bounded divisors has at most three sums
whose prime factors are at most five. Four would force two outputs to
share a prime power larger than the intervening recurrence permits.
The remaining updates contract the weighted height.
-/

namespace A117339Bounded
open OMA.S_oeis_a117339 A117339FiveSmooth A117339Spacing

private def smooth (s : ℕ) : Prop := ∀ p ∈ s.primeFactorsList, p ≤ 5

private instance (s : ℕ) : Decidable (smooth s) := by
  unfold smooth
  infer_instance

private def count (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  ((Finset.range n).filter P).card

private lemma list_decompose (xs : List ℕ) (h : ∀ p ∈ xs, p = 2 ∨ p = 3 ∨ p = 5) :
    ∃ i j k : ℕ, xs.prod = 2 ^ i * 3 ^ j * 5 ^ k := by
  induction xs with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | cons p xs ih =>
    obtain ⟨i, j, k, hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h p List.mem_cons_self with rfl | rfl | rfl
    · exact ⟨i + 1, j, k, by rw [List.prod_cons, hs, pow_succ]; ac_rfl⟩
    · exact ⟨i, j + 1, k, by rw [List.prod_cons, hs, pow_succ]; ac_rfl⟩
    · exact ⟨i, j, k + 1, by rw [List.prod_cons, hs, pow_succ]; ac_rfl⟩

private def primeAt (p : Fin 3) : ℕ := if p = 0 then 2 else if p = 1 then 3 else 5

private lemma prime_power (s z R : ℕ) (hs0 : s ≠ 0) (hs : smooth s) (hz : 0 < z) (hdiv : z ∣ s)
    (hlarge : R ^ 3 < z) : ∃ p : Fin 3, ∃ e, R < primeAt p ^ e ∧ primeAt p ^ e ∣ z := by
  have hf (p : ℕ) (hp : p ∈ z.primeFactorsList) : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    have hh := hs p ((Nat.mem_primeFactorsList hs0).mpr
      ⟨hpr, (Nat.dvd_of_mem_primeFactorsList hp).trans hdiv⟩)
    have h₂ := hpr.two_le
    have h₄ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hpr)
    omega
  obtain ⟨i, j, k, he⟩ := list_decompose z.primeFactorsList hf
  rw [Nat.prod_primeFactorsList hz.ne'] at he
  by_cases h₂ : R < 2 ^ i
  · exact ⟨0, i, by simpa [primeAt] using h₂, (by
      rw [he]
      simp [primeAt, Nat.mul_assoc])⟩
  by_cases h₃ : R < 3 ^ j
  · refine ⟨1, j, by simpa [primeAt] using h₃, ?_⟩
    rw [he]
    simpa [primeAt] using Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left (3 ^ j) (2 ^ i)) (5 ^ k)
  by_cases h₅ : R < 5 ^ k
  · exact ⟨2, k, by simpa [primeAt] using h₅, by rw [he]; simp [primeAt]⟩
  exfalso
  apply (not_le_of_gt hlarge)
  rw [he, pow_succ, pow_succ, pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

private lemma divisor_small (s : ℕ) (h₂ : 2 ≤ s) (hs : smooth s) : stepDivisor s ≤ 5 := by
  by_cases hp : s.Prime
  · simp [stepDivisor, hp]
  have hne := (Nat.primeFactorsList_ne_nil s).mpr (by omega)
  have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
    cases l <;> first | contradiction | rfl
  rw [stepDivisor, if_neg hp, lastD _ hne]
  exact hs _ (List.getLast_mem hne)

def height (a b i : ℕ) : ℕ := score (term a b i) (term a b (i + 1))

private lemma smooth_output_power (a b i R : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : smooth (term a b i + term a b (i + 1))) (hH : 8050 * R ^ 3 < height a b i) :
    ∃ p : Fin 3, ∃ e, R < primeAt p ^ e ∧ primeAt p ^ e ∣ term a b (i + 2) := by
  let x := term a b i
  let y := term a b (i + 1)
  let z := term a b (i + 2)
  let s := x + y
  have hs : 2 ≤ s := by
    have hx : 0 < x := positive_term a b i ha hb
    have hy : 0 < y := positive_term a b (i + 1) ha hb
    dsimp [s]
    omega
  have he : stepDivisor s * z = s := (divisor_spec hs).2
  have hsz : s ≤ 5 * z := he ▸ Nat.mul_le_mul_right z (divisor_small s hs h)
  have hz : R ^ 3 < z := by
    change 8050 * R ^ 3 < score x y at hH
    have hh := (score_le x y).trans (Nat.mul_le_mul_left 1610 (max_le (by dsimp [s]; omega) (by dsimp [s]; omega) : max x y ≤ s))
    omega
  exact prime_power s z R (by omega) h (positive_term a b (i + 2) ha hb)
    ⟨stepDivisor s, by rw [Nat.mul_comm]; exact he.symm⟩ hz

private lemma high_block_sparse (a b start Q L : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hQ : 2 ≤ Q)
    (divisors : ∀ i < L, stepDivisor (term a b (start + i) + term a b (start + i + 1)) ≤ Q)
    (high : ∀ i < L, 8050 * (Q ^ L) ^ 3 < height a b (start + i)) :
    count (fun i => smooth (term a b (start + i) + term a b (start + i + 1))) L ≤ 3 := by
  classical
  let S (i : ℕ) := smooth (term a b (start + i) + term a b (start + i + 1))
  let T := (Finset.range L).filter S
  have input (i : T) : (i : ℕ) < L ∧ S i := by
    simpa only [T, Finset.mem_filter, Finset.mem_range] using i.property
  have data (i : T) : ∃ p : Fin 3, ∃ e, Q ^ L < primeAt p ^ e ∧
      primeAt p ^ e ∣ term a b (start + (i : ℕ) + 2) :=
    smooth_output_power a b _ _ ha hb (input i).2 (high _ (input i).1)
  let color (i : T) := Classical.choose (data i)
  have clash {i j : T} (hij : (i : ℕ) < (j : ℕ)) (hcij : color i = color j) : False := by
    obtain ⟨ei, hi, hdi⟩ := Classical.choose_spec (data i)
    obtain ⟨ej, hj, hdj⟩ := Classical.choose_spec (data j)
    change Q ^ L < primeAt (color j) ^ ej at hj
    change primeAt (color j) ^ ej ∣ term a b (start + (j : ℕ) + 2) at hdj
    rw [← hcij] at hj hdj
    let v := primeAt (color i) ^ min ei ej
    have hvi : v ∣ term a b (start + (i : ℕ) + 2) := (pow_dvd_pow _ (min_le_left _ _)).trans hdi
    have hvj : v ∣ term a b (start + (j : ℕ) + 2) := (pow_dvd_pow _ (min_le_right _ _)).trans hdj
    have hv : Q ^ L < v := by
      rcases le_total ei ej with h | h
      · simpa [v, min_eq_left h] using hi
      · simpa [v, min_eq_right h] using hj
    let n := (j : ℕ) - (i : ℕ) - 1
    have hlast : start + (i : ℕ) + 2 + n + 1 = start + (j : ℕ) + 2 := by dsimp [n]; omega
    have hn : n ≤ L := by have := (input j).1; dsimp [n]; omega
    have hstep (m : ℕ) (hm : m < n) :
        stepDivisor (term a b (start + (i : ℕ) + 2 + m) +
            term a b (start + (i : ℕ) + 2 + m + 1)) ≤ Q := by
      have hpos : (i : ℕ) + 2 + m < L := by have := (input j).1; dsimp [n] at hm; omega
      simpa only [Nat.add_assoc] using divisors ((i : ℕ) + 2 + m) hpos
    have hvQ := common_divisor_bound a b (start + (i : ℕ) + 2) n Q v ha hb hc hQ hstep hvi (hlast.symm ▸ hvj)
    exact hv.not_ge (hvQ.trans (Nat.pow_le_pow_right (by omega) hn))
  have inj : Function.Injective color := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne (Subtype.val_injective.ne hn) with h | h
    · exact clash h he
    · exact clash h he.symm
  have hcard := Fintype.card_le_of_injective color inj
  change T.card ≤ 3
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

/-- In a block whose update divisors are at most `Q`, at most three sums
can be 5-smooth if every height exceeds the spacing threshold. -/
theorem high_block_smooth_count (a b start Q L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hQ : 2 ≤ Q)
    (divisors : ∀ i < L, stepDivisor (term a b (start + i) + term a b (start + i + 1)) ≤ Q)
    (high : ∀ i < L, 8050 * (Q ^ L) ^ 3 < height a b (start + i)) :
    ((Finset.range L).filter fun i => ∀ p ∈
      (term a b (start + i) + term a b (start + i + 1)).primeFactorsList, p ≤ 5).card ≤ 3 := by
  exact high_block_sparse a b start Q L ha hb hc hQ divisors high

def EventuallyPeriodic (a b : ℕ) : Prop :=
  ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term a b (n + d) = term a b n

private lemma periodic_of_pair (a b i j : ℕ) (hij : i < j)
    (h : (term a b i, term a b (i + 1)) = (term a b j, term a b (j + 1))) : EventuallyPeriodic a b := by
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : i + k + (j - i) = j + k := by omega
  have h₀ : term a b i = term a b j := congrArg Prod.fst h
  have h₁ : term a b (i + 1) = term a b (j + 1) := congrArg Prod.snd h
  rw [he, ← shift a b j k, ← shift a b i k, h₀, h₁]

theorem eventually_high (a b B : ℕ) (hn : ¬ EventuallyPeriodic a b) :
    ∃ N, ∀ i ≥ N, B < height a b i := by
  by_contra absent
  have lows (j : ℕ) : ∃ i ≥ j, height a b i ≤ B := by
    by_contra h
    apply absent
    exact ⟨j, fun i hi => lt_of_not_ge (fun hB => h ⟨i, hi, hB⟩)⟩
  let pick (j : ℕ) := Classical.choose (lows j)
  have hp (j : ℕ) : j ≤ pick j ∧ height a b (pick j) ≤ B := Classical.choose_spec (lows j)
  let idx : ℕ → ℕ := fun k => Nat.rec (pick 0) (fun _ u => pick (u + 1)) k
  have hlt (k : ℕ) : idx k < idx (k + 1) := (hp (idx k + 1)).1
  have hi : StrictMono idx := strictMono_nat_of_lt_succ hlt
  have hB (k : ℕ) : height a b (idx k) ≤ B := by
    cases k with
    | zero => exact (hp 0).2
    | succ k => exact (hp (idx k + 1)).2
  let boundedPair (k : ℕ) : Fin (B + 1) × Fin (B + 1) :=
    let x := term a b (idx k)
    let y := term a b (idx k + 1)
    have hxy : max x y ≤ B := (score_ge x y).trans (hB k)
    (⟨x, by have := (le_max_left x y).trans hxy; omega⟩,
      ⟨y, by have := (le_max_right x y).trans hxy; omega⟩)
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite boundedPair
  have eq : (term a b (idx m), term a b (idx m + 1)) = (term a b (idx n), term a b (idx n + 1)) :=
    congrArg (fun p : Fin (B + 1) × Fin (B + 1) => (p.1.val, p.2.val)) he
  exact hn (by
    rcases lt_or_gt_of_ne hne with h | h
    · exact periodic_of_pair a b _ _ (hi h) eq
    · exact periodic_of_pair a b _ _ (hi h) eq.symm)

lemma maximum_index (f : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    ∃ j < n, ∀ i < n, f i ≤ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · refine ⟨0, by omega, ?_⟩
      intro i hi
      have h : i = 0 := by omega
      simp [h]
    obtain ⟨j, hj, h⟩ := ih (by omega)
    rcases le_total (f n) (f j) with hn | hn
    · exact ⟨j, by omega, fun i hi => by
        by_cases hi' : i = n
        · simpa [hi'] using hn
        · exact h i (by omega)⟩
    · exact ⟨n, by omega, fun i hi => by
        by_cases hi' : i = n
        · simp [hi']
        · exact (h i (by omega)).trans hn⟩

end A117339Bounded

end

-- oeis-a117339-window-extraction
section

/-!
# Future-minimum windows for A117339

A nonperiodic positive orbit has arbitrarily high tail minima. Looking
forward from those minima gives scale bounds that are uniform in the
window index. A diagonal selection fixes the finite labels at every
offset and makes each divisor either eventually constant or divergent.
-/

namespace A117339Windows

open OMA.S_oeis_a117339 A117339Bounded A117339FiveSmooth A117339Spacing

def orbitSum (a b i : ℕ) : ℕ := term a b i + term a b (i + 1)

def orbitDivisor (a b i : ℕ) : ℕ := stepDivisor (orbitSum a b i)

def OrbitSmooth (a b i : ℕ) : Prop := ∀ p ∈ (orbitSum a b i).primeFactorsList, p ≤ 5

instance (a b i : ℕ) : Decidable (OrbitSmooth a b i) := by
  unfold OrbitSmooth
  infer_instance

def orbitLabel (a b i : ℕ) : (Fin 6 × Fin 6) × Bool :=
  ((res (term a b i), res (term a b (i + 1))), decide (OrbitSmooth a b i))

/-- The actual update equation, including the case of a prime sum. -/
theorem divisor_and_update (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < orbitDivisor a b i ∧ orbitDivisor a b i * term a b (i + 2) = orbitSum a b i := by
  have hx := positive_term a b i ha hb
  have hy := positive_term a b (i + 1) ha hb
  have hs : 2 ≤ orbitSum a b i := by unfold orbitSum; omega
  exact divisor_spec hs

theorem height_le_sum_mul (a b i : ℕ) : height a b i ≤ 1610 * orbitSum a b i := by
  apply (score_le _ _).trans
  apply Nat.mul_le_mul_left
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem sum_le_height_mul (a b i : ℕ) : orbitSum a b i ≤ 2 * height a b i := by
  have h := score_ge (term a b i) (term a b (i + 1))
  have h₀ := (le_max_left _ _).trans h
  have h₁ := (le_max_right _ _).trans h
  unfold orbitSum height
  omega

private theorem height_step_upper (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) :
    height a b (i + 1) ≤ 3220 * height a b i := by
  obtain ⟨hp, he⟩ := divisor_and_update a b i ha hb
  have hz : term a b (i + 2) ≤ orbitSum a b i := by
    rw [← he]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (term a b (i + 2)) (Nat.succ_le_of_lt hp)
  have hy : term a b (i + 1) ≤ orbitSum a b i := Nat.le_add_left ..
  calc
    _ ≤ 1610 * max (term a b (i + 1)) (term a b (i + 2)) := score_le _ _
    _ ≤ 1610 * orbitSum a b i := Nat.mul_le_mul_left _ (max_le hy hz)
    _ ≤ 3220 * height a b i := by
      have h := Nat.mul_le_mul_left 1610 (sum_le_height_mul a b i)
      rwa [← Nat.mul_assoc] at h

/-- The factor (3220^j) bounds growth across any (j) consecutive steps. -/
theorem height_offset_upper (a b i j : ℕ) (ha : 0 < a) (hb : 0 < b) :
    height a b (i + j) ≤ 3220 ^ j * height a b i := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ 3220 * height a b (i + j) := height_step_upper a b (i + j) ha hb
      _ ≤ 3220 * (3220 ^ j * height a b i) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Some index in every tail realizes the smallest height in that tail. -/
theorem exists_future_minimum (H : ℕ → ℕ) (N : ℕ) :
    ∃ i ≥ N, ∀ j, H i ≤ H (i + j) := by
  classical
  have h : ∃ x, ∃ i ≥ N, H i = x := ⟨H N, N, le_rfl, rfl⟩
  let m := Nat.find h
  obtain ⟨i, hi, he⟩ := Nat.find_spec h
  refine ⟨i, hi, fun j => ?_⟩
  have hj : N ≤ i + j := hi.trans (Nat.le_add_right ..)
  simpa only [he] using (Nat.find_min' h ⟨i + j, hj, rfl⟩)

/-- A sequence escapes to infinity if every fixed threshold is eventually exceeded. -/
def Escapes (f : ℕ → ℕ) : Prop := ∀ B, ∃ K, ∀ k ≥ K, B < f k

/-- Eventual equality to a fixed label or divisor. -/
def Stable {α : Type*} (f : ℕ → α) : Prop := ∃ c K, ∀ k ≥ K, f k = c

/-- The scale of a window is its initial height. -/
structure FutureWindows (a b : ℕ) (start : ℕ → ℕ) : Prop where
  increasing : StrictMono start
  minimum : ∀ k j, height a b (start k) ≤ height a b (start k + j)
  divergent : Escapes (fun k => height a b (start k))

theorem exists_future_windows (a b : ℕ) (hn : ¬ EventuallyPeriodic a b) :
    ∃ start, FutureWindows a b start := by
  have cofinal (N : ℕ) : ∃ n > N, ∀ j, height a b n ≤ height a b (n + j) := by
    obtain ⟨n, hn, hs⟩ := exists_future_minimum (height a b) (N + 1)
    exact ⟨n, hn, hs⟩
  obtain ⟨start, mono, hmin⟩ := Nat.exists_strictMono_subsequence cofinal
  refine ⟨start, mono, hmin, fun B => ?_⟩
  obtain ⟨N, high⟩ := eventually_high a b B hn
  exact ⟨N, fun k hk => high _ (hk.trans (A117339Scales.index_le_of_strictMono mono k))⟩

/-- The relative bounds on each fixed offset in a future-minimum window. -/
theorem FutureWindows.bounds {a b : ℕ} {start : ℕ → ℕ} (w : FutureWindows a b start)
    (ha : 0 < a) (hb : 0 < b) (k j : ℕ) :
    height a b (start k) ≤ 1610 * orbitSum a b (start k + j) ∧
      orbitSum a b (start k + j) ≤ (2 * 3220 ^ j) * height a b (start k) := by
  refine ⟨(w.minimum k j).trans (height_le_sum_mul ..), ?_⟩
  rw [Nat.mul_assoc]
  exact (sum_le_height_mul ..).trans (Nat.mul_le_mul_left _ (height_offset_upper a b (start k) j ha hb))

/-- Every sufficiently late index of `g` belongs to each prescribed tail of `f`. -/
def TailContained (g f : ℕ → ℕ) : Prop := ∀ K, ∃ L, ∀ k ≥ L, ∃ m ≥ K, g k = f m

theorem Stable.of_tailContained {α : Type*} {s : ℕ → α} {g f : ℕ → ℕ}
    (h : Stable (s ∘ f)) (hgf : TailContained g f) : Stable (s ∘ g) := by
  obtain ⟨c, K, hc⟩ := h
  obtain ⟨L, hL⟩ := hgf K
  refine ⟨c, L, fun k hk => ?_⟩
  obtain ⟨m, hm, he⟩ := hL k hk
  change s (g k) = c
  rw [he]
  exact hc m hm

theorem Escapes.of_tailContained {s g f : ℕ → ℕ}
    (h : Escapes (s ∘ f)) (hgf : TailContained g f) : Escapes (s ∘ g) := by
  intro B
  obtain ⟨K, hc⟩ := h B
  obtain ⟨L, hL⟩ := hgf K
  refine ⟨L, fun k hk => ?_⟩
  obtain ⟨m, hm, he⟩ := hL k hk
  change B < s (g k)
  rw [he]
  exact hc m hm

private theorem subseq_tailContained (f g : ℕ → ℕ) (hg : StrictMono g) :
    TailContained (f ∘ g) f :=
  fun K => ⟨K, fun k hk => ⟨g k, hk.trans (A117339Scales.index_le_of_strictMono hg k), rfl⟩⟩

/-- Countably many conditions can be imposed whenever each can be imposed
by a further subsequence and inherited from the tails of that subsequence. -/
theorem exists_diagonal_of_strict (P : ℕ → (ℕ → ℕ) → Prop)
    (inherit : ∀ j f g, P j f → TailContained g f → P j g)
    (refineStep : ∀ (j : ℕ) (f : ℕ → ℕ), StrictMono f →
      ∃ g : ℕ → ℕ, StrictMono g ∧ P j (f ∘ g)) :
    ∃ d, StrictMono d ∧ ∀ j, P j d := by
  classical
  choose next nextMono nextP using refineStep
  let states : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ (fun j f =>
      ⟨f.val ∘ next j f.val f.property, f.property.comp (nextMono j f.val f.property)⟩)
  let basis (j : ℕ) := (states j).val
  have hmono (j : ℕ) : StrictMono (basis j) := (states j).property
  have hstep (j k : ℕ) : basis (j + 1) k = basis j (next j (basis j) (hmono j) k) := rfl
  let d (k : ℕ) := basis (k + 1) k
  have dmono : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro k
    change basis (k + 1) k < basis (k + 2) (k + 1)
    rw [show k + 2 = (k + 1) + 1 by rfl, hstep]
    exact hmono (k + 1) ((Nat.lt_succ_self k).trans_le
      (A117339Scales.index_le_of_strictMono (nextMono (k + 1) (basis (k + 1)) (hmono (k + 1))) (k + 1)))
  have factor (j n : ℕ) (hjn : j ≤ n) (i : ℕ) :
      ∃ ℓ ≥ i, basis n i = basis j ℓ := by
    induction n, hjn using Nat.le_induction generalizing i with
    | base => exact ⟨i, le_rfl, rfl⟩
    | succ n hjn ih =>
      let q := next n (basis n) (hmono n) i
      obtain ⟨ℓ, hℓ, he⟩ := ih q
      exact ⟨ℓ, (A117339Scales.index_le_of_strictMono (nextMono n (basis n) (hmono n)) i).trans hℓ,
        (hstep n i).trans he⟩
  refine ⟨d, dmono, fun j => inherit j (basis (j + 1)) d (nextP j (basis j) (hmono j)) ?_⟩
  intro K
  refine ⟨max j K, fun k hk => ?_⟩
  obtain ⟨ℓ, hℓ, he⟩ := factor (j + 1) (k + 1)
    (Nat.succ_le_succ ((le_max_left ..).trans hk)) k
  exact ⟨ℓ, ((le_max_right ..).trans hk).trans hℓ, he⟩

theorem exists_diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (inherit : ∀ j f g, P j f → TailContained g f → P j g)
    (refineStep : ∀ (j : ℕ) (f : ℕ → ℕ), ∃ g : ℕ → ℕ, StrictMono g ∧ P j (f ∘ g)) :
    ∃ d, StrictMono d ∧ ∀ j, P j d :=
  exists_diagonal_of_strict P inherit (fun j f _ => refineStep j f)

private theorem finite_label_subseq {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ g, StrictMono g ∧ Stable (f ∘ g) := by
  classical
  obtain ⟨c, hinf⟩ := Finite.exists_infinite_fiber f
  have cofinal (N : ℕ) : ∃ n > N, f n = c := by
    by_contra h
    let fiber := ↥(f ⁻¹' {c})
    let _ : Infinite fiber := hinf
    let toFin (n : fiber) : Fin (N + 1) := ⟨n.val, by
      by_contra hn
      apply h
      exact ⟨n.val, by omega, n.property⟩⟩
    let _ : Finite fiber := Finite.of_injective toFin (fun x y he => Subtype.ext (congrArg Fin.val he))
    exact not_finite fiber
  obtain ⟨g, mono, hg⟩ := Nat.exists_strictMono_subsequence cofinal
  exact ⟨g, mono, c, 0, fun k _ => hg k⟩

/-- A finite prefix admits a separated cut with a fixed band and a fixed
mask on a subsequence. Thresholds may depend on the sample. -/
theorem exists_separated_prefix_cut (q threshold : ℕ → ℕ → ℕ) (n : ℕ)
    (ordered : ∀ k, Monotone (threshold k)) :
    ∃ (m : Fin (n + 1)) (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧
      (∀ h, n ≤ h → cut h = false) ∧
      ∀ k h, h < n →
        (cut h = true → threshold (f k) ((m : ℕ) + 1) ≤ q (f k) h) ∧
        (cut h = false → q (f k) h ≤ threshold (f k) m) := by
  classical
  choose band gap using fun k => A117339Scales.exists_empty_band (q k) (threshold k) n (ordered k)
  let label (k : ℕ) : Fin (n + 1) × (Fin n → Bool) :=
    (band k, fun j => decide (threshold k (band k) < q k j))
  obtain ⟨g, mono, ⟨m, mask⟩, start, stable⟩ := finite_label_subseq label
  let f (k : ℕ) := g (start + k)
  let cut (h : ℕ) : Bool := if hn : h < n then mask ⟨h, hn⟩ else false
  refine ⟨m, f, cut, fun _ _ lt => mono (Nat.add_lt_add_left lt start),
    fun h hi => dif_neg (not_lt_of_ge hi), ?_⟩
  intro k h hi
  have fixed : label (f k) = (m, mask) := stable _ (Nat.le_add_right ..)
  have bandEq : band (f k) = m := congrArg Prod.fst fixed
  have cutEq : cut h = decide (threshold (f k) m < q (f k) h) := by
    have value := congrFun (congrArg Prod.snd fixed) ⟨h, hi⟩
    simpa only [label, bandEq, cut, dif_pos hi] using value.symm
  constructor
  · intro dropped
    have large := of_decide_eq_true (cutEq.symm.trans dropped)
    simpa only [bandEq] using gap (f k) h hi (bandEq.symm ▸ large)
  · intro kept
    exact Nat.le_of_not_gt (of_decide_eq_false (cutEq.symm.trans kept))

theorem nat_divisor_subseq (f : ℕ → ℕ) :
    ∃ g, StrictMono g ∧ (Stable (f ∘ g) ∨ Escapes (f ∘ g)) := by
  classical
  by_cases h : ∃ c, ∀ N, ∃ n > N, f n = c
  · obtain ⟨c, hc⟩ := h
    obtain ⟨g, mono, hg⟩ := Nat.exists_strictMono_subsequence hc
    exact ⟨g, mono, Or.inl ⟨c, 0, fun k _ => hg k⟩⟩
  · have rare (c : ℕ) : ∃ N, ∀ n ≥ N, f n ≠ c := by
      push Not at h
      obtain ⟨N, hN⟩ := h c
      exact ⟨N + 1, fun n hn => hN n hn⟩
    refine ⟨id, strictMono_id, Or.inr fun B => ?_⟩
    change ∃ K, ∀ k ≥ K, B < f k
    induction B with
    | zero =>
      obtain ⟨N, hN⟩ := rare 0
      exact ⟨N, fun k hk => Nat.pos_of_ne_zero (hN k hk)⟩
    | succ B ih =>
      obtain ⟨N, hN⟩ := rare (B + 1)
      obtain ⟨K, hK⟩ := ih
      exact ⟨max K N, fun k hk => lt_of_le_of_ne
        (hK k ((le_max_left ..).trans hk))
        (Ne.symm (hN k ((le_max_right ..).trans hk)))⟩

theorem FutureWindows.subseq {a b : ℕ} {start g : ℕ → ℕ}
    (w : FutureWindows a b start) (hg : StrictMono g) :
    FutureWindows a b (start ∘ g) := by
  exact ⟨w.increasing.comp hg, fun k => w.minimum (g k),
    Escapes.of_tailContained (s := height a b ∘ start) (f := id) w.divergent
      (subseq_tailContained id g hg)⟩

/-- The discrete labels stabilize on a common sequence of normalized windows.
The actual divisor at each offset is eventually constant or escapes to infinity. -/
theorem exists_stabilized_windows (a b : ℕ) (hn : ¬ EventuallyPeriodic a b) :
    ∃ start, FutureWindows a b start ∧
      (∀ j, Stable (fun k => orbitLabel a b (start k + j))) ∧
      (∀ j, Stable (fun k => orbitDivisor a b (start k + j)) ∨
        Escapes (fun k => orbitDivisor a b (start k + j))) := by
  obtain ⟨start, w⟩ := exists_future_windows a b hn
  let tag (j k : ℕ) := orbitLabel a b (start k + j)
  let divisor (j k : ℕ) := orbitDivisor a b (start k + j)
  let P (j : ℕ) (f : ℕ → ℕ) :=
    Stable (tag j ∘ f) ∧ (Stable (divisor j ∘ f) ∨ Escapes (divisor j ∘ f))
  have inherit (j : ℕ) (f g : ℕ → ℕ) (h : P j f) (hgf : TailContained g f) : P j g :=
    ⟨h.1.of_tailContained hgf, h.2.elim (fun h => Or.inl (h.of_tailContained hgf))
      (fun h => Or.inr (h.of_tailContained hgf))⟩
  have refineStep (j : ℕ) (f : ℕ → ℕ) : ∃ g, StrictMono g ∧ P j (f ∘ g) := by
    obtain ⟨g, hg, htag⟩ := finite_label_subseq (tag j ∘ f)
    obtain ⟨h, hh, hd⟩ := nat_divisor_subseq (divisor j ∘ f ∘ g)
    exact ⟨g ∘ h, hg.comp hh, htag.of_tailContained (subseq_tailContained g h hh), hd⟩
  obtain ⟨d, hd, h⟩ := exists_diagonal P inherit refineStep
  exact ⟨start ∘ d, w.subseq hd, fun j => (h j).1, fun j => (h j).2⟩

private theorem height_step_rough (a b i : ℕ) (ha : 0 < a) (hb : 0 < b)
    (rough : ¬ OrbitSmooth a b i) : 10000 * height a b (i + 1) ≤ 9997 * height a b i := by
  obtain ⟨p, hp⟩ := not_forall.mp rough
  obtain ⟨mem, large⟩ := Classical.not_imp.mp hp
  exact (contraction (positive_term a b i ha hb) (positive_term a b (i + 1) ha hb)
    ⟨p, mem, lt_of_not_ge large⟩).2

/-- At each offset there is a smooth sum within a fixed additional distance,
independently of the window index. -/
theorem FutureWindows.smooth_within {a b : ℕ} {start : ℕ → ℕ} (w : FutureWindows a b start)
    (ha : 0 < a) (hb : 0 < b) (k j : ℕ) :
    ∃ i < 10000 * 3220 ^ j + 1, OrbitSmooth a b (start k + j + i) := by
  let X := height a b (start k)
  let H (i : ℕ) := height a b (start k + j + i)
  let L := 10000 * 3220 ^ j + 1
  have hX : 0 < X := (positive_term a b (start k) ha hb).trans_le
    ((le_max_left _ _).trans (score_ge ..))
  have hmin (i : ℕ) : X ≤ H i := by simpa only [H, Nat.add_assoc] using w.minimum k (j + i)
  by_contra absent
  have dec (i : ℕ) (hi : i < L) : 10000 * H (i + 1) ≤ 9997 * H i := by
    simpa only [H, Nat.add_assoc] using height_step_rough a b (start k + j + i) ha hb
      (fun sm => absent ⟨i, hi, sm⟩)
  have telescope (i : ℕ) (hi : i ≤ L) : 10000 * H i + (3 * i) * X ≤ 10000 * H 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hdec := dec i (by omega)
      have hlo := hmin i
      have hprev := ih (by omega)
      have hcoef : (3 * (i + 1)) * X = (3 * i) * X + 3 * X := by ring1
      rw [hcoef]
      omega
  have htel := telescope L le_rfl
  have hup : 10000 * H 0 ≤ (10000 * 3220 ^ j) * X := by
    have h := Nat.mul_le_mul_left 10000 (height_offset_upper a b (start k) j ha hb)
    simpa only [H, X, Nat.add_zero, Nat.mul_assoc] using h
  have hcancel : 3 * L ≤ 10000 * 3220 ^ j := by
    apply Nat.le_of_mul_le_mul_right (c := X) _ hX
    exact (Nat.le_add_left _ _).trans (htel.trans hup)
  dsimp [L] at hcancel
  omega

theorem eventually_uniform (P : ℕ → ℕ → Prop) (L : ℕ)
    (h : ∀ i < L, ∃ K, ∀ k ≥ K, P i k) : ∃ K, ∀ k ≥ K, ∀ i < L, P i k := by
  induction L with
  | zero => exact ⟨0, fun k hk i hi => by omega⟩
  | succ L ih =>
    obtain ⟨K, hK⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨M, hM⟩ := h L (Nat.lt_succ_self L)
    refine ⟨max K M, fun k hk i hi => ?_⟩
    by_cases hi' : i = L
    · subst i
      exact hM k ((le_max_right ..).trans hk)
    · exact hK k ((le_max_left ..).trans hk) i (by omega)

/-- The stabilized smooth marks occur cofinally in the offsets. -/
theorem FutureWindows.frequent_smooth {a b : ℕ} {start : ℕ → ℕ} (w : FutureWindows a b start)
    (ha : 0 < a) (hb : 0 < b) (stable : ∀ j, Stable (fun k => orbitLabel a b (start k + j))) (j : ℕ) :
    ∃ i ≥ j, ∃ K, ∀ k ≥ K, OrbitSmooth a b (start k + i) := by
  by_contra absent
  let L := 10000 * 3220 ^ j + 1
  have rough (i : ℕ) (hi : i < L) : ∃ K, ∀ k ≥ K, ¬ OrbitSmooth a b (start k + j + i) := by
    obtain ⟨s, K, h⟩ := stable (j + i)
    refine ⟨K, fun k hk hsm => ?_⟩
    have hflag (q : ℕ) (hq : K ≤ q) :
        decide (OrbitSmooth a b (start q + (j + i))) = s.2 := congrArg Prod.snd (h q hq)
    have ht : s.2 = true := (hflag k hk).symm.trans (decide_eq_true (by simpa only [Nat.add_assoc] using hsm))
    apply absent
    exact ⟨j + i, Nat.le_add_right .., K, fun q hq => of_decide_eq_true ((hflag q hq).trans ht)⟩
  obtain ⟨K, hK⟩ := eventually_uniform _ L rough
  obtain ⟨i, hi, hsm⟩ := w.smooth_within ha hb K j
  exact hK K le_rfl i hi hsm

/-- If the normalized scale is below a fixed positive power of a divisor
and the scale escapes, the divisor escapes as well. -/
theorem Escapes.of_polynomiallyLarge {q scale : ℕ → ℕ} (h : Escapes scale)
    (large : A117339Scales.PolynomiallyLarge q scale) : Escapes q := by
  obtain ⟨m, hm⟩ := large
  intro B
  obtain ⟨K, hK⟩ := h (B ^ (m + 1))
  refine ⟨K, fun k hk => ?_⟩
  by_contra! hq
  exact (hK k hk).not_ge ((hm k).le.trans (Nat.pow_le_pow_left hq (m + 1)))

/-- Four stabilized smooth offsets force a fixed-offset large divisor,
after selecting a further subsequence of the windows. -/
theorem FutureWindows.exists_polynomial_reset {a b : ℕ} {start : ℕ → ℕ}
    (w : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (stable : ∀ j, Stable (fun k => orbitLabel a b (start k + j))) :
    ∃ j g, StrictMono g ∧
      A117339Scales.PolynomiallyLarge (fun k => orbitDivisor a b (start (g k) + j))
        (fun k => height a b (start (g k))) := by
  obtain ⟨i₀, _, K₀, hm₀⟩ := w.frequent_smooth ha hb stable 0
  obtain ⟨i₁, hi₁, K₁, hm₁⟩ := w.frequent_smooth ha hb stable (i₀ + 1)
  obtain ⟨i₂, hi₂, K₂, hm₂⟩ := w.frequent_smooth ha hb stable (i₁ + 1)
  obtain ⟨i₃, hi₃, K₃, hm₃⟩ := w.frequent_smooth ha hb stable (i₂ + 1)
  let L := i₃ + 1
  let shifts : Finset ℕ := {i₀, i₁, i₂, i₃}
  have hsCard : shifts.card = 4 := by
    have h₀ : i₀ ∉ ({i₁, i₂, i₃} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h₁ : i₁ ∉ ({i₂, i₃} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h₂ : i₂ ∉ ({i₃} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
    change ({i₀, i₁, i₂, i₃} : Finset ℕ).card = 4
    rw [Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₁,
      Finset.card_insert_of_notMem h₂, Finset.card_singleton]
  obtain ⟨Kh, hhigh⟩ := w.divergent (8050 * ((2 : ℕ) ^ L) ^ 3)
  let K := max Kh (max (max K₀ K₁) (max K₂ K₃))
  let Large (j k : ℕ) : Prop :=
    2 < orbitDivisor a b (start k + j) ∧
      height a b (start k) ≤ 8050 * ((orbitDivisor a b (start k + j)) ^ L) ^ 3
  have each (k : ℕ) (hk : K ≤ k) : ∃ j < L, Large j k := by
    have hKh : Kh ≤ k := (le_max_left ..).trans hk
    have hK₀ : K₀ ≤ k := (le_max_left ..).trans ((le_max_left ..).trans ((le_max_right ..).trans hk))
    have hK₁ : K₁ ≤ k := (le_max_right ..).trans ((le_max_left ..).trans ((le_max_right ..).trans hk))
    have hK₂ : K₂ ≤ k := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hk))
    have hK₃ : K₃ ≤ k := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hk))
    let mark (i : ℕ) := OrbitSmooth a b (start k + i)
    have four : 4 ≤ ((Finset.range L).filter mark).card := by
      rw [← hsCard]
      apply Finset.card_le_card
      intro i hi
      have hmem : i < L ∧ mark i := by
        simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨by dsimp [L]; omega, hm₀ k hK₀⟩
        · exact ⟨by dsimp [L]; omega, hm₁ k hK₁⟩
        · exact ⟨by dsimp [L]; omega, hm₂ k hK₂⟩
        · exact ⟨by dsimp [L]; omega, hm₃ k hK₃⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.1, hmem.2⟩
    let q (i : ℕ) := orbitDivisor a b (start k + i)
    obtain ⟨j, hj, hmax⟩ := maximum_index q L (by dsimp [L]; omega)
    have sparse (Q : ℕ) (hQ : 2 ≤ Q) (hdiv : ∀ i < L, q i ≤ Q)
        (hh : ∀ i < L, 8050 * (Q ^ L) ^ 3 < height a b (start k + i)) :
        ((Finset.range L).filter mark).card ≤ 3 := by
      exact high_block_smooth_count a b (start k) Q L ha hb hc hQ hdiv hh
    have hlarge : 2 < q j := by
      by_contra! hsmall
      have h := sparse 2 le_rfl (fun i hi => (hmax i hi).trans hsmall)
        (fun i _ => (hhigh k hKh).trans_le (w.minimum k i))
      omega
    refine ⟨j, hj, hlarge, ?_⟩
    change height a b (start k) ≤ 8050 * (q j ^ L) ^ 3
    by_contra! hbelow
    have h := sparse (q j) (by omega) hmax (fun i _ => hbelow.trans_le (w.minimum k i))
    omega
  have fixed : ∃ j < L, ∀ N, ∃ k > N, Large j k := by
    by_contra absent
    push Not at absent
    obtain ⟨M, hM⟩ := eventually_uniform (fun j k => ¬ Large j k) L (fun j hj => by
      obtain ⟨N, hn⟩ := absent j hj
      exact ⟨N + 1, fun k hk => hn k hk⟩)
    obtain ⟨j, hj, he⟩ := each (max K M) (le_max_left ..)
    exact hM _ (le_max_right ..) j hj he
  obtain ⟨j, _, h⟩ := fixed
  obtain ⟨g, hmono, hg⟩ := Nat.exists_strictMono_subsequence h
  refine ⟨j, g, hmono, 3 * L + 12, fun k => ?_⟩
  let q := orbitDivisor a b (start (g k) + j)
  have hp : 0 < q := by have := (hg k).1; omega
  have hconst : 8050 < q ^ 13 :=
    (by decide : 8050 < (2 : ℕ) ^ 13).trans_le (Nat.pow_le_pow_left (by have := (hg k).1; omega) _)
  change height a b (start (g k)) < q ^ (3 * L + 12 + 1)
  calc
    _ ≤ 8050 * (q ^ L) ^ 3 := (hg k).2
    _ < q ^ 13 * (q ^ L) ^ 3 := Nat.mul_lt_mul_of_pos_right hconst (Nat.pow_pos (Nat.pow_pos hp))
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- Quantified rational error bound for the ratios of a term to the scale. -/
def Normalized (x scale : ℕ → ℕ) (u : ℚ) : Prop :=
  ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℚ) * |(x k : ℚ) - (scale k : ℚ) * u| ≤ (scale k : ℚ)

theorem Normalized.add {x y scale : ℕ → ℕ} {u v : ℚ}
    (hx : Normalized x scale u) (hy : Normalized y scale v) :
    Normalized (fun k => x k + y k) scale (u + v) := by
  intro M
  obtain ⟨X, hX⟩ := hx (2 * M)
  obtain ⟨Y, hY⟩ := hy (2 * M)
  refine ⟨max X Y, fun k hk => ?_⟩
  let e₁ : ℚ := (x k : ℚ) - (scale k : ℚ) * u
  let e₂ : ℚ := (y k : ℚ) - (scale k : ℚ) * v
  have h₁ : (2 : ℚ) * M * |e₁| ≤ scale k := by
    simpa only [e₁, Nat.cast_mul, Nat.cast_ofNat] using hX k ((le_max_left ..).trans hk)
  have h₂ : (2 : ℚ) * M * |e₂| ≤ scale k := by
    simpa only [e₂, Nat.cast_mul, Nat.cast_ofNat] using hY k ((le_max_right ..).trans hk)
  have heq : ((x k + y k : ℕ) : ℚ) - (scale k : ℚ) * (u + v) = e₁ + e₂ := by
    rw [Nat.cast_add]
    dsimp [e₁, e₂]
    ring1
  rw [heq]
  have hsum : (2 : ℚ) * ((M : ℚ) * (|e₁| + |e₂|)) ≤ 2 * (scale k : ℚ) := by
    calc
      _ = (2 : ℚ) * M * |e₁| + (2 : ℚ) * M * |e₂| := by ring1
      _ ≤ (scale k : ℚ) + (scale k : ℚ) := add_le_add h₁ h₂
      _ = _ := by ring1
  exact (mul_le_mul_of_nonneg_left (abs_add_le e₁ e₂) (Nat.cast_nonneg M)).trans
    (le_of_mul_le_mul_left hsum (by decide))

theorem Normalized.of_divisor {s z scale : ℕ → ℕ} {u : ℚ} (hs : Normalized s scale u)
    (d : ℕ) (hd : 0 < d) (h : ∃ N, ∀ k ≥ N, d * z k = s k) :
    Normalized z scale (u / (d : ℚ)) := by
  intro M
  obtain ⟨X, hX⟩ := hs M
  obtain ⟨N, hN⟩ := h
  refine ⟨max X N, fun k hk => ?_⟩
  have hdpos : 0 < (d : ℚ) := by exact_mod_cast hd
  have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hdZ : (d : ℚ) * (z k : ℚ) = s k := by exact_mod_cast hN k ((le_max_right ..).trans hk)
  let e : ℚ := (z k : ℚ) - (scale k : ℚ) * (u / (d : ℚ))
  have he : (d : ℚ) * e = (s k : ℚ) - (scale k : ℚ) * u := by
    dsimp [e]
    rw [mul_sub, hdZ, mul_left_comm, mul_div_cancel₀ _ (ne_of_gt hdpos)]
  change (M : ℚ) * |e| ≤ scale k
  calc
    _ ≤ (d : ℚ) * ((M : ℚ) * |e|) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 (mul_nonneg (Nat.cast_nonneg M) (abs_nonneg e))
    _ = (M : ℚ) * |(s k : ℚ) - (scale k : ℚ) * u| := by
      have habs : (d : ℚ) * |e| = |(d : ℚ) * e| := by rw [abs_mul, abs_of_nonneg hdpos.le]
      rw [mul_left_comm, habs, he]
    _ ≤ _ := hX k ((le_max_left ..).trans hk)

theorem normalized_zero_of_large_divisor {s z q scale : ℕ → ℕ}
    (h : ∀ k, q k * z k = s k) (C : ℕ) (hC : 0 < C)
    (bound : ∃ N, ∀ k ≥ N, s k ≤ C * scale k) (large : Escapes q) :
    Normalized z scale 0 := by
  intro M
  obtain ⟨N, hN⟩ := bound
  obtain ⟨L, hL⟩ := large (C * M)
  refine ⟨max N L, fun k hk => ?_⟩
  have hmul : C * (M * z k) ≤ C * scale k := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (hL k ((le_max_right ..).trans hk)).le).trans
      ((h k).le.trans (hN k ((le_max_left ..).trans hk)))
  have hz : M * z k ≤ scale k := Nat.le_of_mul_le_mul_left hmul hC
  simp only [mul_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (z k) : (0 : ℚ) ≤ z k)]
  exact_mod_cast hz

/-- Immediately after a reset, the carried term is comparable to the
future-minimum height even though the fresh quotient is negligible. -/
theorem FutureWindows.carried_scale {a b : ℕ} {start : ℕ → ℕ} (w : FutureWindows a b start)
    (ha : 0 < a) (hb : 0 < b) (r : ℕ) (reset : Escapes (fun k => orbitDivisor a b (start k + r))) :
    (∀ k, term a b (start k + (r + 1)) ≤ 3220 ^ (r + 1) * height a b (start k)) ∧
      ∃ K, ∀ k ≥ K, height a b (start k) ≤ 1610 * term a b (start k + (r + 1)) := by
  refine ⟨fun k => ?_, ?_⟩
  · exact ((le_max_left ..).trans (score_ge ..)).trans (height_offset_upper a b (start k) (r + 1) ha hb)
  let C := 2 * 3220 ^ r
  obtain ⟨K, hK⟩ := reset (C * 1610)
  refine ⟨K, fun k hk => ?_⟩
  let i := start k + r
  let X := height a b (start k)
  let y := term a b (i + 1)
  let z := term a b (i + 2)
  have hz : 1610 * z < X := by
    apply Nat.lt_of_mul_lt_mul_left (a := C)
    calc
      C * (1610 * z) = (C * 1610) * z := (Nat.mul_assoc C 1610 z).symm
      _ < orbitDivisor a b i * z := Nat.mul_lt_mul_of_pos_right (hK k hk) (positive_term a b (i+2) ha hb)
      _ = orbitSum a b i := (divisor_and_update a b i ha hb).2
      _ ≤ C * X := (w.bounds ha hb k r).2
  have hmin : X ≤ 1610 * max y z := by
    have hlo := w.minimum k (r + 1)
    rw [← Nat.add_assoc] at hlo
    exact hlo.trans (score_le _ _)
  have hyz : z ≤ y := by
    by_contra! hlt
    rw [max_eq_right hlt.le] at hmin
    exact hz.not_ge hmin
  rw [max_eq_left hyz] at hmin
  simpa only [X, y, i, Nat.add_assoc] using hmin

/-- The step label is zero for a divergent actual divisor and otherwise
records the positive divisor that stabilizes. -/
def DivisorLimit (q : ℕ → ℕ) (d : ℕ) : Prop :=
  (d = 0 ∧ Escapes q) ∨ (0 < d ∧ ∃ K, ∀ k ≥ K, q k = d)

theorem DivisorLimit.comp {q : ℕ → ℕ} {d : ℕ} (h : DivisorLimit q d)
    {f : ℕ → ℕ} (hf : StrictMono f) : DivisorLimit (q ∘ f) d := by
  rcases h with ⟨hz, escaping⟩ | ⟨hp, K, hK⟩
  · refine Or.inl ⟨hz, fun B => ?_⟩
    obtain ⟨K, hK⟩ := escaping B
    exact ⟨K, fun k hk => hK _ (hk.trans (A117339Scales.index_le_of_strictMono hf k))⟩
  · exact Or.inr ⟨hp, K, fun k hk => hK _ (hk.trans (A117339Scales.index_le_of_strictMono hf k))⟩

/-- The rational comparison starts immediately after a reset. Its scale is
the carried term, giving initial coordinates 1 and 0. -/
def comparisonTerm (d : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => if d n = 0 then 0 else (comparisonTerm d n + comparisonTerm d (n + 1)) / (d n : ℚ)

theorem comparisonTerm_nonneg (d : ℕ → ℕ) (n : ℕ) : 0 ≤ comparisonTerm d n := by
  induction n using Nat.twoStepInduction with
  | zero => exact (by decide : (0 : ℚ) ≤ 1)
  | one => exact le_rfl
  | more n h₀ h₁ =>
    simp only [comparisonTerm]
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg h₀ h₁) (Nat.cast_nonneg _)

/-- A stabilized window with a divergent step defines an elementary
rational limit after that step, without a real compactness argument. -/
theorem FutureWindows.normalized_after_reset {a b : ℕ} {start : ℕ → ℕ}
    (w : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b) (r : ℕ)
    (reset : Escapes (fun k => orbitDivisor a b (start k + r)))
    (divisors : ∀ j, Stable (fun k => orbitDivisor a b (start k + j)) ∨
      Escapes (fun k => orbitDivisor a b (start k + j))) :
    ∃ d : ℕ → ℕ,
      (∀ j, DivisorLimit (fun k => orbitDivisor a b (start k + (r + 1 + j))) (d j)) ∧
      (∀ j, Normalized (fun k => term a b (start k + (r + 1 + j)))
        (fun k => term a b (start k + (r + 1))) (comparisonTerm d j)) ∧
      ∃ ε : ℚ, 0 < ε ∧ ∀ j, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1) := by
  let t (j k : ℕ) := term a b (start k + (r + 1 + j))
  let B (k : ℕ) := term a b (start k + (r + 1))
  let X (k : ℕ) := height a b (start k)
  let q (j k : ℕ) := orbitDivisor a b (start k + (r + 1 + j))
  let s (j k : ℕ) := t j k + t (j + 1) k
  have define (j : ℕ) : ∃ d, DivisorLimit (q j) d := by
    rcases divisors (r + 1 + j) with ⟨d, K, hK⟩ | h
    · change ∀ k ≥ K, q j k = d at hK
      have dpos : 0 < q j K := (divisor_and_update a b (start K + (r + 1 + j)) ha hb).1
      rw [hK K le_rfl] at dpos
      exact ⟨d, Or.inr ⟨dpos, K, hK⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  choose d hd using define
  obtain ⟨hcarried, N, hcarriedLower⟩ := w.carried_scale ha hb r reset
  have qeq (j k : ℕ) : q j k * t (j + 2) k = s j k := by
    simpa only [t, q, s, orbitSum, Nat.add_assoc] using
      (divisor_and_update a b (start k + (r + 1 + j)) ha hb).2
  have sum_upper (j : ℕ) : ∀ k ≥ N, s j k ≤ ((2 * 3220 ^ (r + 1 + j)) * 1610) * B k := by
    intro k hk
    have h₁ : s j k ≤ (2 * 3220 ^ (r + 1 + j)) * X k := by
      simpa only [s, t, X, orbitSum, Nat.add_assoc] using (w.bounds ha hb k (r + 1 + j)).2
    rw [Nat.mul_assoc]
    exact h₁.trans (Nat.mul_le_mul_left _ (hcarriedLower k hk))
  have qstart (k : ℕ) : orbitDivisor a b (start k + r) * t 1 k = orbitSum a b (start k + r) := by
    simpa only [t, Nat.add_assoc] using (divisor_and_update a b (start k + r) ha hb).2
  have converges (j : ℕ) : Normalized (t j) B (comparisonTerm d j) := by
    induction j using Nat.twoStepInduction with
    | zero =>
      exact fun M => ⟨0, fun k hk => by
        have h : t 0 k = B k := rfl
        simp [comparisonTerm, h]⟩
    | one =>
      change Normalized (t 1) B 0
      apply normalized_zero_of_large_divisor qstart ((2 * 3220 ^ r) * 1610)
        (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)) _ reset
      refine ⟨N, fun k hk => ?_⟩
      rw [Nat.mul_assoc]
      exact ((w.bounds ha hb k r).2).trans (Nat.mul_le_mul_left _ (hcarriedLower k hk))
    | more j h₀ h₁ =>
      simp only [comparisonTerm]
      rcases hd j with ⟨hz, hEsc⟩ | ⟨hpos, L, hL⟩
      · rw [if_pos hz]
        apply normalized_zero_of_large_divisor (qeq j) ((2 * 3220 ^ (r + 1 + j)) * 1610)
          (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide))
          ⟨N, sum_upper j⟩ hEsc
      · rw [if_neg hpos.ne']
        exact (h₀.add h₁).of_divisor (d j) hpos
          ⟨L, fun k hk => (hL k hk) ▸ qeq j k⟩
  refine ⟨d, hd, converges, ?_⟩
  let C := 3220 ^ (r + 1)
  let M : ℕ := 3220 * C
  have hM : 0 < (M : ℚ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < (3220 : ℕ)) (Nat.pow_pos (by decide))
  refine ⟨1 / (M : ℚ), div_pos (by decide) hM, fun j => ?_⟩
  let T := comparisonTerm d j + comparisonTerm d (j + 1)
  have hsumNorm : Normalized (s j) B T := (converges j).add (converges (j + 1))
  obtain ⟨k, hk⟩ := hsumNorm M
  have hbPos : 0 < (B k : ℚ) := by exact_mod_cast positive_term a b (start k + (r + 1)) ha hb
  have hn : 2 * B k ≤ M * s j k := by
    have hlow : X k ≤ 1610 * s j k := by
      simpa only [s, t, X, orbitSum, Nat.add_assoc] using (w.bounds ha hb k (r + 1 + j)).1
    calc
      _ ≤ 2 * (C * X k) := Nat.mul_le_mul_left _ (hcarried k)
      _ ≤ 2 * (C * (1610 * s j k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlow)
      _ = _ := by dsimp [M]; ring1
  have hnq : (2 : ℚ) * (B k : ℚ) ≤ (M : ℚ) * (s j k : ℚ) := by exact_mod_cast hn
  have hErr : (M : ℚ) * ((s j k : ℚ) - (B k : ℚ) * T) ≤ (B k : ℚ) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hM.le).trans (hk k le_rfl)
  rw [mul_sub, sub_le_iff_le_add] at hErr
  have hb : (B k : ℚ) + (B k : ℚ) ≤ (B k : ℚ) + (B k : ℚ) * (T * (M : ℚ)) := by
    calc
      _ = (2 : ℚ) * (B k : ℚ) := by ring1
      _ ≤ (M : ℚ) * (s j k : ℚ) := hnq
      _ ≤ _ := hErr.trans (by rw [mul_left_comm (M : ℚ), mul_comm (M : ℚ)])
  have hbo : (B k : ℚ) * (1 : ℚ) ≤ (B k : ℚ) * (T * (M : ℚ)) := by
    simpa only [mul_one] using le_of_add_le_add_left hb
  exact (div_le_iff₀ hM).mpr (le_of_mul_le_mul_left hbo hbPos)

/-- A positive coprime escaping orbit yields stabilized, future-minimum
windows with a polynomial-size reset and a nonvanishing rational comparison. -/
theorem exists_normalized_windows (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hn : ¬ EventuallyPeriodic a b) :
    ∃ (start : ℕ → ℕ) (r : ℕ) (d : ℕ → ℕ), FutureWindows a b start ∧
      (∀ j, Stable (fun k => orbitLabel a b (start k + j))) ∧
      A117339Scales.PolynomiallyLarge (fun k => orbitDivisor a b (start k + r))
        (fun k => height a b (start k)) ∧
      (∀ j, DivisorLimit (fun k => orbitDivisor a b (start k + (r + 1 + j))) (d j)) ∧
      (∀ j, Normalized (fun k => term a b (start k + (r + 1 + j)))
        (fun k => term a b (start k + (r + 1))) (comparisonTerm d j)) ∧
      ∃ ε : ℚ, 0 < ε ∧ ∀ j, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1) := by
  obtain ⟨s, w, hst, hv⟩ := exists_stabilized_windows a b hn
  obtain ⟨r, f, hf, large⟩ := w.exists_polynomial_reset ha hb hc hst
  let start := s ∘ f
  have win : FutureWindows a b start := w.subseq hf
  have tail : TailContained f id := subseq_tailContained id f hf
  have stable (j : ℕ) : Stable (fun k => orbitLabel a b (start k + j)) :=
    Stable.of_tailContained (s := fun k => orbitLabel a b (s k + j)) (f := id) (hst j) tail
  have divisors (j : ℕ) : Stable (fun k => orbitDivisor a b (start k + j)) ∨
      Escapes (fun k => orbitDivisor a b (start k + j)) := by
    rcases hv j with h | h
    · exact Or.inl (Stable.of_tailContained (s := fun k => orbitDivisor a b (s k + j)) (f := id) h tail)
    · exact Or.inr (Escapes.of_tailContained (s := fun k => orbitDivisor a b (s k + j)) (f := id) h tail)
  obtain ⟨d, hd, normalized, low⟩ := win.normalized_after_reset ha hb r
    (win.divergent.of_polynomiallyLarge large) divisors
  exact ⟨start, r, d, win, stable, large, hd, normalized, low⟩

end A117339Windows

end

-- oeis-a117339-coefficient-limits
section

/-!
# Limits of finite A117339 comparison words

The coefficients of a fixed-length prefix converge when every divisor
stabilizes or diverges. Replacing arbitrarily selected divergent
columns by resets does not change the limit.
-/

namespace A117339Word

open A117339Windows

/-- The rational pair produced by the first `n` divisions from the
initial coordinates `(1, 0)`. -/
def prefixPair (divisor : ℕ → ℕ) (n : ℕ) : Rationals :=
  ((List.range n).map divisor).foldl (fun p d => step d p) (1, 0)

theorem prefixPair_succ (divisor : ℕ → ℕ) (n : ℕ) :
    prefixPair divisor (n + 1) = step (divisor n) (prefixPair divisor n) := by
  rw [prefixPair, List.range_succ, List.map_append, List.foldl_append]
  rfl

theorem prefixPair_eq_comparison (divisor : ℕ → ℕ) (n : ℕ) :
    prefixPair divisor n = (comparisonTerm divisor n, comparisonTerm divisor (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixPair_succ, ih]
    rfl

theorem prefixPair_nonneg (divisor : ℕ → ℕ) (n : ℕ) :
    0 ≤ (prefixPair divisor n).1 ∧ 0 ≤ (prefixPair divisor n).2 := by
  rw [prefixPair_eq_comparison]
  exact ⟨comparisonTerm_nonneg .., comparisonTerm_nonneg ..⟩

private theorem second_le_sum (d : ℕ) (p : Rationals) (hp : 0 ≤ p.1 + p.2) :
    (step d p).2 ≤ p.1 + p.2 := by
  by_cases h : d = 0
  · simpa only [step, h, if_true] using hp
  · have h1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < (d : ℚ) := (by decide : (0 : ℚ) < 1).trans_le h1
    simp only [step, h, if_false]
    exact (div_le_iff₀ hpos).mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hp)

theorem prefixPair_sum_le (divisor : ℕ → ℕ) (n : ℕ) :
    (prefixPair divisor n).1 + (prefixPair divisor n).2 ≤ (2 : ℚ) ^ n := by
  induction n with
  | zero => simp [prefixPair]
  | succ n ih =>
    let p := prefixPair divisor n
    have hp := prefixPair_nonneg divisor n
    have hnonneg : 0 ≤ p.1 + p.2 := add_nonneg hp.1 hp.2
    rw [prefixPair_succ, pow_succ']
    calc
      _ ≤ (p.1 + p.2) + (p.1 + p.2) :=
        add_le_add (le_add_of_nonneg_left hp.1) (second_le_sum (divisor n) p hnonneg)
      _ = 2 * (p.1 + p.2) := by ring1
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by decide)

private theorem exists_nat_upper (x : ℚ) : ∃ N : ℕ, x ≤ (N : ℚ) := by
  refine ⟨x.ceil.natAbs, Rat.le_ceil.trans ?_⟩
  rw [Rat.le_iff]
  simp only [Rat.num_intCast, Rat.den_intCast, Rat.num_natCast, Rat.den_natCast,
    Int.natCast_one, Int.mul_one]
  exact Int.le_natAbs

private theorem second_close_same_divisor (d : ℕ) (p v : Rationals) (ε : ℚ)
    (hε : 0 ≤ ε) (h : |(p.1 + p.2) - (v.1 + v.2)| ≤ ε) :
    |(step d p).2 - (step d v).2| ≤ ε := by
  by_cases hd : d = 0
  · simpa only [step, hd, if_true, sub_self, abs_zero] using hε
  · have h1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hpos : (0 : ℚ) < (d : ℚ) := (by decide : (0 : ℚ) < 1).trans_le h1
    simp only [step, hd, if_false, ← sub_div]
    have hE : ε ≤ ε * (d : ℚ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hε
    have hB := abs_le.mp h
    rw [abs_le, le_div_iff₀ hpos, div_le_iff₀ hpos]
    exact ⟨(by rw [neg_mul]; exact neg_le_neg hE : -ε * (d : ℚ) ≤ -ε).trans hB.1,
      hB.2.trans hE⟩

/-- Replace the selected columns by zeros. The selection may vary with
the window index. -/
def maskedDivisor (q : ℕ → ℕ → ℕ) (cut : ℕ → ℕ → Bool) (k j : ℕ) : ℕ :=
  if cut k j then 0 else q k j

/-- Each fixed prefix pair converges to its rational limit. Only
columns whose actual divisors diverge may be replaced by zeros. -/
theorem prefixPair_converges (q : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (cut : ℕ → ℕ → Bool)
    (columns : ∀ j, DivisorLimit (fun k => q k j) (d j))
    (cut_zero : ∀ k j, cut k j = true → d j = 0) (n : ℕ)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K,
      |(prefixPair (maskedDivisor q cut k) n).1 - (prefixPair d n).1| ≤ ε ∧
      |(prefixPair (maskedDivisor q cut k) n).2 - (prefixPair d n).2| ≤ ε := by
  induction n generalizing ε with
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    exact ⟨by simpa [prefixPair] using hε.le, by simpa [prefixPair] using hε.le⟩
  | succ n ih =>
    let δ := ε / 2
    have hδ : 0 < δ := div_pos hε (by decide)
    have hδε : δ + δ = ε := by dsimp [δ]; ring1
    have hδle : δ ≤ ε := by rw [← hδε]; exact le_add_of_nonneg_right hδ.le
    obtain ⟨N, hN⟩ := ih δ hδ
    rcases columns n with ⟨hd, divergent⟩ | ⟨hd, M, hM⟩
    · obtain ⟨B, hB⟩ := exists_nat_upper ((2 : ℚ) ^ n / ε)
      obtain ⟨L, hL⟩ := divergent B
      refine ⟨max N L, fun k hk => ?_⟩
      let a := maskedDivisor q cut k
      let p := prefixPair a n
      let v := prefixPair d n
      have hp := prefixPair_nonneg a n
      have hsum : 0 ≤ p.1 + p.2 := add_nonneg hp.1 hp.2
      have close := hN k ((le_max_left ..).trans hk)
      simp only [prefixPair_succ]
      change |p.2 - v.2| ≤ ε ∧ |(step (a n) p).2 - (step (d n) v).2| ≤ ε
      refine ⟨close.2.trans hδle, ?_⟩
      by_cases hz : cut k n = true
      · simp [a, maskedDivisor, hz, hd, step, hε.le]
      · have ha : a n = q k n := by
          cases h : cut k n <;> simp_all [a, maskedDivisor]
        have hq : B < q k n := hL k ((le_max_right ..).trans hk)
        have hqRat : (B : ℚ) < (q k n : ℚ) := by exact_mod_cast hq
        have qpos : (0 : ℚ) < (q k n : ℚ) := lt_of_le_of_lt (Nat.cast_nonneg _) hqRat
        have hden : p.1 + p.2 ≤ ε * (q k n : ℚ) := by
          calc
            _ ≤ (2 : ℚ) ^ n := prefixPair_sum_le a n
            _ ≤ (B : ℚ) * ε := (div_le_iff₀ hε).mp hB
            _ ≤ (q k n : ℚ) * ε := mul_le_mul_of_nonneg_right hqRat.le hε.le
            _ = _ := mul_comm ..
        have hnonzero : q k n ≠ 0 := by omega
        simp only [step, hd, if_true, ha, hnonzero, if_false, sub_zero]
        rw [abs_of_nonneg (div_nonneg hsum qpos.le)]
        exact (div_le_iff₀ qpos).mpr hden
    · refine ⟨max N M, fun k hk => ?_⟩
      let a := maskedDivisor q cut k
      let p := prefixPair a n
      let v := prefixPair d n
      have hqd : q k n = d n := hM k ((le_max_right ..).trans hk)
      have hcut : cut k n = false := by
        cases hc : cut k n
        · rfl
        · exact False.elim (hd.ne' (cut_zero k n hc))
      have ha : a n = d n := by simp only [a, maskedDivisor, hcut, Bool.false_eq_true, if_false, hqd]
      have close := hN k ((le_max_left ..).trans hk)
      simp only [prefixPair_succ]
      change |p.2 - v.2| ≤ ε ∧ |(step (a n) p).2 - (step (d n) v).2| ≤ ε
      refine ⟨close.2.trans hδle, ?_⟩
      rw [ha]
      apply second_close_same_divisor (d n) p v ε hε.le
      have hsum : (p.1 + p.2) - (v.1 + v.2) = (p.1 - v.1) + (p.2 - v.2) := by ring1
      rw [hsum, ← hδε]
      exact (abs_add_le _ _).trans (add_le_add close.1 close.2)

theorem sumCoefficient_converges (q : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (cut : ℕ → ℕ → Bool)
    (columns : ∀ j, DivisorLimit (fun k => q k j) (d j))
    (cut_zero : ∀ k j, cut k j = true → d j = 0) (n : ℕ)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K,
      |sumCoefficient ((List.range n).map (maskedDivisor q cut k)) -
        (comparisonTerm d n + comparisonTerm d (n + 1))| ≤ ε := by
  obtain ⟨N, hN⟩ := prefixPair_converges q d cut columns cut_zero n (ε / 2) (div_pos hε (by decide))
  refine ⟨N, fun k hk => ?_⟩
  let p := prefixPair (maskedDivisor q cut k) n
  let v := prefixPair d n
  have close := hN k hk
  have heq : (p.1 + p.2) - (v.1 + v.2) = (p.1 - v.1) + (p.2 - v.2) := by ring1
  have hv : v.1 + v.2 = comparisonTerm d n + comparisonTerm d (n + 1) := by
    dsimp only [v]
    rw [prefixPair_eq_comparison]
  rw [← hv]
  change |(p.1 + p.2) - (v.1 + v.2)| ≤ ε
  rw [heq]
  calc
    _ ≤ |p.1 - v.1| + |p.2 - v.2| := abs_add_le ..
    _ ≤ ε / 2 + ε / 2 := add_le_add close.1 close.2
    _ = _ := by ring1

/-- A uniform positive lower bound on the limiting sums gives a common
positive lower bound on all masked sums in each fixed-length prefix. -/
theorem sumCoefficient_eventually_lower_bound (q : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (cut : ℕ → ℕ → Bool)
    (columns : ∀ j, DivisorLimit (fun k => q k j) (d j))
    (cut_zero : ∀ k j, cut k j = true → d j = 0) (len : ℕ) {ε : ℚ} (positive : 0 < ε)
    (lower : ∀ n < len, ε ≤ comparisonTerm d n + comparisonTerm d (n + 1)) :
    ∃ K, ∀ k ≥ K, ∀ n < len,
      ε / 2 ≤ sumCoefficient ((List.range n).map (maskedDivisor q cut k)) := by
  apply eventually_uniform
  intro n hn
  let T := comparisonTerm d n + comparisonTerm d (n + 1)
  obtain ⟨K, hK⟩ := sumCoefficient_converges q d cut columns cut_zero n (ε / 2) (div_pos positive (by decide))
  refine ⟨K, fun k hk => ?_⟩
  let S := sumCoefficient ((List.range n).map (maskedDivisor q cut k))
  have close : |S - T| ≤ ε / 2 := hK k hk
  have te : T - S ≤ ε / 2 := (abs_sub_le_iff.mp close).2
  have he : T ≤ S + ε / 2 := by simpa only [add_comm] using (sub_le_iff_le_add.mp te)
  have h : ε ≤ S + ε / 2 := (lower n hn).trans he
  have hh : ε - ε / 2 ≤ S := sub_le_iff_le_add.mpr h
  simpa only [show ε - ε / 2 = ε / 2 by ring1] using hh

/-- Once all divergent columns in a prefix are cut, the prefix word
eventually equals the corresponding prefix of the limit word. -/
theorem masked_prefix_eventually_eq (q : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (cut : ℕ → ℕ → Bool)
    (columns : ∀ j, DivisorLimit (fun k => q k j) (d j)) (n : ℕ)
    (exact_cuts : ∀ k j, j < n → (cut k j = true ↔ d j = 0)) :
    ∃ K, ∀ k ≥ K, (List.range n).map (maskedDivisor q cut k) = (List.range n).map d := by
  have atColumn (j : ℕ) (hj : j < n) :
      ∃ M, ∀ k ≥ M, maskedDivisor q cut k j = d j := by
    rcases columns j with ⟨hd, _⟩ | ⟨hd, K, hK⟩
    · exact ⟨0, fun k _ => by simp [maskedDivisor, (exact_cuts k j hj).mpr hd, hd]⟩
    · refine ⟨K, fun k hk => ?_⟩
      have hc : cut k j = false := by
        cases he : cut k j
        · rfl
        · exact False.elim (hd.ne' ((exact_cuts k j hj).mp he))
      simp only [maskedDivisor, hc, Bool.false_eq_true, if_false]
      exact hK k hk
  obtain ⟨K, hK⟩ := eventually_uniform _ n atColumn
  refine ⟨K, fun k hk => List.map_congr_left fun j hj => ?_⟩
  exact hK k hk j (List.mem_range.mp hj)

end A117339Word

end

-- oeis-a117339-separation
section

/-!
# Smooth-number separation for A117339

The exact-alignment argument needs a fixed-forms, two-variable consequence
of the (2)-, (3)-, and (5)-adic Subspace Theorem. This file states that
number-theoretic input as a proposition and proves the required separation
from it using only integer power bounds.
-/

namespace A117339Separation
open A117339Scales

/-- Positive integers all of whose prime factors are in ({2,3,5}). -/
def Smooth (u : ℕ) : Prop :=
  0 < u ∧ ∀ p ∈ u.primeFactorsList, p ≤ 5

theorem Smooth.of_dvd {u v : ℕ} (smooth : Smooth v) (dvd : u ∣ v) : Smooth u := by
  have pos := Nat.pos_of_dvd_of_pos dvd smooth.1
  refine ⟨pos, fun p hp => smooth.2 p ?_⟩
  obtain ⟨prime, divides⟩ := (Nat.mem_primeFactorsList pos.ne').mp hp
  exact (Nat.mem_primeFactorsList smooth.1.ne').mpr ⟨prime, divides.trans dvd⟩

/-- If a ratio of smooth integers also has a given integral representation,
its primitive numerator and denominator are smooth and divide the respective
components of that representation. Clearing the primitive ratio also clears
the original ratio. -/
theorem reduce_smooth_ratio {u v a b : ℕ} (hu : Smooth u) (hv : Smooth v)
    (ha : 0 < a) (hb : 0 < b) (cross : a * v = b * u) :
    ∃ u₀ v₀ : ℕ, Smooth u₀ ∧ Smooth v₀ ∧ u₀.Coprime v₀ ∧
      u₀ ∣ a ∧ v₀ ∣ b ∧ u₀ ≤ a ∧ v₀ ≤ b ∧
      (∀ m n : ℕ, m * u = n * v ↔ m * u₀ = n * v₀) := by
  let g := u.gcd v
  let u₀ := u / g
  let v₀ := v / g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left v hu.1
  have hug : g * u₀ = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hvg : g * v₀ = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have coprime : u₀.Coprime v₀ := Nat.coprime_div_gcd_div_gcd gp
  have scaleU (m : ℕ) : g * (m * u₀) = m * u := by rw [Nat.mul_left_comm, hug]
  have scaleV (m : ℕ) : g * (m * v₀) = m * v := by rw [Nat.mul_left_comm, hvg]
  have cross₀ : a * v₀ = b * u₀ := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rwa [scaleV, scaleU]
  have uda : u₀ ∣ a :=
    coprime.dvd_of_dvd_mul_right (cross₀.symm ▸ dvd_mul_left u₀ b)
  have vdb : v₀ ∣ b :=
    coprime.symm.dvd_of_dvd_mul_right (cross₀ ▸ dvd_mul_left v₀ a)
  refine ⟨u₀, v₀, hu.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)),
    hv.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)), coprime, uda, vdb,
    Nat.le_of_dvd ha uda, Nat.le_of_dvd hb vdb, fun m n => ?_⟩
  rw [← scaleU m, ← scaleV n]
  exact ⟨Nat.eq_of_mul_eq_mul_left gp, congrArg (g * ·)⟩

end A117339Separation

end

-- oeis-a117339-uniform-gap
section

/-!
# A narrower exact-separation premise for A117339

The proof uses the fixed-forms theorem only for scaled smooth numbers
whose clearing coefficients are subpolynomial. This file characterizes
the required sequential separation by an equivalent uniform gap at the
height of two scaled smooth numbers. It derives the uniform gap from
the fixed-forms theorem in a form suitable for comparing alternative
number-theoretic inputs.
-/

namespace A117339Separation
open A117339Scales

end A117339Separation

end

-- oeis-a117339-perturbation
section

/-!
# Stability of finite A117339 comparison words

On a fixed prefix, each update amplifies the largest coordinate error by
at most two. An omitted quotient can serve as the error allowance for
that update. The comparison error then bounds the relative discrepancy
after clearing the two rational coefficients of marked sums.
-/

namespace A117339Word

def Within (t : ℚ) (a b : Rationals) : Prop :=
  |a.1 - b.1| ≤ t ∧ |a.2 - b.2| ≤ t

theorem Within.mono {s t : ℚ} {a b : Rationals} (h : Within s a b) (hst : s ≤ t) :
    Within t a b :=
  ⟨h.1.trans hst, h.2.trans hst⟩

theorem Within.nonneg {t : ℚ} {a b : Rationals} (h : Within t a b) : 0 ≤ t :=
  (abs_nonneg _).trans h.1

theorem Within.sum {t : ℚ} {a b : Rationals} (h : Within t a b) :
    |(a.1 + a.2) - (b.1 + b.2)| ≤ 2 * t := by
  have identity : (a.1 + a.2) - (b.1 + b.2) = (a.1 - b.1) + (a.2 - b.2) := by ring1
  rw [identity, two_mul]
  exact (abs_add_le _ _).trans (add_le_add h.1 h.2)

theorem Within.step {t : ℚ} {a b : Rationals} (h : Within t a b) (d : ℕ) :
    Within (2 * t) (A117339Word.step d a) (A117339Word.step d b) := by
  have hn : 0 ≤ t := h.nonneg
  have ht : t ≤ 2 * t := by rw [two_mul]; exact le_add_of_nonneg_right hn
  refine ⟨h.2.trans ht, ?_⟩
  by_cases hd : d = 0
  · simp [A117339Word.step, hd, mul_nonneg (by decide : (0 : ℚ) ≤ 2) hn]
  · have hd₁ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hd)
    have hdp : (0 : ℚ) < d := (by decide : (0 : ℚ) < 1).trans_le hd₁
    simp only [A117339Word.step, hd, if_false, ← sub_div]
    have habs := abs_le.mp h.sum
    rw [abs_le, le_div_iff₀ hdp, div_le_iff₀ hdp]
    have hm : 2 * t ≤ 2 * t * (d : ℚ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ (mul_nonneg (by decide) hn)
    exact ⟨(by rw [neg_mul]; exact neg_le_neg hm : -(2 * t) * (d : ℚ) ≤ -(2 * t)).trans habs.1,
      habs.2.trans hm⟩

theorem Within.drop {s t : ℚ} {a b : Rationals} (h : Within t a b) (d : ℕ)
    (upper : |(A117339Word.step d a).2| ≤ s) (hst : s ≤ t) :
    Within t (A117339Word.step d a) (A117339Word.step 0 b) := by
  refine ⟨h.2, ?_⟩
  simpa [A117339Word.step, sub_zero] using upper.trans hst

/-- Over a finite prefix, control on the initial error and on the actual
quotients being dropped is enough to control every later sum. -/
theorem sum_error_with_omissions (actual comparison : ℕ → Rationals)
    (divisor : ℕ → ℕ) (cut : ℕ → Bool) (n : ℕ) {t : ℚ}
    (start : Within t (actual 0) (comparison 0))
    (updates : ∀ i < n, actual (i + 1) = step (divisor i) (actual i))
    (comparisonUpdates : ∀ i < n,
      comparison (i + 1) = step (if cut i then 0 else divisor i) (comparison i))
    (omitted : ∀ i < n, cut i = true → |(actual (i + 1)).2| ≤ t) :
    |((actual n).1 + (actual n).2) - ((comparison n).1 + (comparison n).2)| ≤
      (2 : ℚ) ^ (n + 1) * t := by
  have ht : 0 ≤ t := start.nonneg
  have exceeds (i : ℕ) : t ≤ (2 : ℚ) ^ i * t := by
    have hp : (1 : ℚ) ≤ (2 : ℚ) ^ i := one_le_pow₀ (by decide)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp ht
  have boundAt (i : ℕ) (hi : i ≤ n) :
      Within ((2 : ℚ) ^ i * t) (actual i) (comparison i) := by
    induction i with
    | zero => simpa only [pow_zero, one_mul] using start
    | succ i ih =>
      have hin : i < n := by omega
      have h := ih hin.le
      rw [updates i hin, comparisonUpdates i hin]
      cases hm : cut i
      · simp only [Bool.false_eq_true, if_false]
        simpa only [pow_succ, mul_assoc, mul_left_comm] using h.step (divisor i)
      · simp only [if_true]
        have missing := omitted i hin hm
        rw [updates i hin] at missing
        exact (h.drop (divisor i) missing (exceeds i)).mono
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) (Nat.le_succ _)) ht)
  have h := (boundAt n le_rfl).sum
  simpa only [pow_succ, mul_assoc, mul_left_comm] using h

/-- A positive lower bound on the two sums turns absolute comparison
errors into relative closeness after clearing the comparison coefficients. -/
theorem relative_cleared_error {A C α β B m n t lower : ℚ}
    (hm : 0 < m) (hn : 0 < n) (hl : 0 < lower) (hA : lower ≤ A) (hC : lower ≤ C)
    (approxA : |A - B * α| ≤ t) (approxC : |C - B * β| ≤ t)
    (cleared : m * α = n * β) :
    |m * A - n * C| / max (m * A) (n * C) ≤ 2 * t / lower := by
  have ht : 0 ≤ t := (abs_nonneg _).trans approxA
  have ident : m * A - n * C = m * (A - B * α) + n * (-(C - B * β)) := by
    have exactRatio : m * (B * α) = n * (B * β) := by
      rw [mul_left_comm m, mul_left_comm n, cleared]
    calc
      _ = m * (A - B * α) + m * (B * α) - (n * (C - B * β) + n * (B * β)) := by ring1
      _ = _ := by rw [exactRatio]; ring1
  have diff : |m * A - n * C| ≤ (m + n) * t := by
    rw [ident, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hm.le, abs_of_nonneg hn.le, abs_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left approxA hm.le)
      (mul_le_mul_of_nonneg_left approxC hn.le)
  have hmax : max m n * lower ≤ max (m * A) (n * C) := by
    rcases le_total m n with h | h
    · rw [max_eq_right h]
      exact (mul_le_mul_of_nonneg_left hC hn.le).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (mul_le_mul_of_nonneg_left hA hm.le).trans (le_max_left _ _)
  have hsum : m + n ≤ 2 * max m n := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have pos : 0 < max (m * A) (n * C) :=
    (mul_pos hm (hl.trans_le hA)).trans_le (le_max_left _ _)
  apply (div_le_div_iff₀ pos hl).mpr
  calc
    |m * A - n * C| * lower ≤ ((m + n) * t) * lower :=
      mul_le_mul_of_nonneg_right diff hl.le
    _ ≤ ((2 * max m n) * t) * lower :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum ht) hl.le
    _ = 2 * t * (max m n * lower) := by ring1
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (mul_nonneg (by decide) ht)

theorem cast_dist_eq_abs (x y : ℕ) : (Nat.dist x y : ℚ) = |(x : ℚ) - (y : ℚ)| := by
  rcases le_total x y with h | h
  · have hq : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hq), neg_sub]
  · have hq : (y : ℚ) ≤ (x : ℚ) := by exact_mod_cast h
    rw [Nat.dist_comm x y, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr hq)]

private theorem scaled_step (d : ℕ) (B : ℚ) (p : Rationals) :
    step d (B * p.1, B * p.2) = (B * (step d p).1, B * (step d p).2) := by
  by_cases hd : d = 0
  · simp [step, hd]
  · simp [step, hd, ← mul_add, mul_div_assoc]

private theorem scaled_word (word : List ℕ) (B : ℚ) (p : Rationals) :
    word.foldl (fun pair d => step d pair) (B * p.1, B * p.2) =
      (B * (word.foldl (fun pair d => step d pair) p).1,
        B * (word.foldl (fun pair d => step d pair) p).2) := by
  induction word generalizing p with
  | nil => rfl
  | cons d w ih =>
    simp only [List.foldl_cons, scaled_step]
    exact ih (step d p)

theorem sum_eq_scaled_coefficient (word : List ℕ) (B : ℚ) :
    let p := word.foldl (fun pair d => step d pair) (B, 0)
    p.1 + p.2 = B * sumCoefficient word := by
  have scale := scaled_word word B (1, 0)
  simp only [mul_one, mul_zero] at scale
  dsimp only [sumCoefficient]
  rw [scale]
  exact (mul_add _ _ _).symm

open A117339Scales A117339Separation

/-- Upper bounds on the current sums, and lower bounds on the divisors
being omitted, supply an error allowance for an entire prefix. -/
theorem sum_error_of_large_omissions (actual comparison : ℕ → Rationals)
    (divisor : ℕ → ℕ) (cut : ℕ → Bool) (n : ℕ) {H Q : ℚ}
    (hH : 0 ≤ H) (hQ : 0 < Q) (start : Within (H / Q) (actual 0) (comparison 0))
    (updates : ∀ i < n, actual (i + 1) = step (divisor i) (actual i))
    (comparisonUpdates : ∀ i < n,
      comparison (i + 1) = step (if cut i then 0 else divisor i) (comparison i))
    (sums_le : ∀ i < n, |(actual i).1 + (actual i).2| ≤ H)
    (large : ∀ i < n, cut i = true → Q ≤ (divisor i : ℚ)) :
    |((actual n).1 + (actual n).2) - ((comparison n).1 + (comparison n).2)| ≤
      (2 : ℚ) ^ (n + 1) * (H / Q) := by
  apply sum_error_with_omissions actual comparison divisor cut n start updates comparisonUpdates
  intro i hi hc
  have lower := large i hi hc
  have positive : (0 : ℚ) < (divisor i : ℚ) := hQ.trans_le lower
  have nonzero : divisor i ≠ 0 := by
    intro hz
    simp [hz] at positive
  rw [updates i hi]
  simp only [step, nonzero, if_false]
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr positive.le), ← div_eq_mul_inv]
  exact (div_le_div_iff₀ positive hQ).mpr
    (mul_le_mul (sums_le i hi) lower hQ.le hH)

def prefixWord (divisor : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map divisor

private theorem prefixWord_succ (divisor : ℕ → ℕ) (n : ℕ) :
    prefixWord divisor (n + 1) = prefixWord divisor n ++ [divisor n] := by
  simp [prefixWord, List.range_succ]

/-- The initial omitted quotient and the large quotients in a finite
recurrence prefix control the error in its rational sum coefficient. -/
theorem sum_error_of_word_prefix (x divisor : ℕ → ℕ) (cut : ℕ → Bool) (n : ℕ)
    {H Q : ℚ} (hH : 0 ≤ H) (hQ : 0 < Q) (initial : (x 1 : ℚ) ≤ H / Q)
    (recurrence : ∀ i < n, 0 < divisor i ∧ divisor i * x (i + 2) = x i + x (i + 1))
    (upper : ∀ i < n, ((x i : ℚ) + (x (i + 1) : ℚ)) ≤ H)
    (large : ∀ i < n, cut i = true → Q ≤ (divisor i : ℚ)) :
    |((x n : ℚ) + (x (n + 1) : ℚ)) -
      (x 0 : ℚ) * sumCoefficient (prefixWord (fun i => if cut i then 0 else divisor i) n)| ≤
      (2 : ℚ) ^ (n + 1) * (H / Q) := by
  let actual (i : ℕ) : Rationals := ((x i : ℚ), (x (i + 1) : ℚ))
  let retained (i : ℕ) : ℕ := if cut i then 0 else divisor i
  let cmp (i : ℕ) : Rationals :=
    (prefixWord retained i).foldl (fun pair d => step d pair) ((x 0 : ℚ), 0)
  have start : Within (H / Q) (actual 0) (cmp 0) := by
    refine ⟨?_, ?_⟩
    · simpa only [actual, cmp, prefixWord, List.range_zero, List.map_nil,
        List.foldl_nil, sub_self, abs_zero] using div_nonneg hH hQ.le
    · simpa only [actual, cmp, prefixWord, List.range_zero, List.map_nil,
        List.foldl_nil, Nat.zero_add, sub_zero, abs_of_nonneg (Nat.cast_nonneg (x 1) : (0 : ℚ) ≤ (x 1 : ℚ))] using initial
  have updates (i : ℕ) (hi : i < n) : actual (i + 1) = step (divisor i) (actual i) := by
    obtain ⟨dp, eq⟩ := recurrence i hi
    have dp' : (0 : ℚ) < (divisor i : ℚ) := by exact_mod_cast dp
    apply Prod.ext
    · rfl
    · have eq' : (divisor i : ℚ) * (x (i + 2) : ℚ) = (x i : ℚ) + (x (i + 1) : ℚ) := by
        exact_mod_cast eq
      change (x (i + 2) : ℚ) =
        if divisor i = 0 then 0 else ((x i : ℚ) + (x (i + 1) : ℚ)) / (divisor i : ℚ)
      simp only [dp.ne', if_false]
      exact (eq_div_iff dp'.ne').mpr ((mul_comm _ _).trans eq')
  have cmpUpdates (i : ℕ) (_ : i < n) :
      cmp (i + 1) = step (if cut i then 0 else divisor i) (cmp i) := by
    simp only [cmp, prefixWord_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, retained]
  have sums (i : ℕ) (hi : i < n) : |(actual i).1 + (actual i).2| ≤ H := by
    change |(x i : ℚ) + (x (i + 1) : ℚ)| ≤ H
    rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact upper i hi
  have bound := sum_error_of_large_omissions actual cmp divisor cut n hH hQ start updates
    cmpUpdates sums large
  have coeff : (cmp n).1 + (cmp n).2 =
      (x 0 : ℚ) * sumCoefficient (prefixWord retained n) :=
    sum_eq_scaled_coefficient (prefixWord retained n) (x 0 : ℚ)
  rw [coeff] at bound
  exact bound

def retainedPrefix (divisor : ℕ → ℕ) (cut : ℕ → Bool) (n : ℕ) : List ℕ :=
  prefixWord (fun i => if cut i then 0 else divisor i) n

end A117339Word

end

-- oeis-a117339-first-alignment
section

/-!
# The first exact alignment of A117339 windows

The scale for this pass is the starting height of the future-minimum
window. Omitting all polynomially large divisors in a fixed prefix
leaves subpolynomial coefficients. The fixed-forms Subspace input then
makes the resulting rational ratios exact for pairs of smooth sums.
-/

namespace A117339Windows

open A117339Word A117339Bounded A117339Scales A117339Separation
open A117339Spacing OMA.S_oeis_a117339

/-- Terms past the initial reset at offset `r`. The carried term is at
index zero and the fresh quotient is at index one. -/
def windowTerm (a b r : ℕ) (start : ℕ → ℕ) (k j : ℕ) : ℕ :=
  term a b (start k + (r + 1 + j))

def windowDivisor (a b r : ℕ) (start : ℕ → ℕ) (k j : ℕ) : ℕ :=
  orbitDivisor a b (start k + (r + 1 + j))

/-- A marked offset is smooth on a tail of the windows. -/
def Marked (a b r : ℕ) (start : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ K, ∀ k ≥ K, OrbitSmooth a b (start k + (r + 1 + j))

theorem Marked.comp {a b r j : ℕ} {start f : ℕ → ℕ}
    (h : Marked a b r start j) (hf : StrictMono f) : Marked a b r (start ∘ f) j := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun k hk => hK _ (hk.trans (index_le_of_strictMono hf k))⟩

end A117339Windows

end

-- oeis-a117339-finite-refinement
section

/-!
# Termination of the finite A117339 scale refinement

Each additional scale can cut more divergent columns while retaining
the exact marked-sum ratios. There are only finitely many columns in
a fixed prefix, so this refinement reaches the comparison word.
-/

namespace A117339Windows

private def cutPositions (len : ℕ) (cut : ℕ → Bool) : Finset ℕ :=
  (Finset.range len).filter fun h => cut h = true

private theorem mem_cutPositions {len h : ℕ} {cut : ℕ → Bool} :
    h ∈ cutPositions len cut ↔ h < len ∧ cut h = true := by
  simp [cutPositions]

/-- Successive strict extensions of a mask terminate once every allowed
column has been cut. A stage may also take a further strict subsequence. -/
theorem finish_finite_cut_refinement (len : ℕ) (d : ℕ → ℕ)
    (Invariant : (ℕ → ℕ) → (ℕ → Bool) → Prop)
    (base : ∃ f cut, StrictMono f ∧ (∀ h, cut h = true → d h = 0) ∧ Invariant f cut)
    (advance : ∀ f cut, StrictMono f → (∀ h, cut h = true → d h = 0) → Invariant f cut →
      (∃ h < len, cut h = false ∧ d h = 0) →
      ∃ g next, StrictMono g ∧ (∀ h, next h = true → d h = 0) ∧
        (∀ h < len, cut h = true → next h = true) ∧
        (∃ h < len, cut h = false ∧ next h = true) ∧ Invariant (f ∘ g) next) :
    ∃ f cut, StrictMono f ∧ (∀ h < len, cut h = true ↔ d h = 0) ∧ Invariant f cut := by
  classical
  have go (remaining : ℕ) : ∀ f cut, len - (cutPositions len cut).card = remaining →
      StrictMono f → (∀ h, cut h = true → d h = 0) → Invariant f cut →
      ∃ f cut, StrictMono f ∧ (∀ h < len, cut h = true ↔ d h = 0) ∧ Invariant f cut := by
    induction remaining using Nat.strong_induction_on with
    | h n ih =>
      intro f cut s hs valid inv
      by_cases uncut : ∃ h < len, cut h = false ∧ d h = 0
      · obtain ⟨g, next, hg, validN, included, extra, nextInv⟩ := advance f cut hs valid inv uncut
        have sup : cutPositions len cut ⊆ cutPositions len next := by
          intro h hh
          obtain ⟨hle, hc⟩ := mem_cutPositions.mp hh
          exact mem_cutPositions.mpr ⟨hle, included h hle hc⟩
        have ne : cutPositions len cut ≠ cutPositions len next := by
          rintro eq
          obtain ⟨h, hlen, old, new⟩ := extra
          have mem : h ∈ cutPositions len next := mem_cutPositions.mpr ⟨hlen, new⟩
          have hOld := (mem_cutPositions.mp (eq.symm ▸ mem)).2
          simp [old] at hOld
        have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sup, ne⟩)
        have rangeN : cutPositions len next ⊆ Finset.range len :=
          fun _ hh => Finset.mem_range.mpr (mem_cutPositions.mp hh).1
        have cardN : (cutPositions len next).card ≤ len := by
          simpa only [Finset.card_range] using Finset.card_le_card rangeN
        have less : len - (cutPositions len next).card < n := by omega
        exact ih _ less (f ∘ g) next rfl (hs.comp hg) validN nextInv
      · refine ⟨f, cut, hs, fun h hlen => ⟨valid h, fun hz => ?_⟩, inv⟩
        cases hc : cut h
        · exact (uncut ⟨h, hlen, hc, hz⟩).elim
        · rfl
  obtain ⟨f, cut, hf, valid, inv⟩ := base
  exact go _ f cut rfl hf valid inv

open A117339Word

/-- Exact marked-sum ratios with the fixed comparison word on a finite
prefix. The cutoff may depend on the two offsets. -/
def ExactPrefixAlignment (values : ℕ → ℕ → ℕ) (d : ℕ → ℕ)
    (marked : ℕ → Prop) (len : ℕ) : Prop :=
  ∀ i ≤ len, ∀ j ≤ len, marked i → marked j →
    ∃ K, ∀ k ≥ K, (values k i : ℚ) / (values k j : ℚ) =
      (comparisonTerm d i + comparisonTerm d (i + 1)) /
        (comparisonTerm d j + comparisonTerm d (j + 1))

/-- After the last divergent column is cut, the exact ratios for the
truncated words are the desired ratios for the limit word. -/
theorem final_cut_gives_exact_ratios (values q : ℕ → ℕ → ℕ) (d : ℕ → ℕ)
    (marked : ℕ → Prop) (len : ℕ) (cut : ℕ → Bool)
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h))
    (exact_cuts : ∀ h < len, cut h = true ↔ d h = 0)
    (previous : ∀ i ≤ len, ∀ j ≤ len, marked i → marked j → ∃ K, ∀ k ≥ K,
      (values k i : ℚ) / (values k j : ℚ) =
        sumCoefficient (retainedPrefix (q k) cut i) / sumCoefficient (retainedPrefix (q k) cut j)) :
    ExactPrefixAlignment values d marked len := by
  have fixed (i : ℕ) (hi : i ≤ len) : ∃ M, ∀ k ≥ M, sumCoefficient (retainedPrefix (q k) cut i) =
      comparisonTerm d i + comparisonTerm d (i + 1) := by
    obtain ⟨M, hM⟩ := masked_prefix_eventually_eq q d (fun _ => cut) columns i
      (fun _ h hh => exact_cuts h (hh.trans_le hi))
    refine ⟨M, fun k hk => ?_⟩
    have eq : retainedPrefix (q k) cut i = (List.range i).map d := hM k hk
    rw [eq]
    change (prefixPair d i).1 + (prefixPair d i).2 = _
    rw [prefixPair_eq_comparison]
  intro i hi j hj markedI markedJ
  obtain ⟨X, hX⟩ := fixed i hi
  obtain ⟨Y, hY⟩ := fixed j hj
  obtain ⟨Z, hZ⟩ := previous i hi j hj markedI markedJ
  refine ⟨X + Y + Z, fun k hk => ?_⟩
  rw [hZ k (by omega), hX k (by omega), hY k (by omega)]

end A117339Windows

end

-- oeis-a117339-refinement
section

/-!
# Refining an exact alignment at a smaller divisor scale

The original smooth sums can be much larger than the scale used in
subsequent passes. The old word supplies bounded integral representatives
of their ratio. Reducing those representatives preserves smoothness and
lets the exact-ratio argument apply again.
-/

namespace A117339Word
open A117339Scales A117339Separation

theorem reduced_ratio_of_word {U V : ℕ} {oldW oldZ : List ℕ}
    (smoothU : Smooth U) (smoothV : Smooth V)
    (posW : 0 < sumCoefficient oldW) (posZ : 0 < sumCoefficient oldZ)
    (ratio : (U : ℚ) / (V : ℚ) = sumCoefficient oldW / sumCoefficient oldZ) :
    ∃ u v : ℕ, Smooth u ∧ Smooth v ∧
      u ≤ coefficientBound oldW * coefficientBound oldZ ∧
      v ≤ coefficientBound oldW * coefficientBound oldZ ∧
      (u : ℚ) / (v : ℚ) = (U : ℚ) / (V : ℚ) := by
  obtain ⟨m, n, hm, hn, cleared, mBound, nBound⟩ := clear_positive_sums oldW oldZ posW posZ
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have vpos : (V : ℚ) ≠ 0 := by exact_mod_cast smoothV.1.ne'
  have ratCoeff : sumCoefficient oldW / sumCoefficient oldZ = (n : ℚ) / (m : ℚ) :=
    (div_eq_div_iff posZ.ne' hm').mpr (by simpa only [mul_comm] using cleared)
  have cross : n * V = m * U := by
    have raw := ((div_eq_div_iff vpos hm').mp (ratio.trans ratCoeff)).symm
    rw [mul_comm (U : ℚ)] at raw
    exact_mod_cast raw
  obtain ⟨u, v, hu, hv, _, _, _, uBound, vBound, reduced⟩ :=
    reduce_smooth_ratio smoothU smoothV hn hm cross
  have vPos : (v : ℚ) ≠ 0 := by exact_mod_cast hv.1.ne'
  refine ⟨u, v, hu, hv, uBound.trans nBound, vBound.trans mBound, ?_⟩
  apply (div_eq_div_iff vPos vpos).mpr
  have eq : v * U = u * V := (reduced v u).mpr (Nat.mul_comm _ _)
  rw [Nat.mul_comm v U] at eq
  exact_mod_cast eq.symm

theorem coefficientBound_le_scale_power (word : List ℕ) {Y : ℕ} (big : 2 ≤ Y)
    (bound : ∀ d ∈ word, d ≤ Y) :
    coefficientBound word ≤ Y ^ (2 * word.length) := by
  have base : Y + 1 ≤ Y ^ 2 := by
    have twice := Nat.mul_le_mul_left Y big
    simp only [pow_two]
    omega
  exact (coefficientBound_le_pow word Y bound).trans
    ((Nat.pow_le_pow_left base _).trans_eq (Nat.pow_mul _ _ _).symm)

/-- Removing divisors at least (Q) from a normalized prefix changes
its sum coefficient by at most a fixed constant times (1/Q). -/
theorem cut_error_prefix_coefficient (divisor : ℕ → ℕ) (cut : ℕ → Bool) (n : ℕ) {Q : ℚ}
    (hQ : 0 < Q) (large : ∀ h < n, cut h = true → Q ≤ (divisor h : ℚ)) :
    |sumCoefficient (prefixWord divisor n) - sumCoefficient (retainedPrefix divisor cut n)| ≤
      (2 : ℚ) ^ (n + 1) * ((2 : ℚ) ^ n / Q) := by
  let calcPrefix := prefixPair (fun h => if cut h then 0 else divisor h)
  have start : Within ((2 : ℚ) ^ n / Q) (prefixPair divisor 0) (calcPrefix 0) := by
    change Within ((2 : ℚ) ^ n / Q) (1, 0) (1, 0)
    simpa [Within] using div_nonneg (pow_nonneg (by decide : (0 : ℚ) ≤ 2) n) hQ.le
  have upper (h : ℕ) (hh : h < n) : |(prefixPair divisor h).1 + (prefixPair divisor h).2| ≤ (2 : ℚ) ^ n := by
    have nonneg := prefixPair_nonneg divisor h
    rw [abs_of_nonneg (add_nonneg nonneg.1 nonneg.2)]
    exact (prefixPair_sum_le divisor h).trans (pow_le_pow_right₀ (by decide) hh.le)
  exact sum_error_of_large_omissions (prefixPair divisor) calcPrefix divisor cut n
    (pow_nonneg (by decide) _) hQ start
    (fun h _ => prefixPair_succ divisor h) (fun h _ => prefixPair_succ _ h)
    upper large

end A117339Word

end

-- oeis-a117339-refinement-pass
section

/-!
# One smaller-scale cut of an aligned A117339 prefix

The next scale is the largest retained divergent divisor in each window.
One or more of those columns are polynomially large at that scale.
Cutting those columns preserves the exact marked-sum ratios on a further
subsequence and strictly increases the set of omitted columns.
-/

namespace A117339Windows

open A117339Word A117339Bounded A117339Scales A117339Separation

/-- Ratios of marked sums equal the ratios of their comparison coefficients
on a tail of the windows. -/
def AlignedPrefix (values q : ℕ → ℕ → ℕ) (cut : ℕ → Bool) (mark : ℕ → Prop)
    (len : ℕ) : Prop :=
  ∀ i ≤ len, ∀ j ≤ len, mark i → mark j → ∃ K, ∀ k ≥ K,
    (values k i : ℚ) / (values k j : ℚ) =
      sumCoefficient (retainedPrefix (q k) cut i) / sumCoefficient (retainedPrefix (q k) cut j)

theorem remaining_maximum (q : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (old : ℕ → Bool) (len : ℕ)
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h))
    (uncut : ∃ h < len, old h = false ∧ d h = 0) :
    ∃ Y : ℕ → ℕ, Escapes Y ∧
      (∀ k, ∃ h < len, (old h = false ∧ d h = 0) ∧ Y k = q k h) ∧
      (∀ k h, h < len → old h = false → d h = 0 → q k h ≤ Y k) := by
  classical
  obtain ⟨i, hil, hio, hid⟩ := uncut
  let active (j : ℕ) : Prop := old j = false ∧ d j = 0
  have pick (k : ℕ) : ∃ j < len, active j ∧ ∀ h < len, active h → q k h ≤ q k j := by
    let score (h : ℕ) := if active h then q k h else 0
    obtain ⟨j, hj, hmax⟩ := maximum_index score len (by omega)
    by_cases ha : active j
    · exact ⟨j, hj, ha, fun h hh hA => by simpa only [score, if_pos hA, if_pos ha] using hmax h hh⟩
    · refine ⟨i, hil, ⟨hio, hid⟩, fun h hh hA => ?_⟩
      have hz : q k h ≤ 0 := by simpa only [score, if_pos hA, if_neg ha] using hmax h hh
      exact hz.trans (Nat.zero_le _)
  choose j hj hActive hDom using pick
  let Y (k : ℕ) := q k (j k)
  have esc : Escapes (fun k => q k i) := by
    rcases columns i with ⟨_, large⟩ | ⟨small, _⟩
    · exact large
    · exact (small.ne' hid).elim
  refine ⟨Y, fun B => ?_, fun k => ⟨j k, hj k, hActive k, rfl⟩, fun k h hh hO hD => hDom k h hh ⟨hO, hD⟩⟩
  obtain ⟨K, hK⟩ := esc B
  exact ⟨K, fun k hk => (hK k hk).trans_le (hDom k i hil ⟨hio, hid⟩)⟩

theorem old_prefix_bounded (q : ℕ → ℕ → ℕ) (d : ℕ → ℕ)
    (old : ℕ → Bool) (len : ℕ) (Y : ℕ → ℕ)
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h)) (escaping : Escapes Y)
    (maximum : ∀ k h, h < len → old h = false → d h = 0 → q k h ≤ Y k) :
    ∃ K, ∀ k ≥ K, ∀ h < len, maskedDivisor q (fun _ => old) k h ≤ Y k := by
  apply eventually_uniform
  intro h hh
  cases hcut : old h with
  | true => exact ⟨0, fun k _ => by simp [maskedDivisor, hcut]⟩
  | false =>
    rcases columns h with ⟨hz, _⟩ | ⟨_, N, hN⟩
    · refine ⟨0, fun k _ => ?_⟩
      simpa only [maskedDivisor, hcut, Bool.false_eq_true, if_false]
        using maximum k h hh hcut hz
    · obtain ⟨M, hM⟩ := escaping (d h)
      refine ⟨max N M, fun k hk => ?_⟩
      simp only [maskedDivisor, hcut, Bool.false_eq_true, if_false, hN k ((le_max_left ..).trans hk)]
      exact (hM k ((le_max_right ..).trans hk)).le

theorem retainedPrefix_or (divisor : ℕ → ℕ) (old extra : ℕ → Bool) (n : ℕ) :
    retainedPrefix (fun h => if old h then 0 else divisor h) extra n =
      retainedPrefix divisor (fun h => old h || extra h) n := by
  unfold retainedPrefix prefixWord
  apply List.map_congr_left
  intro h _
  cases ho : old h <;> cases he : extra h <;> simp [ho, he]

end A117339Windows

end

-- oeis-a117339-exact-alignment
section

/-!
# Exact alignment from smooth-number separation

On each finite prefix, eliminate the remaining divergent divisors in
finitely many scales. A diagonal subsequence imposes every finite
alignment on the same future-minimum windows.
-/

namespace A117339Windows

open A117339Scales A117339Separation A117339Word

def windowSum (a b r : ℕ) (start : ℕ → ℕ) (k j : ℕ) : ℕ :=
  windowTerm a b r start k j + windowTerm a b r start k (j + 1)

theorem exact_alignment_on_diagonal_of_prefix
    (align : ∀ {a b r : ℕ} {start : ℕ → ℕ}, FutureWindows a b start → 0 < a → 0 < b →
      PolynomiallyLarge (fun k => orbitDivisor a b (start k + r))
        (fun k => A117339Bounded.height a b (start k)) →
      ∀ (d : ℕ → ℕ), (∀ j, DivisorLimit (fun k => windowDivisor a b r start k j) (d j)) →
      ∀ (len : ℕ) {ε : ℚ}, 0 < ε → (∀ j ≤ len, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1)) →
      ∃ f : ℕ → ℕ, StrictMono f ∧
        ExactPrefixAlignment (fun k => windowSum a b r start (f k)) d (Marked a b r start) len)
    {a b r : ℕ} {start : ℕ → ℕ} (w : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b)
    (anchor : PolynomiallyLarge (fun k => orbitDivisor a b (start k + r))
      (fun k => A117339Bounded.height a b (start k)))
    (d : ℕ → ℕ) (columns : ∀ j, DivisorLimit (fun k => windowDivisor a b r start k j) (d j))
    {ε : ℚ} (εpos : 0 < ε) (lower : ∀ j, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ len,
      ExactPrefixAlignment (fun k => windowSum a b r start (f k)) d (Marked a b r start) len := by
  let P (len : ℕ) (f : ℕ → ℕ) :=
    ExactPrefixAlignment (fun k => windowSum a b r start (f k)) d (Marked a b r start) len
  refine exists_diagonal_of_strict P ?_ ?_
  · intro len f g old inherits i hi j hj mi mj
    obtain ⟨K, hK⟩ := old i hi j hj mi mj
    obtain ⟨B, hB⟩ := inherits K
    refine ⟨B, fun k hk => ?_⟩
    obtain ⟨m, hm, same⟩ := hB k hk
    change (windowSum a b r start (g k) i : ℚ) /
      (windowSum a b r start (g k) j : ℚ) = _
    rw [same]
    exact hK m hm
  · intro len f hf
    obtain ⟨g, hg, exactPrefix⟩ := align
      (w.subseq hf) ha hb (anchor.comp f) d (fun j => (columns j).comp hf)
      len εpos (fun j _ => lower j)
    exact ⟨g, hg, fun i hi j hj mi mj =>
      exactPrefix i hi j hj (mi.comp hf) (mj.comp hf)⟩

end A117339Windows

end

-- oeis-a117339-seed-reduction
section

namespace A117339Seeds
open OMA.S_oeis_a117339 A117339FiveSmooth A117339Spacing A117339Bounded

theorem composite_divisor (s : ℕ) (hs : 2 ≤ s) (hp : ¬ s.Prime) :
    (stepDivisor s).Prime ∧ ∀ q, q.Prime → q ∣ s → q ≤ stepDivisor s := by
  have hn := (Nat.primeFactorsList_ne_nil s).mpr (by omega)
  have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
    cases l <;> first | contradiction | rfl
  rw [stepDivisor, if_neg hp, lastD _ hn]
  refine ⟨Nat.prime_of_mem_primeFactorsList (List.getLast_mem hn), ?_⟩
  intro q hq hd
  apply (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList s)).rel_getLast
  exact (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩

/-- On sums of positive terms, the update preserves parity. -/
theorem reduceSum_even_iff (s : ℕ) (hs : 2 ≤ s) : 2 ∣ reduceSum s ↔ 2 ∣ s := by
  by_cases hprime : s.Prime
  · simp [reduceSum, hprime]
  let c := reduceSum s
  let q := stepDivisor s
  obtain ⟨hqp, hlarge⟩ := composite_divisor s hs hprime
  have hprod : q * c = s := (divisor_spec hs).2
  change 2 ∣ c ↔ 2 ∣ s
  constructor
  · intro h
    rw [← hprod]
    exact dvd_mul_of_dvd_right h _
  intro h
  by_cases hq : q = 2
  · have hc : 1 < c := by
      by_contra! hn
      have he : c = 0 ∨ c = 1 := by omega
      rcases he with he | he
      · rw [he, Nat.mul_zero] at hprod
        omega
      · rw [he, Nat.mul_one] at hprod
        exact hprime (hprod ▸ hqp)
    by_contra hn
    let p := c.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ c := Nat.minFac_dvd _
    have hpne : p ≠ 2 := fun he => hn (he ▸ hpd)
    have hps : p ∣ s := hprod ▸ dvd_mul_of_dvd_right hpd q
    have hnle : p ≤ q := hlarge p hp hps
    have hp₂ := hp.two_le
    omega
  · have hnot : ¬ 2 ∣ q := by
      intro hdiv
      rcases (Nat.dvd_prime hqp).mp hdiv with h | h
      · omega
      · exact hq h.symm
    rw [← hprod] at h
    exact (Nat.prime_two.dvd_mul.mp h).resolve_left hnot

private lemma even_orbit (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ha₂ : 2 ∣ a) (hb₂ : 2 ∣ b) :
    EventuallyPeriodic a b := by
  have all (i : ℕ) :
      2 ∣ term a b i ∧ 2 ∣ term a b (i + 1) ∧ max (term a b i) (term a b (i + 1)) ≤ max a b := by
    induction i with
    | zero => exact ⟨ha₂, hb₂, le_rfl⟩
    | succ i ih =>
      let x := term a b i
      let y := term a b (i + 1)
      let s := x + y
      let z := reduceSum s
      have hx := positive_term a b i ha hb
      have hy := positive_term a b (i + 1) ha hb
      have hs₂ : 2 ∣ s := dvd_add ih.1 ih.2.1
      have hs : 2 < s := by
        have hx₂ := Nat.le_of_dvd hx ih.1
        have hy₂ := Nat.le_of_dvd hy ih.2.1
        dsimp [s, x, y]
        omega
      have hnp : ¬ s.Prime := by
        intro hp
        rcases (Nat.dvd_prime hp).mp hs₂ with h | h <;> omega
      have htwo := (composite_divisor s (by omega) hnp).1.two_le
      have he : stepDivisor s * z = s := (divisor_spec (by omega)).2
      have hbnd := Nat.mul_le_mul_right z htwo
      change 2 ∣ y ∧ 2 ∣ z ∧ max y z ≤ max a b
      refine ⟨ih.2.1, (reduceSum_even_iff s (by omega)).mpr hs₂, ?_⟩
      have h₁ : x ≤ max a b := (le_max_left _ _).trans ih.2.2
      have h₂ : y ≤ max a b := (le_max_right _ _).trans ih.2.2
      rw [he] at hbnd
      apply max_le h₂
      dsimp [s] at hbnd
      omega
  by_contra hn
  obtain ⟨N, high⟩ := eventually_high a b (1610 * max a b) hn
  exact (high N le_rfl).not_ge ((score_le _ _).trans (Nat.mul_le_mul_left _ (all N).2.2))

private lemma strict_step (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hne : ¬ (2 ∣ x ∧ 2 ∣ y)) (hnc : ¬ x.Coprime y) : reduceSum (x + y) < max x y := by
  let g := x.gcd y
  let p := g.minFac
  have hgn : g ≠ 1 := hnc
  have hp : p.Prime := Nat.minFac_prime hgn
  have hpd := Nat.minFac_dvd g
  have hpx := hpd.trans (Nat.gcd_dvd_left x y)
  have hpy := hpd.trans (Nat.gcd_dvd_right x y)
  have hne₂ : p ≠ 2 := fun e => hne ⟨e ▸ hpx, e ▸ hpy⟩
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hps := dvd_add hpx hpy
  have hn : ¬ (x + y).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp hps with e | e
    · omega
    · have hleft := Nat.le_of_dvd hx hpx
      omega
  have hq : 3 ≤ stepDivisor (x + y) := hp₃.trans ((composite_divisor _ (by omega) hn).2 p hp hps)
  let z := reduceSum (x + y)
  have hprod : stepDivisor (x + y) * z = x + y := (divisor_spec (by omega)).2
  have hbound := Nat.mul_le_mul_right z hq
  rw [hprod] at hbound
  have h₁ := le_max_left x y
  have h₂ := le_max_right x y
  change z < max x y
  omega

/-- Every orbit from positive seeds which are not both even reaches a
consecutive coprime pair. -/
theorem enters_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hseed : ¬ (2 ∣ a ∧ 2 ∣ b)) :
    ∃ i, (term a b i).Coprime (term a b (i + 1)) := by
  classical
  have oddEnough (i : ℕ) : ¬ (2 ∣ term a b i ∧ 2 ∣ term a b (i + 1)) := by
    induction i with
    | zero => exact hseed
    | succ i ih =>
      intro h
      have h₀ := positive_term a b i ha hb
      have h₁ := positive_term a b (i + 1) ha hb
      have hs := (reduceSum_even_iff (term a b i + term a b (i + 1)) (by omega)).mp h.2
      exact ih ⟨(Nat.dvd_add_iff_left h.1).mpr hs, h.1⟩
  by_contra hnone
  have descent (i : ℕ) : term a b (i + 2) < max (term a b i) (term a b (i + 1)) :=
    strict_step _ _ (positive_term a b i ha hb) (positive_term a b (i + 1) ha hb)
      (oddEnough i) (fun h => hnone ⟨i, h⟩)
  let M (i : ℕ) := max (term a b i) (term a b (i + 1))
  have hsome : ∃ m : ℕ, ∃ i, M i = m := ⟨M 0, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hsome
  have hmin : M i ≤ M (i + 2) := hi.trans_le (Nat.find_min' hsome ⟨i + 2, rfl⟩)
  have hmono : M (i + 1) ≤ M i := max_le (le_max_right _ _) (descent i).le
  have hlt : M (i + 2) < M i := max_lt (descent i) ((descent (i + 1)).trans_le hmono)
  exact hlt.not_ge hmin

private lemma lift_tail (a b i : ℕ) (h : EventuallyPeriodic (term a b i) (term a b (i + 1))) :
    EventuallyPeriodic a b := by
  obtain ⟨s, d, hd, hp⟩ := h
  refine ⟨i + s, d, hd, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ n)
  simpa only [shift, Nat.add_assoc] using hp k (by omega)

/-- The original statement is equivalent to eventual periodicity for positive
coprime seeds. -/
theorem target_iff_coprime : (type_of% @OMA.S_oeis_a117339.main) ↔
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → EventuallyPeriodic a b) := by
  constructor
  · exact fun h a b ha hb _ => h a b ha hb
  · intro h a b ha hb
    by_cases he : 2 ∣ a ∧ 2 ∣ b
    · exact even_orbit a b ha hb he.1 he.2
    · obtain ⟨i, hc⟩ := enters_coprime a b ha hb he
      exact lift_tail a b i (h _ _ (positive_term a b i ha hb) (positive_term a b (i + 1) ha hb) hc)

end A117339Seeds

end

-- oeis-a117339-shadow
section

/-!
# A contradiction for an indefinitely aligned large-divisor limit

The error compares the actual sequence with a rational comparison sequence.
At ordinary updates the error follows the same linear recurrence. When the
comparison update replaces a quotient by zero, the error in that coordinate
is a positive integer. If the negative errors decrease uniformly on these
updates and never increase between them, they eventually cannot offset a
positive integer. Exact sum alignment cannot then occur again.
-/

namespace A117339Shadow

private theorem error_after_positive_sum (error divisor : ℕ → ℚ) (reset : ℕ → Prop)
    (large : ∀ i, reset i → 1 ≤ error (i + 2))
    (ordinary : ∀ i, ¬ reset i → 0 < divisor i ∧ divisor i * error (i + 2) = error i + error (i + 1))
    (i : ℕ) (hs : 0 < error i + error (i + 1)) : 0 < error (i + 2) := by
  by_cases h : reset i
  · exact lt_of_lt_of_le (by decide) (large i h)
  · obtain ⟨hdiv, heq⟩ := ordinary i h
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hdiv.le hn
    rw [heq] at hz
    exact hs.not_ge hz

/-- If a reset is followed by another exact alignment, the error in its
carried coordinate is at most minus one. -/
theorem later_alignment_forces_negative_carry
    (error divisor : ℕ → ℚ) (reset aligned : ℕ → Prop)
    (large : ∀ i, reset i → 1 ≤ error (i + 2))
    (ordinary : ∀ i, ¬ reset i → 0 < divisor i ∧ divisor i * error (i + 2) = error i + error (i + 1))
    (aligned_sum : ∀ i, aligned i → error i + error (i + 1) = 0)
    (j n : ℕ) (rj : reset j) (hge : j + 2 ≤ n) (han : aligned n) : 1 ≤ -error (j + 1) := by
  by_contra! h
  have hcarry : -1 < error (j + 1) := by
    simpa only [neg_neg] using neg_lt_neg h
  have hout : 1 ≤ error (j + 2) := large j rj
  have hfirst : 0 < error (j + 1) + error (j + 2) := by
    have h := add_lt_add_of_lt_of_le hcarry hout
    simpa only [neg_add_cancel] using h
  have hnext := error_after_positive_sum error divisor reset large ordinary (j + 1) hfirst
  have tail (k : ℕ) : 0 < error (j + 2 + k) ∧ 0 < error (j + 2 + k + 1) := by
    induction k with
    | zero => exact ⟨lt_of_lt_of_le (by decide) hout, hnext⟩
    | succ k ih =>
      exact ⟨ih.2, error_after_positive_sum error divisor reset large ordinary (j + 2 + k)
        (add_pos ih.1 ih.2)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  exact (ne_of_gt (add_pos (tail k).1 (tail k).2)) (aligned_sum _ han)

/-- The cofactor from a single omitted quotient is bounded when alignment
expresses both the initial carried term and the sum over a common scale.
In the recurrence the omitted quotient equation, after clearing fixed
rational coefficients, supplies the divisibility hypothesis. -/
theorem aligned_cofactor_bound (a b c X D A B S R : ℕ)
    (coprime : a.Coprime b) (hD : 0 < D) (hR : 0 < R)
    (ha : D * a = A * X + B * c) (hs : D * (a + b) = S * X)
    (hdiv : c ∣ R * X) : c ≤ R * D := by
  let g := c.gcd X
  have hc : g ∣ c := Nat.gcd_dvd_left _ _
  have hx : g ∣ X := Nat.gcd_dvd_right _ _
  have hga : g ∣ D * a := ha ▸ dvd_add (dvd_mul_of_dvd_right hx A) (dvd_mul_of_dvd_right hc B)
  have hgs : g ∣ D * (a + b) := hs ▸ dvd_mul_of_dvd_right hx S
  rw [Nat.mul_add] at hgs
  have hgb := (Nat.dvd_add_iff_right hga).mpr hgs
  have hgD := Nat.dvd_gcd hga hgb
  rw [Nat.gcd_mul_left, show a.gcd b = 1 from coprime, Nat.mul_one] at hgD
  have hcg := Nat.dvd_gcd (Nat.dvd_mul_left c R) hdiv
  rw [Nat.gcd_mul_left] at hcg
  exact Nat.le_of_dvd (Nat.mul_pos hR hD) (hcg.trans (Nat.mul_dvd_mul_left R hgD))

open OMA.S_oeis_a117339 A117339FiveSmooth A117339Spacing A117339Seeds

private def coprimeModSix (i j : Fin 6) : Prop :=
  ¬ (i.val % 2 = 0 ∧ j.val % 2 = 0) ∧ ¬ (i.val % 3 = 0 ∧ j.val % 3 = 0)

private instance (i j : Fin 6) : Decidable (coprimeModSix i j) := by
  unfold coprimeModSix
  infer_instance

private theorem carry_table : ∀ i j t : Fin 6,
    coprimeModSix i j → coprimeModSix j t →
    (((i.val + j.val) % 6 = (2 * t.val) % 6 ∧ t.val % 2 = 0) ∨
      ((i.val + j.val) % 6 = (3 * t.val) % 6 ∧ (t.val % 2 = 0 ∨ t.val % 3 = 0))) →
    (weight j t).1 ≤ (weight i j).2 := by decide

private theorem coprime_residues (a b : ℕ) (h : a.Coprime b) : coprimeModSix (res a) (res b) := by
  have hg : a.gcd b = 1 := h
  have impossible (p : ℕ) (hp : 2 ≤ p) (ha : p ∣ a) (hb : p ∣ b) : False := by
    have hdiv := Nat.dvd_gcd ha hb
    rw [hg] at hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    omega
  constructor <;> intro h
  · change a % 6 % 2 = 0 ∧ b % 6 % 2 = 0 at h
    exact impossible 2 (by decide) (by omega) (by omega)
  · change a % 6 % 3 = 0 ∧ b % 6 % 3 = 0 at h
    exact impossible 3 (by decide) (by omega) (by omega)

private theorem quotient_coprime (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    y.Coprime (reduceSum (x + y)) := by
  have he := (divisor_spec (by omega : 2 ≤ x + y)).2
  exact Nat.Coprime.coprime_dvd_right
    ⟨stepDivisor (x + y), by rw [Nat.mul_comm]; exact he.symm⟩
    (Nat.coprime_add_self_right.mpr h.symm)

/-- Even at a smooth update the weight on the carried coordinate cannot grow. -/
theorem carried_weight_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    (weight (res b) (res (reduceSum (a + b)))).1 ≤ (weight (res a) (res b)).2 := by
  let s := a + b
  let c := reduceSum s
  let q := stepDivisor s
  let i := res a
  let j := res b
  let t := res c
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hprod : q * c = s := (divisor_spec hs).2
  have hmod := (Nat.add_mod a b 6).symm
  have hsum : (i.val + j.val) % 6 = s % 6 := hmod
  have hrem : (q % 6 * t.val) % 6 = s % 6 := by
    change (q % 6 * (c % 6)) % 6 = s % 6
    rw [← Nat.mul_mod, hprod]
  have forward (h : (i.val + j.val) % 6 = t.val) : (weight j t).1 ≤ (weight i j).2 := by
    have hineq := ((table i j t).2.1 h).1
    omega
  have backward (h : ((i.val + j.val) % 6 + t.val) % 6 = 0) : (weight j t).1 ≤ (weight i j).2 := by
    have hineq := ((table i j t).2.2 h).1
    omega
  change (weight j t).1 ≤ (weight i j).2
  by_cases hp : s.Prime
  · apply forward
    have h : c = s := if_pos hp
    exact hsum.trans (congrArg (fun n : ℕ => n % 6) h.symm)
  obtain ⟨hqp, hlargest⟩ := composite_divisor s hs hp
  have hcop' : b.Coprime c := quotient_coprime a b ha hb hcop
  by_cases h2 : q = 2
  · have hce : 2 ∣ c := (reduceSum_even_iff s hs).mpr ⟨c, h2 ▸ hprod.symm⟩
    apply carry_table i j t (coprime_residues _ _ hcop) (coprime_residues _ _ hcop')
    apply Or.inl
    have hm : q % 6 = 2 := by rw [h2]
    rw [hm] at hrem
    have ht : t.val % 2 = 0 := by change c % 6 % 2 = 0; omega
    exact ⟨hsum.trans hrem.symm, ht⟩
  by_cases h3 : q = 3
  · have hclass : 2 ∣ c ∨ 3 ∣ c := by
      by_contra! h
      have hc : c ≠ 1 := by
        intro h₁
        rw [h₁, Nat.mul_one] at hprod
        exact hp (hprod ▸ hqp)
      let p := c.minFac
      have hpp := Nat.minFac_prime hc
      have hpc : p ∣ c := Nat.minFac_dvd _
      have hps : p ∣ s := hprod ▸ dvd_mul_of_dvd_right hpc q
      have hle := hlargest p hpp hps
      have htwo := hpp.two_le
      have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with e | e
      · exact h.1 (e ▸ hpc)
      · exact h.2 (e ▸ hpc)
    apply carry_table i j t (coprime_residues _ _ hcop) (coprime_residues _ _ hcop')
    apply Or.inr
    have hm : q % 6 = 3 := by rw [h3]
    rw [hm] at hrem
    refine ⟨hsum.trans hrem.symm, ?_⟩
    change c % 6 % 2 = 0 ∨ c % 6 % 3 = 0
    omega
  have hclass : q % 6 = 1 ∨ q % 6 = 5 := by
    by_cases h5 : q = 5
    · exact Or.inr (by rw [h5])
    have h4 : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hqp)
    have ht := hqp.two_le
    exact primeRes q hqp (by omega)
  rcases hclass with h | h
  · apply forward
    rw [h] at hrem
    have ht := t.isLt
    omega
  · apply backward
    rw [h] at hrem
    have ht := t.isLt
    omega

private theorem fits_mono {v w : ℕ × ℕ} {d e : ℕ} (h : fits v w d) (hle : d ≤ e) : fits v w e := by
  refine ⟨h.1, h.2.trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))

private theorem rough_fit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (rough : ∃ p ∈ (a + b).primeFactorsList, 5 < p) :
    fits (weight (res a) (res b)) (weight (res b) (res (reduceSum (a + b)))) (stepDivisor (a + b)) := by
  let s := a + b
  let c := reduceSum s
  let q := stepDivisor s
  let i := res a
  let j := res b
  let t := res c
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hsum : (i.val + j.val) % 6 = s % 6 := (Nat.add_mod a b 6).symm
  obtain ⟨p, hpMem, hpp⟩ := rough
  have hbig : 5 < s := hpp.trans_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hpMem))
  change fits (weight i j) (weight j t) q
  by_cases hp : s.Prime
  · have hdiv : q = 1 := if_pos hp
    have hc : c = s := if_pos hp
    have ht : t.val = s % 6 := congrArg (fun n : ℕ => n % 6) hc
    rw [hdiv]
    exact (table i j t).1 ⟨hsum.trans ht.symm, by rw [ht]; exact primeRes s hp hbig⟩
  obtain ⟨hqPrime, hqMax⟩ := composite_divisor s hs hp
  have hqBig : 5 < q := hpp.trans_le (hqMax p (Nat.prime_of_mem_primeFactorsList hpMem)
    (Nat.dvd_of_mem_primeFactorsList hpMem))
  have hprod : q * c = s := (divisor_spec hs).2
  have hrem : (q % 6 * t.val) % 6 = s % 6 := by
    change (q % 6 * (c % 6)) % 6 = s % 6
    rw [← Nat.mul_mod, hprod]
  rcases primeRes q hqPrime hqBig with h | h
  · rw [h] at hrem
    exact fits_mono ((table i j t).2.1 (by have := t.isLt; omega)) (by omega)
  · rw [h] at hrem
    exact fits_mono ((table i j t).2.2 (by have := t.isLt; omega)) (by omega)

private theorem nat_nonneg_rat (n : ℕ) : (0 : ℚ) ≤ n := by
  exact_mod_cast Nat.zero_le n

private def weightScore (w : ℕ × ℕ) (x y : ℚ) : ℚ := max ((w.1 : ℚ) * x) ((w.2 : ℚ) * y)

set_option maxHeartbeats 3500000 in
theorem rational_box {v w : ℕ × ℕ} {d : ℕ} {x y z : ℚ}
    (hfit : fits v w d) (hv₁ : 0 < v.1) (hv₂ : 0 < v.2) (hd : 0 < d)
    (hy : 0 ≤ y) (hz : (d : ℚ) * z ≤ x + y) :
    10000 * weightScore w y z ≤ 9997 * weightScore v x y := by
  let C := weightScore v x y
  have ha : (v.1 : ℚ) * x ≤ C := le_max_left _ _
  have hb : (v.2 : ℚ) * y ≤ C := le_max_right _ _
  have hA : (10000 : ℚ) * w.1 ≤ 9997 * v.2 := by exact_mod_cast hfit.1
  have hB : (10000 : ℚ) * w.2 * ((v.1 : ℚ) + v.2) ≤ 9997 * d * v.1 * v.2 := by
    exact_mod_cast hfit.2
  have hcp : 0 < (d : ℚ) * ((v.1 : ℚ) * v.2) :=
    mul_pos (by exact_mod_cast hd) (mul_pos (by exact_mod_cast hv₁) (by exact_mod_cast hv₂))
  have hw : 0 ≤ (10000 : ℚ) * w.2 * ((v.1 : ℚ) * v.2) := by
    exact mul_nonneg (mul_nonneg (by decide) (nat_nonneg_rat _))
      (mul_nonneg (nat_nonneg_rat _) (nat_nonneg_rat _))
  have hC : 0 ≤ C := (mul_nonneg (nat_nonneg_rat _) hy).trans hb
  have left : 10000 * ((w.1 : ℚ) * y) ≤ 9997 * C := calc
    _ = (10000 * (w.1 : ℚ)) * y := by ring1
    _ ≤ (9997 * (v.2 : ℚ)) * y := mul_le_mul_of_nonneg_right hA hy
    _ = 9997 * ((v.2 : ℚ) * y) := by ring1
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by decide)
  have right : 10000 * ((w.2 : ℚ) * z) ≤ 9997 * C := by
    apply (mul_le_mul_iff_right₀ hcp).mp
    calc
      _ = (10000 * (w.2 : ℚ) * ((v.1 : ℚ) * v.2)) * ((d : ℚ) * z) := by ring1
      _ ≤ (10000 * (w.2 : ℚ) * ((v.1 : ℚ) * v.2)) * (x + y) := mul_le_mul_of_nonneg_left hz hw
      _ = (10000 * (w.2 : ℚ)) * ((v.2 : ℚ) * ((v.1 : ℚ) * x) + (v.1 : ℚ) * ((v.2 : ℚ) * y)) := by ring1
      _ ≤ (10000 * (w.2 : ℚ)) * ((v.2 : ℚ) * C + (v.1 : ℚ) * C) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left ha (nat_nonneg_rat _))
            (mul_le_mul_of_nonneg_left hb (nat_nonneg_rat _)))
          (mul_nonneg (by decide) (nat_nonneg_rat _))
      _ = (10000 * (w.2 : ℚ) * ((v.1 : ℚ) + v.2)) * C := by ring1
      _ ≤ (9997 * (d : ℚ) * v.1 * v.2) * C := mul_le_mul_of_nonneg_right hB hC
      _ = _ := by ring1
  change 10000 * max ((w.1 : ℚ) * y) ((w.2 : ℚ) * z) ≤ 9997 * C
  rcases le_total ((w.1 : ℚ) * y) ((w.2 : ℚ) * z) with h | h
  · simpa only [max_eq_right h] using right
  · simpa only [max_eq_left h] using left

private def negative (x : ℚ) : ℚ := max 0 (-x)

private theorem negative_nonneg (x : ℚ) : 0 ≤ negative x := le_max_left _ _

private theorem negative_eq_zero {x : ℚ} (h : 0 ≤ x) : negative x = 0 :=
  max_eq_left (neg_nonpos.mpr h)

private theorem negative_step (d x y z : ℚ) (h : d * z = x + y) :
    d * negative z ≤ negative x + negative y := by
  by_cases hz : 0 ≤ z
  · rw [negative_eq_zero hz, mul_zero]
    exact add_nonneg (negative_nonneg _) (negative_nonneg _)
  have hn : negative z = -z := max_eq_right (neg_nonneg.mpr (le_of_not_ge hz))
  rw [hn, mul_neg, h, neg_add]
  exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Calibrated height of the negative part of the two comparison errors. -/
def negativeHeight (a b : ℕ) (x y : ℚ) : ℚ :=
  weightScore (weight (res a) (res b)) (negative x) (negative y)

theorem negativeHeight_nonneg (a b : ℕ) (x y : ℚ) : 0 ≤ negativeHeight a b x y :=
  (mul_nonneg (nat_nonneg_rat _) (negative_nonneg x)).trans (le_max_left _ _)

theorem negativeHeight_controls_second (a b : ℕ) (x y : ℚ) :
    -y ≤ negativeHeight a b x y := by
  have one : (1 : ℚ) ≤ (weight (res a) (res b)).2 := by
    exact_mod_cast Nat.succ_le_of_lt (limits (res a) (res b)).2.1
  calc
    -y ≤ negative y := le_max_right _ _
    _ = 1 * negative y := (one_mul _).symm
    _ ≤ (weight (res a) (res b)).2 * negative y :=
      mul_le_mul_of_nonneg_right one (negative_nonneg y)
    _ ≤ _ := le_max_right _ _

/-- A rough update contracts the negative height, whether the shadow
keeps the actual divisor or omits its positive quotient. -/
theorem negativeHeight_rough_decreases {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (rough : ∃ p ∈ (a + b).primeFactorsList, 5 < p) {x y z : ℚ}
    (step : (stepDivisor (a + b) : ℚ) * z = x + y ∨ 0 ≤ z) :
    10000 * negativeHeight b (reduceSum (a + b)) y z ≤
      9997 * negativeHeight a b x y := by
  have positive := limits (res a) (res b)
  apply rational_box (rough_fit a b ha hb rough) positive.1 positive.2.1
    (divisor_spec (by omega : 2 ≤ a + b)).1 (negative_nonneg y)
  rcases step with step | reset
  · exact negative_step _ _ _ _ step
  · rw [negative_eq_zero reset, mul_zero]
    exact add_nonneg (negative_nonneg x) (negative_nonneg y)

/-- At an exact alignment the next error is zero. Only the carried
negative coordinate remains, and its weight does not grow. -/
theorem negativeHeight_zero_output_decreases {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (x y : ℚ) :
    negativeHeight b (reduceSum (a + b)) y 0 ≤ negativeHeight a b x y := by
  have carried : ((weight (res b) (res (reduceSum (a + b)))).1 : ℚ) ≤
      ((weight (res a) (res b)).2 : ℚ) := by
    exact_mod_cast carried_weight_le a b ha hb coprime
  change max _ (((weight (res b) (res (reduceSum (a + b)))).2 : ℚ) * negative 0) ≤ _
  rw [negative_eq_zero le_rfl, mul_zero]
  exact max_le ((mul_le_mul_of_nonneg_right carried (negative_nonneg y)).trans (le_max_right _ _))
    (negativeHeight_nonneg a b x y)

end A117339Shadow

end

-- oeis-a117339-alignment
section

/-!
# Exact alignments in finite comparison windows for A117339

A comparison error follows the ordinary linear recurrence until a reset
introduces a positive second coordinate. The arguments here concern only
finite windows and do not assume that different windows have identical errors.
-/

namespace A117339Alignment

/-- The errors follow the ordinary recurrence at every index in
the half-open interval `[start, stop)`. -/
def OrdinaryOn (error divisor : ℕ → ℚ) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop →
    0 < divisor i ∧ divisor i * error (i + 2) = error i + error (i + 1)

private theorem ordinary_output_pos {d x y z : ℚ} (positive : 0 < d)
    (step : d * z = x + y) (sum : 0 < x + y) : 0 < z :=
  pos_of_mul_pos_right (step.symm ▸ sum) positive.le

private theorem aligned_ordinary_output_zero {d x y z : ℚ} (positive : 0 < d)
    (step : d * z = x + y) (aligned : x + y = 0) : z = 0 :=
  (mul_eq_zero.mp (step.trans aligned)).resolve_left positive.ne'

/-- An ordinary update cannot send a nonzero error pair to zero. -/
theorem nonzero_on_ordinary_run (error divisor : ℕ → ℚ) {start stop : ℕ}
    (ordered : start ≤ stop) (ordinary : OrdinaryOn error divisor start stop)
    (nonzero : ¬ (error start = 0 ∧ error (start + 1) = 0)) :
    ¬ (error stop = 0 ∧ error (stop + 1) = 0) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction len with
  | zero => simpa using nonzero
  | succ len ih =>
    have earlier := ih (by omega) (fun i hlo hhi => ordinary i hlo (by omega))
    obtain ⟨_, step⟩ := ordinary (start + len) (by omega) (by omega)
    intro h
    have hy : error (start + len + 1) = 0 := h.1
    have hz : error (start + len + 2) = 0 := h.2
    rw [hy, hz, mul_zero, add_zero] at step
    exact earlier ⟨step.symm, hy⟩

theorem positive_sum_on_interval (error : ℕ → ℚ) {start stop : ℕ}
    (ordered : start ≤ stop) (second : 0 ≤ error (start + 1))
    (sum : 0 < error start + error (start + 1))
    (updates : ∀ i, start ≤ i → i < stop → 0 < error i + error (i + 1) → 0 < error (i + 2)) :
    0 < error stop + error (stop + 1) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le ordered
  have phase (j : ℕ) (hj : j ≤ len) :
      0 ≤ error (start + j + 1) ∧ 0 < error (start + j) + error (start + j + 1) := by
    induction j with
    | zero => simpa using And.intro second sum
    | succ j ih =>
      obtain ⟨carry, oldSum⟩ := ih (by omega)
      have newTerm := updates (start + j) (by omega) (by omega) oldSum
      exact ⟨newTerm.le, add_pos_of_nonneg_of_pos carry newTerm⟩
  exact (phase len le_rfl).2

/-- An aligned nonzero pair has a negative second error if another
alignment follows and updates preserve positivity after a positive sum. -/
theorem aligned_second_negative (error divisor : ℕ → ℚ) {i j : ℕ}
    (ordered : i < j) (ordinary : 0 < divisor i ∧
      divisor i * error (i + 2) = error i + error (i + 1))
    (nonzero : ¬ (error i = 0 ∧ error (i + 1) = 0))
    (first : error i + error (i + 1) = 0)
    (later : error j + error (j + 1) = 0)
    (updates : ∀ k, i < k → k < j → 0 < error k + error (k + 1) → 0 < error (k + 2)) :
    error (i + 1) < 0 := by
  apply lt_of_not_ge
  intro hcarry
  have hne : error (i + 1) ≠ 0 := by
    intro hz
    have hx := first
    rw [hz, add_zero] at hx
    exact nonzero ⟨hx, hz⟩
  have hpos : 0 < error (i + 1) := lt_of_le_of_ne hcarry hne.symm
  have hz := aligned_ordinary_output_zero ordinary.1 ordinary.2 first
  have nextSum : 0 < error (i + 1) + error (i + 2) := by simpa [hz] using hpos
  have laterPos := positive_sum_on_interval error (Nat.succ_le_of_lt ordered) hz.ge
    nextSum (fun k hki hkj => updates k (by omega) hkj)
  exact laterPos.ne' later

/-- Once a run of ordinary updates begins at a nonzero error pair, it
cannot contain two exact alignments. -/
theorem no_two_alignments_in_ordinary_run (error divisor : ℕ → ℚ) {start i j : ℕ}
    (start_le : start ≤ i) (ordered : i < j)
    (ordinary : OrdinaryOn error divisor start j)
    (nonzero : ¬ (error start = 0 ∧ error (start + 1) = 0))
    (first : error i + error (i + 1) = 0) (later : error j + error (j + 1) = 0) :
    False := by
  have live := nonzero_on_ordinary_run error divisor start_le
    (fun k hlo hhi => ordinary k hlo (hhi.trans ordered)) nonzero
  have secondNeg := aligned_second_negative error divisor ordered (ordinary i start_le ordered)
    live first later (fun k hki hkj hs => by
      obtain ⟨hp, he⟩ := ordinary k (start_le.trans hki.le) hkj
      exact ordinary_output_pos hp he hs)
  let flipped := fun k => -error k
  have flippedOrd : OrdinaryOn flipped divisor start j := by
    intro k hlo hhi
    obtain ⟨hp, he⟩ := ordinary k hlo hhi
    refine ⟨hp, ?_⟩
    change divisor k * (-error (k + 2)) = -error k + -error (k + 1)
    rw [mul_neg, he]
    ring1
  have flipLive : ¬ (flipped i = 0 ∧ flipped (i + 1) = 0) := by
    simpa [flipped] using live
  have flipFirst : flipped i + flipped (i + 1) = 0 := by
    change -error i + -error (i + 1) = 0
    calc
      _ = -(error i + error (i + 1)) := by ring1
      _ = 0 := by rw [first, neg_zero]
  have flipLater : flipped j + flipped (j + 1) = 0 := by
    change -error j + -error (j + 1) = 0
    calc
      _ = -(error j + error (j + 1)) := by ring1
      _ = 0 := by rw [later, neg_zero]
  have flipSecondNeg := aligned_second_negative flipped divisor ordered
    (flippedOrd i start_le ordered) flipLive flipFirst flipLater
    (fun k hki hkj hs => by
      obtain ⟨hp, he⟩ := flippedOrd k (start_le.trans hki.le) hkj
      exact ordinary_output_pos hp he hs)
  exact flipSecondNeg.not_ge (neg_nonneg.mpr secondNeg.le)

private theorem ordinary_previous_pos {d x y z : ℚ} (positive : 0 < d)
    (step : d * z = x + y) (current : y < 0) (next : 0 < z) : 0 < x := by
  have sum : 0 < x + y := step ▸ mul_pos positive next
  exact lt_of_not_ge (fun hx => sum.not_ge (add_nonpos hx current.le))

private theorem ordinary_previous_neg {d x y z : ℚ} (positive : 0 < d)
    (step : d * z = x + y) (current : 0 < y) (next : z < 0) : x < 0 := by
  have sum : x + y < 0 := step ▸ mul_neg_of_pos_of_neg positive next
  exact lt_of_not_ge (fun hx => sum.not_ge (add_nonneg hx current.le))

/-- An ordinary run that starts with a positive second error and ends at
an alignment with a negative second error has odd length. The signs
alternate when the ordinary recurrence is read backwards. -/
theorem odd_ordinary_run_to_alignment (error divisor : ℕ → ℚ) (start len : ℕ)
    (ordinary : OrdinaryOn error divisor start (start + len))
    (positive : 0 < error (start + 1))
    (negative : error (start + len + 1) < 0)
    (aligned : error (start + len) + error (start + len + 1) = 0) :
    len % 2 = 1 := by
  have finalFirst : 0 < error (start + len) := by
    have h : error (start + len) + error (start + len + 1) <
        error (start + len) + 0 := add_lt_add_of_le_of_lt le_rfl negative
    simpa only [aligned, add_zero] using h
  have backwards (k : ℕ) (hk : k ≤ len) :
      if k % 2 = 0 then
        0 < error (start + (len - k)) ∧ error (start + (len - k) + 1) < 0
      else error (start + (len - k)) < 0 ∧ 0 < error (start + (len - k) + 1) := by
    induction k with
    | zero => simpa using And.intro finalFirst negative
    | succ k ih =>
      let j := start + (len - (k + 1))
      have atPrev : start + (len - k) = j + 1 := by dsimp [j]; omega
      obtain ⟨hd, hs⟩ := ordinary j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have previous := ih (by omega)
      rw [atPrev] at previous
      by_cases even : k % 2 = 0
      · have notEven : (k + 1) % 2 ≠ 0 := by omega
        rw [if_pos even] at previous
        rw [if_neg notEven]
        exact ⟨ordinary_previous_neg hd hs previous.1 previous.2, previous.1⟩
      · have nextEven : (k + 1) % 2 = 0 := by omega
        rw [if_neg even] at previous
        rw [if_pos nextEven]
        exact ⟨ordinary_previous_pos hd hs previous.1 previous.2, previous.1⟩
  by_contra! h
  have even : len % 2 = 0 := by omega
  have signs := backwards len le_rfl
  simp only [even, if_true, Nat.sub_self, Nat.add_zero] at signs
  exact signs.2.not_ge positive.le

private theorem scaled_to_nat_num (x : ℚ) (hx : 0 ≤ x) :
    (x.den : ℚ) * x = (x.num.toNat : ℚ) := by
  have hDen : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hNum : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)]
  calc
    (x.den : ℚ) * x = x * (x.den : ℚ) := mul_comm _ _
    _ = (x.num : ℚ) := ((div_eq_iff hDen).mp (Rat.num_div_den x)).symm
    _ = (x.num.toNat : ℚ) := hNum.symm

private theorem common_denominator (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ D A B : ℕ, 0 < D ∧ (D : ℚ) * x = (A : ℚ) ∧ (D : ℚ) * y = (B : ℚ) := by
  refine ⟨x.den * y.den, y.den * x.num.toNat, x.den * y.num.toNat,
    Nat.mul_pos x.den_pos y.den_pos, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, mul_comm (x.den : ℚ), mul_assoc, scaled_to_nat_num x hx]
  · rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, scaled_to_nat_num y hy]

/-- When the aligned error and the reset equation have fixed rational
coefficients, the omitted quotient is bounded uniformly over the actual
coprime integer pairs. -/
theorem cofactor_bound_of_rational_coefficients (alpha lambda gamma theta : ℚ)
    (hAlpha : 0 ≤ alpha) (hLambda : 0 ≤ lambda) (hGamma : 0 < gamma) (hTheta : 0 ≤ theta) :
    ∃ C : ℕ, ∀ a b c X q : ℕ, a.Coprime b → a + b = X →
      (a : ℚ) = alpha * (X : ℚ) + lambda * (c : ℚ) →
      (q : ℚ) * (c : ℚ) = gamma * (X : ℚ) - theta * (c : ℚ) → c ≤ C := by
  obtain ⟨D, A, B, hD, eAlpha, eLambda⟩ := common_denominator alpha lambda hAlpha hLambda
  obtain ⟨L, R, T, hL, eGamma, eTheta⟩ := common_denominator gamma theta hGamma.le hTheta
  have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
  have hR : 0 < R := by
    have hRQ : (0 : ℚ) < R := eGamma ▸ mul_pos hLQ hGamma
    exact_mod_cast hRQ
  refine ⟨R * D, fun a b c X q cop sum first reset => ?_⟩
  have start : D * a = A * X + B * c := by
    have h : (D : ℚ) * (a : ℚ) = (A : ℚ) * (X : ℚ) + (B : ℚ) * (c : ℚ) := by
      rw [first, mul_add, ← mul_assoc (D : ℚ) alpha, ← mul_assoc (D : ℚ) lambda, eAlpha, eLambda]
    exact_mod_cast h
  have dvd : c ∣ R * X := by
    have eq : (L : ℚ) * (q : ℚ) * (c : ℚ) + (T : ℚ) * (c : ℚ) = (R : ℚ) * (X : ℚ) := by
      rw [mul_assoc (L : ℚ) (q : ℚ), reset, mul_sub, ← mul_assoc (L : ℚ) gamma,
        ← mul_assoc (L : ℚ) theta, eGamma, eTheta, sub_add_cancel]
    have eqNat : L * q * c + T * c = R * X := by exact_mod_cast eq
    refine ⟨L * q + T, ?_⟩
    rw [Nat.mul_comm c, Nat.add_mul, eqNat]
  exact A117339Shadow.aligned_cofactor_bound a b c X D A B D R cop hD hR start
    (congrArg (D * ·) sum) dvd

/-- The error at the first alignment is uniformly bounded when the two
exact alignments are linked by the ordinary runs and a single reset.
The ordinary runs supply the fixed rational coefficients in the hypotheses. -/
theorem error_bound_of_single_reset_coefficients (alpha A P Q gamma beta : ℚ)
    (hAlpha : 0 ≤ alpha) (hA : 0 ≤ A) (hP : 0 < P) (hQ : 0 < Q)
    (hGamma : 0 < gamma) (hBeta : 0 ≤ beta) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (a b c X q : ℕ) (v : ℚ), a.Coprime b → a + b = X →
      0 < c →
      (a : ℚ) = alpha * (X : ℚ) + v →
      P * (A * v) = Q * (c : ℚ) →
      (q : ℚ) * (c : ℚ) = gamma * (X : ℚ) - beta * v → v ≤ C := by
  by_cases hAz : A = 0
  · refine ⟨0, le_rfl, fun a b c X q v _ _ hc _ eq _ => ?_⟩
    have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
    rw [hAz, zero_mul, mul_zero] at eq
    exact False.elim ((mul_pos hQ hcQ).ne' eq.symm)
  · have hAp := lt_of_le_of_ne hA (fun hz => hAz hz.symm)
    let lambda := Q / (P * A)
    have lambda_nonneg : 0 ≤ lambda := (div_pos hQ (mul_pos hP hAp)).le
    obtain ⟨C, bound⟩ := cofactor_bound_of_rational_coefficients alpha lambda gamma (beta * lambda)
      hAlpha lambda_nonneg hGamma (mul_nonneg hBeta lambda_nonneg)
    refine ⟨lambda * (C : ℚ), mul_nonneg lambda_nonneg (by exact_mod_cast Nat.zero_le C),
      fun a b c X q v cop sum _ first eq reset => ?_⟩
    have vEq : v = lambda * (c : ℚ) := by
      unfold lambda
      rw [div_mul_eq_mul_div₀]
      apply (eq_div_iff (mul_pos hP hAp).ne').mpr
      rw [mul_comm v, mul_assoc]
      exact eq
    have cbound := bound a b c X q cop sum (vEq ▸ first) (by rw [reset, vEq, mul_assoc])
    rw [vEq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cbound) lambda_nonneg

private theorem height_le_of_between (height : ℕ → ℚ) {start stop : ℕ}
    (monotone : ∀ i, start ≤ i → i < stop → height (i + 1) ≤ height i)
    {j k : ℕ} (hstart : start ≤ j) (ordered : j ≤ k) (hstop : k ≤ stop) :
    height k ≤ height j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (monotone (j + n) (by omega) (by omega)).trans (ih (by omega) (by omega))

/-- Every reset sufficiently before the last aligned sum spends at least
three units of the initial negative-error height scaled by 10000.
The monotonicity and contraction hypotheses concern only the finite window. -/
theorem finite_aligned_reset_budget (error divisor height : ℕ → ℚ) (reset : ℕ → Prop)
    (reset_output : ∀ i, reset i → 1 ≤ error (i + 2))
    (ordinary : ∀ i, ¬ reset i →
      0 < divisor i ∧ divisor i * error (i + 2) = error i + error (i + 1))
    {start stop count : ℕ}
    (nonnegative : ∀ i, 0 ≤ height i)
    (control : ∀ i, -error (i + 1) ≤ height i)
    (monotone : ∀ i, start ≤ i → i < stop → height (i + 1) ≤ height i)
    (contraction : ∀ i, start ≤ i → i < stop → reset i →
      10000 * height (i + 1) ≤ 9997 * height i)
    (aligned : error stop + error (stop + 1) = 0) (resets : ℕ → ℕ)
    (increasing : ∀ k, k + 1 < count → resets k < resets (k + 1))
    (positions : ∀ k < count, start ≤ resets k ∧ resets k + 2 ≤ stop ∧ reset (resets k)) :
    3 * (count : ℚ) ≤ 10000 * height start := by
  have drop (k : ℕ) (hk : k < count) : 10000 * height (resets k + 1) + 3 ≤
      10000 * height (resets k) := by
    obtain ⟨hlo, hhi, hr⟩ := positions k hk
    have carry := A117339Shadow.later_alignment_forces_negative_carry error divisor reset
      (fun i => i = stop) reset_output ordinary
      (fun i hi => by rw [hi]; exact aligned) (resets k) stop hr hhi rfl
    have hheight : 1 ≤ height (resets k) := carry.trans (control _)
    calc
      _ ≤ 9997 * height (resets k) + 3 :=
        add_le_add (contraction (resets k) hlo (by omega) hr) le_rfl
      _ ≤ 9997 * height (resets k) + 3 * height (resets k) := by
        have scaled := mul_le_mul_of_nonneg_left hheight (by decide : (0 : ℚ) ≤ 3)
        rw [mul_one] at scaled
        exact add_le_add le_rfl scaled
      _ = _ := by ring1
  have addDrops (k : ℕ) (hk : k < count) :
      10000 * height (resets k + 1) + 3 * ((k + 1 : ℕ) : ℚ) ≤ 10000 * height start := by
    induction k with
    | zero =>
      have hmono := height_le_of_between height monotone le_rfl (positions 0 hk).1
        (by have := (positions 0 hk).2.1; omega)
      rw [Nat.cast_one, mul_one]
      exact (drop 0 hk).trans (mul_le_mul_of_nonneg_left hmono (by decide))
    | succ k ih =>
      have hbetween : height (resets (k + 1)) ≤ height (resets k + 1) :=
        height_le_of_between height monotone
          (by have := (positions k (by omega)).1; omega)
          (increasing k hk) (by have := (positions (k + 1) hk).2.1; omega)
      rw [Nat.cast_succ]
      calc
        _ = (10000 * height (resets (k + 1) + 1) + 3) + 3 * ((k + 1 : ℕ) : ℚ) := by ring1
        _ ≤ 10000 * height (resets (k + 1)) + 3 * ((k + 1 : ℕ) : ℚ) :=
          add_le_add (drop (k + 1) hk) le_rfl
        _ ≤ 10000 * height (resets k + 1) + 3 * ((k + 1 : ℕ) : ℚ) :=
          add_le_add (mul_le_mul_of_nonneg_left hbetween (by decide)) le_rfl
        _ ≤ _ := ih (by omega)
  cases count with
  | zero =>
    simpa using mul_nonneg (by decide : (0 : ℚ) ≤ 10000) (nonnegative start)
  | succ count =>
    have h := mul_nonneg (by decide : (0 : ℚ) ≤ 10000) (nonnegative (resets count + 1))
    exact (le_add_of_nonneg_left h).trans (addDrops count (Nat.lt_succ_self count))

private def pullback (divisor : ℕ → ℚ) (row : ℚ × ℚ) : ℕ → ℕ → ℚ × ℚ
  | _, 0 => row
  | start, len + 1 =>
    let next := pullback divisor row (start + 1) len
    (next.2 / divisor start, next.1 + next.2 / divisor start)

private theorem pullback_eval (error divisor : ℕ → ℚ) (row : ℚ × ℚ)
    (start len : ℕ) (ordinary : OrdinaryOn error divisor start (start + len)) :
    (pullback divisor row start len).1 * error start +
      (pullback divisor row start len).2 * error (start + 1) =
      row.1 * error (start + len) + row.2 * error (start + len + 1) := by
  induction len generalizing start with
  | zero => simp [pullback]
  | succ len ih =>
    obtain ⟨hd, he⟩ := ordinary start le_rfl (by omega)
    have hout : error (start + 2) = (error start + error (start + 1)) / divisor start := by
      exact (eq_div_iff hd.ne').mpr (by rw [mul_comm]; exact he)
    let next := pullback divisor row (start + 1) len
    have transferred := ih (start + 1) (fun k hlo hhi => ordinary k (by omega) (by omega))
    have endpoint : start + 1 + len = start + (len + 1) := by omega
    rw [endpoint] at transferred
    change next.2 / divisor start * error start +
      (next.1 + next.2 / divisor start) * error (start + 1) = _
    calc
      _ = next.1 * error (start + 1) + next.2 * error (start + 2) := by
        rw [hout]
        ring1
      _ = _ := transferred

private theorem pullback_nonneg (divisor : ℕ → ℚ) (positive : ∀ k, 0 < divisor k)
    (row : ℚ × ℚ) (first : 0 ≤ row.1) (second : 0 ≤ row.2) (start len : ℕ) :
    0 ≤ (pullback divisor row start len).1 ∧ 0 ≤ (pullback divisor row start len).2 := by
  induction len generalizing start with
  | zero => exact ⟨first, second⟩
  | succ len ih =>
    have h := ih (start + 1)
    have scaled := div_nonneg h.2 (positive start).le
    exact ⟨scaled, add_nonneg h.1 scaled⟩

private theorem pullback_pos (divisor : ℕ → ℚ) (positive : ∀ k, 0 < divisor k)
    (row : ℚ × ℚ) (first : 0 < row.1) (second : 0 < row.2) (start len : ℕ) :
    0 < (pullback divisor row start len).1 ∧ 0 < (pullback divisor row start len).2 := by
  induction len generalizing start with
  | zero => exact ⟨first, second⟩
  | succ len ih =>
    have h := ih (start + 1)
    have scaled := div_pos h.2 (positive start)
    exact ⟨scaled, add_pos h.1 scaled⟩

/-- Two exact alignments joined by fixed ordinary runs and one reset give
an upper bound on the error at the first alignment, independent of the
coprime integer pair and the quotient at the reset. -/
theorem uniform_error_bound_between_alignments_with_one_reset
    (divisor : ℕ → ℚ) (positive : ∀ k, 0 < divisor k)
    (alpha : ℚ) (hAlpha : 0 ≤ alpha) (hAlphaOne : alpha ≤ 1)
    (i r j : ℕ) (before : i < r) (after : r < j) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (error shadow : ℕ → ℚ) (a b c X q : ℕ),
      a.Coprime b → a + b = X → 0 < c →
      (a : ℚ) = shadow i + error i →
      shadow i = alpha * (X : ℚ) →
      shadow (i + 1) = (1 - alpha) * (X : ℚ) →
      OrdinaryOn error divisor i r → OrdinaryOn shadow divisor i r →
      OrdinaryOn error divisor (r + 1) j →
      error i + error (i + 1) = 0 → error j + error (j + 1) = 0 →
      error (r + 2) = (c : ℚ) →
      (q : ℚ) * (c : ℚ) = (shadow r + shadow (r + 1)) + (error r + error (r + 1)) →
      error i ≤ C := by
  let lenBefore := r - (i + 1)
  let lenAfter := j - (r + 1)
  have endBefore : i + 1 + lenBefore = r := Nat.add_sub_of_le (Nat.succ_le_of_lt before)
  have endAfter : r + 1 + lenAfter = j := Nat.add_sub_of_le (Nat.succ_le_of_lt after)
  have endShadow : i + (r - i) = r := Nat.add_sub_of_le before.le
  let carryRow := pullback divisor (0, 1) (i + 1) lenBefore
  let sumRow := pullback divisor (1, 1) (i + 1) lenBefore
  let afterRow := pullback divisor (1, 1) (r + 1) lenAfter
  let shadowRow := pullback divisor (1, 1) i (r - i)
  let gamma := shadowRow.1 * alpha + shadowRow.2 * (1 - alpha)
  have carryNonneg : 0 ≤ carryRow.1 :=
    (pullback_nonneg divisor positive (0, 1) (by decide) (by decide) _ _).1
  have sumNonneg : 0 ≤ sumRow.1 :=
    (pullback_nonneg divisor positive (1, 1) (by decide) (by decide) _ _).1
  have afterPos : 0 < afterRow.1 ∧ 0 < afterRow.2 :=
    pullback_pos divisor positive (1, 1) (by decide) (by decide) _ _
  have shadowPos : 0 < shadowRow.1 ∧ 0 < shadowRow.2 :=
    pullback_pos divisor positive (1, 1) (by decide) (by decide) _ _
  have gammaPos : 0 < gamma := by
    dsimp [gamma]
    by_cases h : alpha = 0
    · simpa [h] using shadowPos.2
    · exact add_pos_of_pos_of_nonneg
        (mul_pos shadowPos.1 (lt_of_le_of_ne hAlpha (fun hz => h hz.symm)))
        (mul_nonneg shadowPos.2.le (sub_nonneg.mpr hAlphaOne))
  obtain ⟨C, hC, bound⟩ := error_bound_of_single_reset_coefficients alpha carryRow.1
    afterRow.1 afterRow.2 gamma sumRow.1 hAlpha carryNonneg afterPos.1 afterPos.2 gammaPos sumNonneg
  refine ⟨C, hC, fun error shadow a b c X q cop sum cPos first shFirst shSecond
    errOrd shOrd errAfter alignFirst alignLast resetOut resetEq => ?_⟩
  have stepFirst := errOrd i le_rfl before
  have zero := aligned_ordinary_output_zero stepFirst.1 stepFirst.2 alignFirst
  have secondErr : error (i + 1) = -error i := by
    calc
      error (i + 1) = (error i + error (i + 1)) - error i := by ring1
      _ = -error i := by rw [alignFirst, zero_sub]
  have ordBefore : OrdinaryOn error divisor (i + 1) (i + 1 + lenBefore) := by
    rw [endBefore]
    exact fun k hki hkr => errOrd k (by omega) hkr
  have carrier : error (r + 1) = -(carryRow.1 * error i) := by
    have eq := pullback_eval error divisor (0, 1) (i + 1) lenBefore ordBefore
    change carryRow.1 * error (i + 1) + carryRow.2 * error (i + 2) =
      (0 : ℚ) * error (i + 1 + lenBefore) + 1 * error (i + 1 + lenBefore + 1) at eq
    rw [endBefore, secondErr, zero, mul_zero, add_zero, zero_mul, zero_add, one_mul, mul_neg] at eq
    exact eq.symm
  have errorSum : error r + error (r + 1) = -(sumRow.1 * error i) := by
    have eq := pullback_eval error divisor (1, 1) (i + 1) lenBefore ordBefore
    change sumRow.1 * error (i + 1) + sumRow.2 * error (i + 2) =
      (1 : ℚ) * error (i + 1 + lenBefore) + 1 * error (i + 1 + lenBefore + 1) at eq
    rw [endBefore, secondErr, zero, mul_zero, add_zero, one_mul, one_mul, mul_neg] at eq
    exact eq.symm
  have newAlign : afterRow.1 * (carryRow.1 * error i) = afterRow.2 * (c : ℚ) := by
    have eq := pullback_eval error divisor (1, 1) (r + 1) lenAfter
      (by simpa only [endAfter] using errAfter)
    change afterRow.1 * error (r + 1) + afterRow.2 * error (r + 2) =
      (1 : ℚ) * error (r + 1 + lenAfter) + 1 * error (r + 1 + lenAfter + 1) at eq
    rw [endAfter, carrier, resetOut, one_mul, one_mul, alignLast, mul_neg] at eq
    apply sub_eq_zero.mp
    calc
      afterRow.1 * (carryRow.1 * error i) - afterRow.2 * (c : ℚ) =
          -(-(afterRow.1 * (carryRow.1 * error i)) + afterRow.2 * (c : ℚ)) := by ring1
      _ = 0 := by rw [eq, neg_zero]
  have shadowSum : shadow r + shadow (r + 1) = gamma * (X : ℚ) := by
    have eq := pullback_eval shadow divisor (1, 1) i (r - i)
      (by simpa only [endShadow] using shOrd)
    change shadowRow.1 * shadow i + shadowRow.2 * shadow (i + 1) =
      (1 : ℚ) * shadow (i + (r - i)) + 1 * shadow (i + (r - i) + 1) at eq
    rw [endShadow, shFirst, shSecond, one_mul, one_mul] at eq
    rw [← eq]
    dsimp [gamma]
    ring1
  apply bound a b c X q (error i) cop sum cPos
  · simpa only [shFirst] using first
  · exact newAlign
  · rw [resetEq, shadowSum, errorSum, sub_eq_add_neg]

/-- One finite error window equipped with the negative-height inequalities
and an increasing list of reset positions before its final alignment. -/
structure WeightedAlignedWindow (reset : ℕ → Prop) (start count : ℕ) where
  stop : ℕ
  error : ℕ → ℚ
  divisor : ℕ → ℚ
  height : ℕ → ℚ
  resets : ℕ → ℕ
  reset_output : ∀ i, i < stop → reset i → 1 ≤ error (i + 2)
  ordinary : ∀ i, i < stop → ¬ reset i →
    0 < divisor i ∧ divisor i * error (i + 2) = error i + error (i + 1)
  nonnegative : ∀ i, 0 ≤ height i
  control : ∀ i ≤ stop, -error (i + 1) ≤ height i
  monotone : ∀ i, start ≤ i → i < stop → height (i + 1) ≤ height i
  contraction : ∀ i, start ≤ i → i < stop → reset i →
    10000 * height (i + 1) ≤ 9997 * height i
  aligned : error stop + error (stop + 1) = 0
  increasing : ∀ k, k + 1 < count → resets k < resets (k + 1)
  positions : ∀ k < count, start ≤ resets k ∧ resets k + 2 ≤ stop ∧ reset (resets k)

theorem WeightedAlignedWindow.reset_budget {reset : ℕ → Prop} {start count : ℕ}
    (window : WeightedAlignedWindow reset start count) :
    3 * (count : ℚ) ≤ 10000 * window.height start := by
  -- The auxiliary extension makes every update after the window a reset,
  -- so the existing negative-carry lemma uses no tail from the given window.
  let error : ℕ → ℚ := fun i => if i ≤ window.stop + 1 then window.error i else 1
  let extendedReset : ℕ → Prop := fun i => window.stop ≤ i ∨ reset i
  have inside (i : ℕ) (hi : i ≤ window.stop + 1) : error i = window.error i := by
    simp [error, hi]
  have outside (i : ℕ) (hi : window.stop + 1 < i) : error i = 1 := by
    simp [error, not_le_of_gt hi]
  refine finite_aligned_reset_budget error window.divisor window.height extendedReset
    ?_ ?_ (start := start) (stop := window.stop) (count := count)
    window.nonnegative ?_ window.monotone ?_ ?_ window.resets window.increasing ?_
  · intro i ri
    rcases ri with past | localReset
    · rw [outside _ (by omega)]
    · by_cases h : i < window.stop
      · rw [inside _ (by omega)]
        exact window.reset_output i h localReset
      · rw [outside _ (by omega)]
  · intro i ri
    have hi : i < window.stop := by
      by_contra! past
      exact ri (Or.inl past)
    obtain ⟨positive, step⟩ := window.ordinary i hi (fun hr => ri (Or.inr hr))
    refine ⟨positive, ?_⟩
    rw [inside i (by omega), inside (i + 1) (by omega), inside (i + 2) (by omega)]
    exact step
  · intro i
    by_cases h : i ≤ window.stop
    · rw [inside _ (by omega)]
      exact window.control i h
    · rw [outside _ (by omega)]
      exact le_trans (by decide : -(1 : ℚ) ≤ 0) (window.nonnegative i)
  · intro i hs hi hr
    exact window.contraction i hs hi (hr.resolve_left (not_le_of_gt hi))
  · rw [inside _ (by omega), inside _ (by omega)]
    exact window.aligned
  · intro i hi
    obtain ⟨hstart, hstop, hr⟩ := window.positions i hi
    exact ⟨hstart, hstop, Or.inr hr⟩

/-- The local data at the fixed single-reset gap in one approximating
window. The integer pair and the omitted quotient can vary by window. -/
structure AlignedSingleResetGap (fixedDivisor : ℕ → ℚ) (alpha : ℚ) (i r j : ℕ)
    (error : ℕ → ℚ) where
  shadow : ℕ → ℚ
  left : ℕ
  right : ℕ
  cofactor : ℕ
  resetDivisor : ℕ
  coprime : left.Coprime right
  cofactor_pos : 0 < cofactor
  first_term : (left : ℚ) = shadow i + error i
  shadow_first : shadow i = alpha * ((left + right : ℕ) : ℚ)
  shadow_second : shadow (i + 1) = (1 - alpha) * ((left + right : ℕ) : ℚ)
  error_before : OrdinaryOn error fixedDivisor i r
  shadow_before : OrdinaryOn shadow fixedDivisor i r
  error_after : OrdinaryOn error fixedDivisor (r + 1) j
  first_alignment : error i + error (i + 1) = 0
  next_alignment : error j + error (j + 1) = 0
  initial_sign : 0 ≤ error i
  reset_output : error (r + 2) = (cofactor : ℚ)
  reset_equation : (resetDivisor : ℚ) * (cofactor : ℚ) =
    (shadow r + shadow (r + 1)) + (error r + error (r + 1))

open A117339FiveSmooth in
private theorem initial_weighted_height_bound (a b : ℕ) {x y : ℚ}
    (nonnegative : 0 ≤ x) (aligned : x + y = 0) :
    let w := weight (res a) (res b)
    max ((w.1 : ℚ) * max 0 (-x)) ((w.2 : ℚ) * max 0 (-y)) ≤ 1610 * x := by
  let w := weight (res a) (res b)
  have opposite : y = -x := by
    calc
      y = (x + y) - x := by ring1
      _ = -x := by rw [aligned, zero_sub]
  have upperNat : w.2 ≤ 1610 := (limits (res a) (res b)).2.2.2
  have upper : (w.2 : ℚ) ≤ 1610 := by exact_mod_cast upperNat
  change max ((w.1 : ℚ) * max 0 (-x)) ((w.2 : ℚ) * max 0 (-y)) ≤ _
  rw [max_eq_left (neg_nonpos.mpr nonnegative), mul_zero, opposite, neg_neg,
    max_eq_right nonnegative]
  exact max_le (mul_nonneg (by decide) nonnegative) (mul_le_mul_of_nonneg_right upper nonnegative)

/-- A fixed single-reset gap cannot occur in aligned windows that contain
arbitrarily many resets before a later aligned sum. The window height at
the first alignment is the calibrated two-coordinate negative height. -/
theorem no_single_reset_between_alignments_of_arbitrary_windows
    (fixedDivisor : ℕ → ℚ) (positive : ∀ k, 0 < fixedDivisor k)
    (alpha : ℚ) (hAlpha : 0 ≤ alpha) (hAlphaOne : alpha ≤ 1)
    (i r j : ℕ) (before : i < r) (after : r < j) (reset : ℕ → Prop)
    (windows : ∀ count : ℕ, ∃ window : WeightedAlignedWindow reset i count,
      ∃ gap : AlignedSingleResetGap fixedDivisor alpha i r j window.error,
        let w := A117339FiveSmooth.weight (A117339FiveSmooth.res gap.left)
          (A117339FiveSmooth.res gap.right)
        window.height i =
          max ((w.1 : ℚ) * max 0 (-window.error i))
            ((w.2 : ℚ) * max 0 (-window.error (i + 1)))) :
    False := by
  obtain ⟨C, _, errorBound⟩ := uniform_error_bound_between_alignments_with_one_reset
    fixedDivisor positive alpha hAlpha hAlphaOne i r j before after
  let B : ℚ := 10000 * (1610 * C)
  let count := B.ceil.natAbs + 1
  have hcount : B < (count : ℚ) := by
    have hnat : (B.ceil : ℚ) ≤ (B.ceil.natAbs : ℚ) := by
      have h : B.ceil ≤ (B.ceil.natAbs : ℤ) := Int.le_natAbs
      simpa only [Int.cast_natCast] using (Rat.intCast_le_intCast.mpr h)
    have hstep : (B.ceil.natAbs : ℚ) < (count : ℚ) := by
      exact_mod_cast Nat.lt_succ_self B.ceil.natAbs
    exact (Rat.le_ceil.trans hnat).trans_lt hstep
  obtain ⟨window, gap, hweight⟩ := windows count
  have error_le : window.error i ≤ C :=
    errorBound window.error gap.shadow gap.left gap.right gap.cofactor (gap.left + gap.right)
      gap.resetDivisor gap.coprime rfl gap.cofactor_pos gap.first_term gap.shadow_first
      gap.shadow_second gap.error_before gap.shadow_before gap.error_after
      gap.first_alignment gap.next_alignment gap.reset_output gap.reset_equation
  have initialHeight : window.height i ≤ 1610 * C := by
    rw [hweight]
    exact (initial_weighted_height_bound gap.left gap.right gap.initial_sign
      gap.first_alignment).trans (mul_le_mul_of_nonneg_left error_le (by decide))
  have count_le : (count : ℚ) ≤ 3 * (count : ℚ) := by
    have count_nonneg : (0 : ℚ) ≤ (count : ℚ) := by exact_mod_cast Nat.zero_le count
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by decide : (1 : ℚ) ≤ 3) count_nonneg
  exact hcount.not_ge <| count_le.trans <| window.reset_budget.trans <|
    mul_le_mul_of_nonneg_left initialHeight (by decide)

end A117339Alignment

end

-- oeis-a117339-comparison
section

/-!
# Rounded upper bounds for the A117339 comparison paths

The certificate stores integer upper bounds for rational coordinates in units
of one four-hundredth of the starting sum or phase scale. Every transition
rounds upwards, so the same certificate covers actual denominators greater
than the residue-class minima.
-/

namespace A117339Comparison

abbrev Residue := Fin 6 × Fin 6
abbrev Point := ℚ × ℚ
abbrev UpperPoint := ℕ × ℕ
abbrev State := Residue × Bool × Fin 3
abbrev Edges := State → List (State × ℕ)
abbrev Frontier := State → List UpperPoint

def allResidues : List Residue :=
  (List.finRange 6).flatMap fun a => (List.finRange 6).map fun b => (a, b)

def allStates : List State :=
  allResidues.flatMap fun r => [false, true].flatMap fun odd =>
    (List.finRange 3).map fun count => (r, odd, count)

theorem mem_allResidues (r : Residue) : r ∈ allResidues := by
  obtain ⟨a, b⟩ := r
  simp [allResidues, List.mem_flatMap]

theorem mem_allStates (s : State) : s ∈ allStates := by
  obtain ⟨r, odd, count⟩ := s
  cases odd <;> simp [allStates, List.mem_flatMap, mem_allResidues]

def stateIndex (s : State) : ℕ :=
  ((s.1.1.val * 6 + s.1.2.val) * 2 + (if s.2.1 then 1 else 0)) * 3 + s.2.2.val

/-- Map each residue to its additive inverse modulo six. -/
private def reflectResidue (r : Residue) : Residue :=
  (⟨(6 - r.1.val) % 6, by omega⟩, ⟨(6 - r.2.val) % 6, by omega⟩)

private def reflectState (s : State) : State := (reflectResidue s.1, s.2)

def residueIndex (r : Residue) : ℕ :=
  r.1.val * 6 + r.2.val

def coprimeModSix (r : Residue) : Bool :=
  (r.1.val.gcd r.2.val).gcd 6 == 1

def sumResidue (r : Residue) : ℕ := r.1.val + r.2.val

def congruent (r : Residue) (c : Fin 6) (d : ℕ) : Bool :=
  sumResidue r % 6 == (d * c.val) % 6

def successor (r : Residue) (c : Fin 6) : Residue := (r.2, c)

def divisorChoices (r : Residue) (c : Fin 6) (allowSmooth : Bool) : List ℕ :=
  [1, 7, 11, 3, 5].filter fun d =>
    congruent r c d &&
      (d != 1 || c.val == 1 || c.val == 5) &&
      (d != 3 || c.val % 2 == 0 || c.val % 3 == 0) &&
      (d != 3 && d != 5 || allowSmooth)

def afterResetCount (count : Fin 3) : Fin 3 :=
  if count == 0 then 1 else 2

def ordinaryEdges (evenSmoothOnly : Bool) (s : State) : List (State × ℕ) :=
  let (r, odd, count) := s
  let allowSmooth := odd && count == 2 && (!evenSmoothOnly || sumResidue r % 2 == 0)
  (List.finRange 6).flatMap fun c =>
    let next := successor r c
    if coprimeModSix next then
      (divisorChoices r c allowSmooth).map fun d =>
        ((next, !odd, if d == 3 || d == 5 then 0 else count), d)
    else []

def resetDestinations (s : State) : List State :=
  let (r, _, count) := s
  ((List.finRange 6).filter fun c =>
    coprimeModSix (successor r c) && (congruent r c 7 || congruent r c 11)).map fun c =>
      (successor r c, false, afterResetCount count)

def dyadicDestinations (s : State) : List Residue :=
  let (r, odd, count) := s
  if odd && count == 2 then
    ((List.finRange 6).filter fun c =>
      coprimeModSix (successor r c) && congruent r c 2 &&
        (c.val == 2 || c.val == 4)).map (successor r)
  else []

def dyadicEdges (s : State) : List (State × ℕ) :=
  ordinaryEdges true s ++ (resetDestinations s).map fun t => (t, 0)

def roundedUpdate (d : ℕ) (p : UpperPoint) : UpperPoint :=
  if d == 0 then (p.2, 0) else (p.2, (p.1 + p.2 + d - 1) / d)

def coversUpper (p : UpperPoint) (ps : List UpperPoint) : Bool :=
  ps.any fun q => decide (p.1 ≤ q.1 ∧ p.2 ≤ q.2)

def covered (f : Frontier) (s : State) (x : Point) : Prop :=
  ∃ p ∈ f s, x.1 ≤ (p.1 : ℚ) ∧ x.2 ≤ (p.2 : ℚ)

theorem coversUpper_spec {p : UpperPoint} {ps : List UpperPoint}
    (h : coversUpper p ps = true) :
    ∃ q ∈ ps, p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  simpa [coversUpper, List.any_eq_true] using h

def checkAt (edges : Edges) (f : Frontier) (s : State) : Bool :=
  (f s).all fun p => (edges s).all fun (t, d) => coversUpper (roundedUpdate d p) (f t)

def checkClosure (edges : Edges) (f : Frontier) : Bool :=
  allStates.all (checkAt edges f)

/-- The integer on an edge is a lower bound for the actual divisor.
A zero edge omits the quotient. -/
def FitsUpdate (d : ℕ) (x y : Point) : Prop :=
  y.1 ≤ x.2 ∧ (if d = 0 then y.2 ≤ 0 else (d : ℚ) * y.2 ≤ x.1 + x.2)

theorem fits_roundedUpdate {d : ℕ} {x y : Point} {p : UpperPoint}
    (hx₁ : x.1 ≤ (p.1 : ℚ)) (hx₂ : x.2 ≤ (p.2 : ℚ)) (h : FitsUpdate d x y) :
    y.1 ≤ ((roundedUpdate d p).1 : ℚ) ∧ y.2 ≤ ((roundedUpdate d p).2 : ℚ) := by
  by_cases hz : d = 0
  · subst d
    exact ⟨h.1.trans hx₂, h.2⟩
  · have hd : 0 < d := Nat.pos_of_ne_zero hz
    have hceil : p.1 + p.2 ≤ d * ((p.1 + p.2 + d - 1) / d) := by
      have hmod := Nat.mod_lt (p.1 + p.2 + d - 1) hd
      have hdiv := Nat.mod_add_div (p.1 + p.2 + d - 1) d
      omega
    have hceil' : (p.1 : ℚ) + (p.2 : ℚ) ≤ (d : ℚ) * (((p.1 + p.2 + d - 1) / d : ℕ) : ℚ) := by
      exact_mod_cast hceil
    have hsum : (d : ℚ) * y.2 ≤ x.1 + x.2 := by
      simpa [FitsUpdate, hz] using h.2
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have hout := le_of_mul_le_mul_left (hsum.trans ((add_le_add hx₁ hx₂).trans hceil')) hd'
    simpa [roundedUpdate, hz] using And.intro (h.1.trans hx₂) hout

inductive Walk (edges : Edges) : State → Point → State → Point → Prop where
  | nil (s : State) (x : Point) : Walk edges s x s x
  | cons {s t u : State} {x y z : Point} {d : ℕ}
      (edge : (t, d) ∈ edges s) (update : FitsUpdate d x y) (rest : Walk edges t y u z) :
      Walk edges s x u z

theorem covered_step {edges : Edges} {f : Frontier} (check : checkClosure edges f = true)
    {s t : State} {x y : Point} {d : ℕ} (hx : covered f s x)
    (edge : (t, d) ∈ edges s) (update : FitsUpdate d x y) : covered f t y := by
  obtain ⟨p, hp, hx₁, hx₂⟩ := hx
  have hs := List.all_eq_true.mp check s (mem_allStates s)
  have hp' := List.all_eq_true.mp hs p hp
  have ht := List.all_eq_true.mp hp' (t, d) edge
  obtain ⟨q, hq, h₁, h₂⟩ := coversUpper_spec ht
  obtain ⟨hy₁, hy₂⟩ := fits_roundedUpdate hx₁ hx₂ update
  exact ⟨q, hq, hy₁.trans (by exact_mod_cast h₁), hy₂.trans (by exact_mod_cast h₂)⟩

theorem covered_walk {edges : Edges} {f : Frontier} (check : checkClosure edges f = true)
    {s t : State} {x y : Point} (hx : covered f s x)
    (walk : Walk edges s x t y) : covered f t y := by
  induction walk with
  | nil => exact hx
  | cons edge update _ ih => exact ih (covered_step check hx edge update)

/-- Coordinates below an integer point in the starting frontier. -/
theorem covered_start {f : Frontier} {s : State} {p : UpperPoint} {x : Point}
    (hit : coversUpper p (f s) = true)
    (hx₁ : x.1 ≤ (p.1 : ℚ)) (hx₂ : x.2 ≤ (p.2 : ℚ)) : covered f s x := by
  obtain ⟨q, hq, h₁, h₂⟩ := coversUpper_spec hit
  exact ⟨q, hq, hx₁.trans (by exact_mod_cast h₁), hx₂.trans (by exact_mod_cast h₂)⟩

private def scalarBags : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(119, 617)], [(115, 515), (400, 0)], [(115, 515), (400, 0)], [(143, 713), (203, 569)], [(0, 574), (96, 501)], [(58, 458), (87, 453)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(119, 617)], [(115, 515), (400, 0)], [(115, 515), (400, 0)], [(143, 713), (203, 569)], [(0, 574), (96, 501)], [(58, 458), (87, 453)],
  [(366, 203), (570, 143)], [(405, 96), (574, 0)], [(366, 87), (400, 58), (408, 0)], [(498, 119)], [(400, 115)], [(400, 115)],
  [(713, 856)], [(501, 597), (574, 574), (717, 0)], [(453, 540), (458, 516), (580, 0)], [(617, 736)], [(515, 630)], [(515, 630)],
  [(366, 203), (736, 194)], [(630, 164), (860, 0)], [(630, 164), (635, 0)], [(856, 225)], [(574, 164), (597, 157)], [(540, 142)],
  [(735, 280), (859, 156)], [(860, 123), (1003, 0)], [(735, 120), (869, 0)], [(999, 164)], [(697, 114)], [(631, 104)],
  [(630, 229), (736, 123)], [(630, 105), (860, 0)], [(630, 105), (635, 0)], [(856, 143)], [(574, 105), (597, 100)], [(540, 91)],
  [(331, 498), (453, 108), (458, 104), (713, 78)], [(400, 400), (501, 55), (574, 53), (717, 0)], [(400, 400), (453, 50), (458, 47), (580, 0)], [(425, 570), (617, 67)], [(264, 405), (515, 58)], [(0, 400), (243, 366), (515, 58)],
  [], [], [], [], [], [],
  [(143, 999), (145, 39)], [(100, 697), (105, 679), (141, 24), (144, 14), (400, 0)], [(91, 631), (123, 23), (125, 12), (400, 0)], [(229, 859)], [(0, 860), (105, 735), (116, 21)], [(105, 735)],
  [], [], [], [], [], [],
  [(142, 228), (225, 155)], [(157, 108), (164, 106), (400, 0)], [(142, 98), (400, 0)], [(194, 133), (203, 82)], [(0, 123), (164, 114)], [(164, 114)],
  [], [], [], [], [], [],
  [(145, 425)], [(141, 264), (144, 144), (400, 0)], [(123, 243), (125, 125), (400, 0)], [(167, 331), (229, 79)], [(0, 400), (116, 230)], [(0, 400), (105, 209)],
  [], [], [], [], [], [],
  [(133, 327)], [(114, 278), (123, 123), (400, 0)], [(114, 278), (400, 0)], [(155, 380), (228, 370)], [(0, 400), (106, 270), (108, 265)], [(0, 400), (98, 240)],
  [(164, 167)], [(114, 116), (400, 0)], [(104, 105), (400, 0)], [(280, 145)], [(0, 144), (123, 141)], [(0, 125), (120, 123)],
  [], [], [], [], [], [],
  [(164, 167)], [(114, 116), (400, 0)], [(104, 105), (400, 0)], [(280, 145)], [(0, 144), (123, 141)], [(0, 125), (120, 123)],
  [(133, 327)], [(114, 278), (123, 123), (400, 0)], [(114, 278), (400, 0)], [(155, 380), (228, 370)], [(0, 400), (106, 270), (108, 265)], [(0, 400), (98, 240)],
]

private def scalarCapData : Array ℕ :=
#[
  0, 0, 400, 400, 0, 0,
  0, 0, 0, 0, 400, 400,
  574, 408, 717, 580, 860, 635,
  1003, 869, 860, 635, 717, 580,
  0, 0, 400, 400, 0, 0,
  400, 400, 0, 0, 400, 400,
  0, 0, 400, 400, 400, 400,
  0, 0, 400, 400, 400, 400,
  0, 0, 400, 400, 0, 0,
  400, 400, 0, 0, 400, 400,
  574, 408, 717, 580, 860, 635,
  1003, 869, 860, 635, 717, 580
]

def scalarFrontier (s : State) : List UpperPoint :=
  let s := if 3 < s.1.1.val then reflectState s else s
  scalarBags.getD (stateIndex s) []

def scalarCapacity (r : Residue) (count : Fin 3) : ℕ :=
  if count == 0 then 0 else scalarCapData.getD (2 * residueIndex r + count.val - 1) 0

def scalarStart (s : State) : Bool :=
  coprimeModSix s.1 && !s.2.1 && s.2.2 != 0

def checkScalarStarts : Bool :=
  allStates.all fun s =>
    if scalarStart s then coversUpper (scalarCapacity s.1 s.2.2, 0) (scalarFrontier s) else true

def checkScalarEnds : Bool :=
  allStates.all fun s =>
    (scalarFrontier s).all fun p =>
      (resetDestinations s).all fun t =>
        decide (1000 * p.2 ≤ 999 * scalarCapacity t.1 t.2.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem scalar_closed : checkClosure (ordinaryEdges false) scalarFrontier = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem scalar_starts : checkScalarStarts = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem scalar_ends : checkScalarEnds = true := by
  decide

/-- If the comparison starts with the capacity of a reset state and zero,
the carried coordinate at the next reset is bounded by 999/1000 of the
destination capacity. The path in between can have any finite length. -/
theorem noTwo_phase_bound {s v t : State} {x y : Point}
    (hs : scalarStart s = true) (h₁ : x.1 ≤ (scalarCapacity s.1 s.2.2 : ℚ))
    (h₂ : x.2 ≤ 0) (walk : Walk (ordinaryEdges false) s x v y)
    (reset : t ∈ resetDestinations v) :
    1000 * y.2 ≤ 999 * (scalarCapacity t.1 t.2.2 : ℚ) := by
  have hstart := List.all_eq_true.mp scalar_starts s (mem_allStates s)
  change (if scalarStart s then _ else _) = true at hstart
  simp only [hs, if_true] at hstart
  have hcovered := covered_walk scalar_closed (covered_start hstart h₁ h₂) walk
  obtain ⟨p, hp, _, hy₂⟩ := hcovered
  have hend := List.all_eq_true.mp scalar_ends v (mem_allStates v)
  have hend' := List.all_eq_true.mp (List.all_eq_true.mp hend p hp) t reset
  have hcap : 1000 * p.2 ≤ 999 * scalarCapacity t.1 t.2.2 := of_decide_eq_true hend'
  have hcap' : 1000 * (p.2 : ℚ) ≤ 999 * (scalarCapacity t.1 t.2.2 : ℚ) := by
    exact_mod_cast hcap
  exact (mul_le_mul_of_nonneg_left hy₂ (by decide : (0 : ℚ) ≤ 1000)).trans hcap'

private def dyadicBag012 : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(33, 164), (41, 20)], [(22, 111), (27, 46), (31, 31), (53, 0)], [(16, 79), (22, 35), (25, 25), (32, 0)], [(28, 144), (41, 112), (53, 14)], [(0, 131), (25, 126), (32, 16)], [(0, 101), (18, 89), (23, 11)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(41, 212)], [(28, 145), (31, 3), (53, 0)], [(20, 103), (22, 4), (25, 3), (32, 0)], [(36, 185), (53, 148)], [(0, 171), (32, 167)], [(0, 135), (23, 118)],
  [(71, 41), (72, 40), (116, 28)], [(101, 25), (131, 0)], [(71, 18), (72, 17), (101, 0)], [(131, 33)], [(0, 31), (19, 27), (89, 22)], [(0, 25), (13, 22), (63, 16)],
  [(144, 172)], [(126, 151), (131, 131), (164, 0)], [(89, 107), (101, 101), (131, 0)], [(164, 197)], [(111, 133)], [(79, 95)],
  [(400, 200)], [(133, 35), (197, 0)], [(95, 25), (151, 0)], [(172, 46)], [(151, 40)], [(101, 29), (107, 28)],
  [(296, 49)], [(286, 41), (340, 0)], [(200, 29), (286, 0)], [(340, 57)], [(233, 39)], [(165, 27)],
  [(71, 41), (72, 40), (95, 35), (197, 33)], [(133, 23), (197, 0)], [(95, 16), (151, 0)], [(172, 29)], [(151, 26)], [(101, 19), (107, 18)],
  [(114, 171), (144, 16)], [(78, 117), (126, 14), (131, 12), (164, 0)], [(55, 83), (101, 10), (131, 0)], [(99, 149), (164, 18)], [(88, 135), (111, 13)], [(62, 95), (79, 9)],
  [], [], [], [], [], [],
  [(54, 340)], [(34, 233), (54, 0)], [(24, 165), (25, 160), (29, 3), (34, 0)], [(43, 296), (46, 169), (53, 148)], [(0, 286), (29, 229), (30, 6)], [(0, 200), (21, 144)],
  [], [], [], [], [], [],
  [(46, 32)], [(40, 28), (200, 0)], [(28, 20), (29, 19), (40, 0)], [(200, 86)], [(0, 29), (35, 24)], [(0, 22), (25, 18)],
  [], [], [], [], [], [],
  [(32, 81), (39, 77), (54, 31)], [(30, 71), (33, 62), (34, 22), (54, 0)], [(21, 50), (25, 47), (29, 29), (34, 0)], [(37, 94), (39, 66), (43, 27), (46, 16), (53, 14)], [(25, 64), (30, 59)], [(18, 45), (21, 42)],
  [], [], [], [], [], [],
  [(46, 113), (86, 26)], [(32, 78), (41, 41), (86, 0)], [(23, 56), (29, 29), (41, 0)], [(40, 98), (46, 80)], [(36, 89)], [(25, 64), (26, 63)],
  [(27, 39), (57, 37)], [(29, 30), (39, 25), (57, 0)], [(21, 21), (27, 18), (41, 0)], [(38, 39), (49, 32)], [(29, 33), (41, 30)], [(0, 29), (22, 25), (29, 21)],
  [], [], [], [], [], [],
  [(57, 57)], [(39, 39), (57, 0)], [(27, 28), (41, 0)], [(49, 50)], [(0, 49), (41, 47)], [(0, 41), (29, 33)],
  [(86, 286)], [(24, 59), (29, 29), (32, 8), (41, 4), (86, 0)], [(18, 43), (22, 22), (23, 6), (29, 3), (41, 0)], [(32, 78), (40, 9), (46, 8)], [(0, 200), (28, 68), (36, 9)], [(20, 48), (26, 6)],
  [], [], [], [], [], [],
  [(50, 99)], [(47, 88), (49, 49), (57, 0)], [(33, 62), (41, 41), (49, 0)], [(57, 114)], [(39, 78)], [(28, 55)],
  [], [], [], [], [], [],
  [(34, 46), (58, 40)], [(53, 36), (67, 0)], [(37, 26), (39, 25), (53, 0)], [(67, 46)], [(0, 41), (46, 32)], [(0, 29), (33, 23)],
  [], [], [], [], [], [],
  [(29, 201), (50, 9)], [(26, 177), (47, 8), (49, 5), (57, 0)], [(18, 125), (19, 120), (33, 6), (41, 4), (49, 0)], [(33, 230), (35, 130), (41, 112), (57, 11)], [(0, 197), (23, 156), (39, 8)], [(0, 151), (16, 111), (28, 5)],
  [(95, 53), (149, 36)], [(135, 32), (171, 0)], [(95, 23), (135, 0)], [(171, 41)], [(117, 28)], [(83, 20)],
  [(94, 131), (185, 21)], [(64, 89), (167, 19), (171, 16), (212, 0)], [(45, 63), (135, 13), (171, 0)], [(77, 116), (81, 113), (212, 23)], [(71, 101), (145, 16)], [(47, 72), (50, 71), (103, 12)],
  [(95, 53), (123, 46), (253, 43)], [(200, 29), (286, 0)], [(123, 21), (200, 0)], [(286, 54)], [(199, 34)], [(135, 25), (141, 24)],
  [(230, 38)], [(197, 29), (230, 0)], [(151, 22), (197, 0)], [(201, 33)], [(177, 29)], [(125, 21)],
  [(253, 67)], [(173, 46), (200, 19), (286, 0)], [(123, 33), (200, 0)], [(221, 58), (286, 34)], [(199, 53)], [(135, 39), (141, 37)],
  [(185, 221)], [(167, 199), (171, 171), (212, 0)], [(118, 141), (135, 135), (171, 0)], [(212, 253)], [(145, 173)], [(103, 123)]
]

private def dyadicBag014 : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(66, 343)], [(47, 241), (51, 8), (57, 6), (86, 0)], [(32, 166), (37, 37), (46, 5), (57, 0)], [(77, 398), (86, 242)], [(0, 321), (53, 277)], [(0, 224), (37, 193)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(45, 300), (52, 267), (64, 108), (66, 32)], [(37, 189), (51, 81), (57, 57), (86, 0)], [(29, 149), (35, 56), (46, 46), (57, 0)], [(61, 306), (68, 191), (77, 37), (86, 22)], [(0, 255), (29, 229), (41, 214), (53, 26)], [(0, 200), (29, 152), (37, 18)],
  [(156, 86), (321, 77)], [(224, 53), (321, 0)], [(156, 37), (224, 0)], [(277, 66)], [(194, 47)], [(0, 37), (134, 32)],
  [(398, 475)], [(277, 330), (321, 321), (398, 0)], [(193, 230), (224, 224), (321, 0)], [(343, 409)], [(241, 288)], [(166, 198)],
  [(409, 108)], [(288, 76), (475, 0)], [(198, 52), (330, 0)], [(475, 125)], [(321, 92), (330, 87)], [(224, 64), (230, 61)],
  [(404, 67)], [(367, 53), (429, 0)], [(258, 37), (367, 0)], [(429, 71)], [(303, 50)], [(237, 40)],
  [(400, 200), (409, 69)], [(288, 49), (475, 0)], [(198, 34), (330, 0)], [(475, 80)], [(321, 59), (330, 56)], [(224, 41), (230, 39)],
  [(55, 255), (143, 215), (150, 209), (398, 44)], [(101, 152), (105, 146), (115, 115), (321, 30), (398, 0)], [(80, 120), (224, 21), (321, 0)], [(180, 245), (343, 38)], [(0, 200), (113, 173), (118, 168), (241, 27)], [(80, 123), (83, 118), (166, 18)],
  [], [], [], [], [], [],
  [(62, 429), (103, 20)], [(45, 303), (47, 302), (78, 14), (86, 8), (103, 0)], [(37, 237), (54, 10), (68, 7), (86, 0)], [(59, 404), (66, 244), (68, 191), (93, 17)], [(0, 367), (38, 264), (65, 12)], [(0, 258), (30, 208), (45, 9)],
  [], [], [], [], [], [],
  [(125, 86)], [(87, 60), (92, 59), (125, 0)], [(64, 42), (92, 0)], [(108, 74)], [(0, 68), (76, 52)], [(0, 48), (52, 36)],
  [], [], [], [], [], [],
  [(103, 218)], [(78, 146), (86, 86), (103, 0)], [(54, 102), (68, 68), (86, 0)], [(93, 184)], [(65, 129)], [(45, 89)],
  [], [], [], [], [], [],
  [(63, 156), (74, 17)], [(41, 101), (53, 53), (68, 7), (86, 0)], [(33, 80), (37, 37), (48, 5), (68, 0)], [(67, 164), (86, 20)], [(47, 120), (60, 14)], [(37, 95), (42, 10)],
  [(91, 93)], [(64, 65), (115, 0)], [(44, 45), (68, 0)], [(115, 103)], [(0, 86), (68, 78)], [(0, 68), (48, 54)],
  [], [], [], [], [], [],
  [(71, 72), (91, 59)], [(50, 51), (64, 41), (115, 0)], [(40, 40), (44, 29), (68, 0)], [(67, 68), (115, 65)], [(0, 62), (53, 60), (68, 50)], [(0, 53), (37, 43), (48, 35)],
  [(74, 182)], [(52, 128), (68, 68), (86, 0)], [(36, 88), (48, 48), (68, 0)], [(86, 211)], [(59, 151), (60, 147)], [(42, 106)],
  [], [], [], [], [], [],
  [(65, 180), (68, 135), (80, 51)], [(50, 118), (60, 113), (62, 62), (200, 0)], [(35, 83), (43, 80), (53, 53), (62, 0)], [(59, 150), (72, 143), (200, 55)], [(0, 115), (41, 105), (51, 101)], [(40, 80)],
  [], [], [], [], [], [],
  [(97, 67)], [(73, 47), (97, 0)], [(58, 37), (73, 0)], [(93, 63)], [(0, 53), (60, 41)], [(0, 37), (47, 33)],
  [], [], [], [], [], [],
  [(80, 555)], [(56, 386), (59, 380), (60, 11), (62, 6), (200, 0)], [(39, 269), (41, 265), (43, 8), (53, 5), (62, 0)], [(200, 600)], [(0, 475), (49, 337), (51, 10)], [(0, 330), (34, 232), (40, 8)],
  [(123, 68), (245, 61)], [(173, 41), (200, 29), (255, 0)], [(123, 29), (200, 0)], [(44, 64), (215, 52), (255, 45)], [(0, 57), (30, 51), (152, 37)], [(0, 46), (21, 35), (120, 29)],
  [(184, 277), (306, 34)], [(129, 194), (255, 24), (306, 0)], [(89, 134), (200, 19), (255, 0)], [(218, 321), (300, 32)], [(146, 224), (189, 21)], [(102, 156), (149, 17)],
  [(123, 68), (178, 66), (345, 59)], [(226, 38), (367, 0)], [(178, 30), (258, 0)], [(367, 62)], [(255, 47), (258, 45)], [(200, 37)],
  [(600, 115)], [(475, 68), (600, 0)], [(330, 48), (475, 0)], [(555, 91)], [(386, 64)], [(269, 44)],
  [(345, 93)], [(226, 60), (367, 0)], [(178, 47), (258, 0)], [(367, 97)], [(255, 73), (258, 70)], [(200, 58)],
  [(306, 367)], [(229, 258), (255, 255), (306, 0)], [(200, 200), (255, 0)], [(300, 345)], [(189, 226)], [(149, 178)]
]

private def dyadicBag032 : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(200, 1000)], [(115, 598), (125, 18), (143, 13), (216, 0)], [(81, 418), (88, 13), (115, 11), (143, 0)], [(166, 861), (216, 607)], [(0, 800), (134, 698)], [(0, 564), (93, 484)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(109, 566), (111, 561), (137, 231), (200, 91)], [(90, 455), (125, 198), (143, 143), (216, 0)], [(63, 318), (88, 140), (115, 115), (143, 0)], [(130, 657), (167, 460), (216, 56)], [(0, 527), (103, 525), (134, 64)], [(0, 422), (70, 366), (72, 365), (93, 44)],
  [(391, 216), (695, 166)], [(564, 134), (800, 0)], [(391, 93), (564, 0)], [(800, 200)], [(483, 115)], [(337, 81)],
  [(861, 1027)], [(698, 832), (800, 800), (1000, 0)], [(484, 577), (564, 564), (800, 0)], [(1000, 1200)], [(598, 713)], [(418, 499)],
  [(1200, 315)], [(713, 188), (1200, 0)], [(499, 131), (832, 0)], [(1027, 270)], [(800, 229), (832, 219)], [(564, 162), (577, 152)],
  [(788, 129)], [(787, 113), (919, 0)], [(628, 90), (787, 0)], [(919, 151)], [(733, 120)], [(510, 84)],
  [(391, 216), (1200, 200)], [(713, 120), (1200, 0)], [(499, 84), (832, 0)], [(1027, 172)], [(800, 146), (832, 140)], [(564, 103), (577, 97)],
  [(304, 457), (323, 450), (861, 94)], [(262, 365), (698, 76), (800, 73), (1000, 0)], [(183, 255), (484, 53), (564, 52), (800, 0)], [(378, 527), (1000, 110)], [(297, 422), (598, 65)], [(193, 296), (206, 293), (418, 46)],
  [], [], [], [], [], [],
  [(132, 919), (233, 42)], [(105, 733), (196, 34), (200, 19), (233, 0)], [(73, 510), (77, 499), (136, 24), (172, 16), (200, 0)], [(113, 788), (140, 521), (167, 460), (200, 55)], [(0, 787), (91, 636), (162, 30)], [(0, 628), (64, 445), (113, 21)],
  [], [], [], [], [], [],
  [(270, 186)], [(219, 151), (229, 147), (315, 0)], [(152, 105), (162, 104), (229, 0)], [(315, 217)], [(0, 172), (188, 129)], [(0, 119), (131, 90)],
  [], [], [], [], [], [],
  [(233, 462)], [(196, 368), (200, 200), (233, 0)], [(136, 255), (172, 172), (200, 0)], [(200, 600)], [(162, 321)], [(113, 224)],
  [], [], [], [], [], [],
  [(122, 300), (217, 49)], [(99, 242), (113, 113), (129, 29), (172, 16), (217, 0)], [(69, 169), (90, 90), (119, 11), (172, 0)], [(142, 349), (186, 42)], [(114, 279), (147, 35), (151, 34)], [(78, 199), (79, 194), (104, 25), (105, 24)],
  [(400, 200)], [(159, 162), (229, 0)], [(111, 113), (172, 0)], [(229, 233)], [(0, 200), (172, 196)], [(0, 172), (119, 136)],
  [], [], [], [], [], [],
  [(111, 157), (151, 153), (196, 127)], [(120, 122), (159, 103), (229, 0)], [(84, 85), (111, 72), (172, 0)], [(229, 149)], [(0, 132), (113, 129), (172, 125)], [(0, 113), (90, 103), (119, 87)],
  [(217, 532)], [(129, 317), (172, 172), (217, 0)], [(90, 221), (119, 119), (172, 0)], [(186, 456)], [(147, 376), (151, 370)], [(104, 266), (105, 257)],
  [], [], [], [], [], [],
  [(149, 378), (172, 109)], [(125, 297), (129, 242), (132, 132), (140, 89), (146, 86), (216, 0)], [(87, 206), (103, 193), (113, 113), (146, 0)], [(127, 323), (153, 304), (157, 268), (200, 128), (216, 56)], [(103, 262), (122, 242)], [(72, 183), (85, 169)],
  [], [], [], [], [], [],
  [(207, 142)], [(165, 114), (207, 0)], [(115, 79), (121, 78), (165, 0)], [(178, 122)], [(0, 113), (143, 99)], [(0, 90), (100, 69)],
  [], [], [], [], [], [],
  [(172, 1199)], [(140, 972), (146, 946), (216, 0)], [(97, 674), (103, 667), (113, 11), (146, 0)], [(200, 1400), (216, 607)], [(0, 1200), (120, 833), (122, 22)], [(0, 832), (84, 583), (85, 16)],
  [(293, 167), (296, 163), (527, 130)], [(422, 103), (527, 0)], [(293, 72), (296, 70), (422, 0)], [(94, 137), (450, 111), (457, 109)], [(0, 143), (73, 125), (76, 111), (365, 90)], [(0, 115), (52, 88), (53, 77), (255, 63)],
  [(600, 800), (657, 72)], [(321, 483), (525, 58), (527, 48), (657, 0)], [(224, 337), (366, 40), (422, 39), (527, 0)], [(462, 695), (566, 62)], [(368, 564), (455, 50)], [(255, 391), (318, 35)],
  [(293, 167), (296, 163), (381, 140), (675, 113)], [(545, 91), (787, 0)], [(381, 64), (628, 0)], [(787, 132)], [(628, 105)], [(422, 77), (437, 73)],
  [(1400, 229)], [(1200, 172), (1400, 0)], [(832, 119), (1200, 0)], [(1199, 196)], [(972, 159)], [(674, 111)],
  [(675, 178)], [(545, 143), (787, 0)], [(381, 100), (628, 0)], [(787, 207)], [(628, 165)], [(422, 121), (437, 115)],
  [(657, 787)], [(525, 628), (527, 527), (657, 0)], [(365, 437), (366, 436), (422, 422), (527, 0)], [(566, 675)], [(455, 545)], [(318, 381)]
]

private def dyadicBag132 : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(110, 594)], [(69, 356), (76, 11), (85, 8), (127, 0)], [(47, 244), (52, 8), (70, 7), (85, 0)], [(98, 507), (127, 357)], [(0, 484), (79, 410)], [(0, 331), (55, 285)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(66, 332), (81, 136), (110, 54)], [(54, 271), (76, 120), (85, 85), (127, 0)], [(37, 189), (52, 83), (70, 70), (85, 0)], [(76, 385), (97, 272), (98, 270), (127, 33)], [(61, 310), (79, 38)], [(0, 249), (42, 217), (55, 26)],
  [(230, 127), (409, 98)], [(331, 79), (484, 0)], [(230, 55), (331, 0)], [(484, 110)], [(287, 69)], [(197, 47)],
  [(507, 605)], [(410, 489), (484, 484), (594, 0)], [(285, 340), (331, 331), (484, 0)], [(594, 704)], [(356, 425)], [(244, 291)],
  [(704, 186)], [(425, 112), (704, 0)], [(291, 77), (489, 0)], [(605, 159)], [(484, 139), (489, 129)], [(331, 95), (340, 90)],
  [(465, 76)], [(461, 66), (538, 0)], [(371, 53), (461, 0)], [(538, 88)], [(433, 71)], [(303, 50)],
  [(230, 127), (704, 118)], [(425, 71), (704, 0)], [(291, 49), (489, 0)], [(605, 102)], [(484, 88), (489, 82)], [(331, 61), (340, 57)],
  [(178, 268), (191, 266), (507, 55)], [(156, 217), (410, 45), (484, 44), (594, 0)], [(101, 152), (107, 149), (331, 31), (484, 0)], [(222, 309), (594, 64)], [(175, 249), (356, 39)], [(114, 175), (121, 172), (244, 27)],
  [], [], [], [], [], [],
  [(77, 538), (137, 25)], [(62, 433), (115, 20), (118, 11), (200, 0)], [(44, 303), (46, 295), (80, 14), (101, 10), (118, 0)], [(67, 465), (83, 309), (97, 272), (98, 270), (200, 26)], [(0, 461), (55, 380), (96, 18)], [(0, 371), (38, 264), (66, 12)],
  [], [], [], [], [], [],
  [(159, 110)], [(139, 89), (186, 0)], [(90, 62), (95, 61), (139, 0)], [(186, 128)], [(0, 101), (112, 77)], [(0, 70), (77, 53)],
  [], [], [], [], [], [],
  [(137, 272)], [(115, 216), (118, 118), (200, 0)], [(80, 150), (101, 101), (118, 0)], [(200, 284)], [(96, 191)], [(66, 131)],
  [], [], [], [], [], [],
  [(72, 177), (128, 29)], [(59, 145), (66, 66), (77, 18), (101, 10), (128, 0)], [(41, 101), (53, 53), (70, 7), (101, 0)], [(84, 205), (110, 25)], [(67, 165), (89, 21)], [(46, 118), (47, 115), (61, 15), (62, 14)],
  [(84, 200), (116, 118)], [(95, 96), (135, 0)], [(65, 66), (101, 0)], [(135, 137)], [(0, 118), (101, 115)], [(0, 101), (70, 80)],
  [], [], [], [], [], [],
  [(65, 93), (88, 90), (116, 75)], [(71, 72), (95, 61), (135, 0)], [(50, 51), (65, 42), (101, 0)], [(135, 87)], [(0, 77), (66, 76), (101, 74)], [(0, 66), (53, 61), (70, 51)],
  [(128, 314)], [(77, 189), (101, 101), (128, 0)], [(53, 130), (70, 70), (101, 0)], [(110, 269)], [(89, 228)], [(61, 156), (62, 152)],
  [], [], [], [], [], [],
  [(87, 222), (102, 65)], [(74, 175), (76, 142), (77, 77), (88, 52), (127, 0)], [(51, 121), (61, 114), (66, 66), (88, 0)], [(75, 191), (90, 178), (93, 158), (118, 75), (127, 33)], [(61, 156), (72, 143)], [(42, 107), (51, 101)],
  [], [], [], [], [], [],
  [(121, 84)], [(98, 67), (121, 0)], [(68, 47), (72, 46), (98, 0)], [(105, 72)], [(0, 66), (86, 59)], [(0, 53), (60, 41)],
  [], [], [], [], [], [],
  [(102, 707)], [(88, 572), (127, 0)], [(57, 397), (61, 392), (66, 6), (88, 0)], [(118, 822), (127, 357)], [(0, 704), (71, 496), (72, 13)], [(0, 489), (49, 340), (51, 10)],
  [(172, 98), (175, 97), (309, 76)], [(249, 61), (309, 0)], [(175, 42), (249, 0)], [(55, 81), (266, 66), (268, 64)], [(0, 85), (44, 76), (45, 65), (217, 54)], [(0, 70), (31, 52), (152, 37)],
  [(284, 484), (385, 42)], [(191, 287), (310, 34), (385, 0)], [(131, 197), (217, 24), (249, 23), (310, 0)], [(272, 409), (332, 37)], [(216, 331), (271, 30)], [(150, 230), (189, 21)],
  [(172, 98), (175, 97), (226, 83), (398, 67)], [(325, 55), (461, 0)], [(226, 38), (371, 0)], [(461, 77)], [(371, 62)], [(249, 46), (259, 44)],
  [(822, 135)], [(704, 101), (822, 0)], [(489, 70), (704, 0)], [(707, 116)], [(572, 95)], [(397, 65)],
  [(398, 105)], [(325, 86), (461, 0)], [(226, 60), (371, 0)], [(461, 121)], [(371, 98)], [(249, 72), (259, 68)],
  [(385, 461)], [(310, 371), (385, 0)], [(217, 259), (249, 249), (310, 0)], [(332, 398)], [(271, 325)], [(189, 226)]
]

private def dyadicBag114 : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(52, 267)], [(37, 189), (38, 60), (41, 41), (45, 5), (68, 0)], [(26, 133), (32, 51), (35, 35), (36, 4), (45, 0)], [(60, 309), (68, 191)], [(0, 249), (42, 217)], [(0, 175), (29, 152)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(41, 282), (49, 83), (52, 25)], [(37, 189), (39, 62), (45, 45), (68, 0)], [(29, 149), (36, 36), (45, 0)], [(48, 241), (68, 191)], [(0, 241), (29, 229), (37, 190), (42, 20)], [(0, 200), (29, 152)],
  [(123, 68), (249, 60)], [(175, 42), (249, 0)], [(123, 29), (175, 0)], [(215, 52)], [(0, 41), (22, 38), (152, 37)], [(0, 35), (19, 32), (107, 26)],
  [(309, 369)], [(217, 259), (249, 249), (309, 0)], [(152, 181), (175, 175), (249, 0)], [(267, 319)], [(189, 226)], [(133, 159)],
  [(319, 84)], [(226, 60), (369, 0)], [(159, 42), (259, 0)], [(369, 97)], [(249, 72), (259, 68)], [(175, 50), (181, 48)],
  [(378, 62)], [(323, 47), (378, 0)], [(258, 37), (323, 0)], [(338, 56)], [(303, 50)], [(237, 40)],
  [(250, 200), (319, 54)], [(226, 38), (369, 0)], [(159, 27), (259, 0)], [(369, 62)], [(249, 46), (259, 44)], [(175, 32), (181, 31)],
  [(41, 241), (113, 170), (117, 163), (309, 34)], [(101, 152), (217, 24), (249, 23), (309, 0)], [(80, 120), (152, 17), (175, 16), (249, 0)], [(143, 193), (267, 29)], [(0, 200), (100, 153), (189, 21)], [(80, 123), (133, 15)],
  [], [], [], [], [], [],
  [(49, 338), (78, 16)], [(45, 303), (61, 11), (65, 6), (78, 0)], [(37, 237), (43, 8), (53, 5), (65, 0)], [(55, 378), (66, 244), (68, 191), (72, 13)], [(0, 323), (38, 264), (51, 10)], [(0, 258), (30, 208), (36, 7)],
  [], [], [], [], [], [],
  [(97, 67)], [(68, 47), (72, 46), (97, 0)], [(50, 33), (72, 0)], [(84, 58)], [(0, 53), (60, 41)], [(0, 37), (42, 29)],
  [], [], [], [], [], [],
  [(78, 171)], [(61, 114), (65, 65), (78, 0)], [(43, 80), (53, 53), (65, 0)], [(72, 143)], [(51, 101)], [(36, 71)],
  [], [], [], [], [], [],
  [(59, 146)], [(41, 101), (47, 47), (53, 5), (67, 0)], [(33, 80), (37, 37), (53, 0)], [(53, 129), (67, 15)], [(47, 117)], [(37, 95)],
  [(71, 72)], [(50, 51), (93, 0)], [(35, 36), (40, 26), (53, 0)], [(93, 78)], [(0, 65), (53, 61)], [(0, 53), (37, 43)],
  [], [], [], [], [], [],
  [(56, 57), (71, 46)], [(50, 51), (93, 0)], [(40, 40), (53, 0)], [(62, 63), (93, 50)], [(0, 54), (47, 53), (53, 39)], [(0, 47), (37, 43)],
  [(58, 142), (59, 14)], [(41, 101), (53, 53), (67, 0)], [(29, 71), (37, 37), (53, 0)], [(67, 164)], [(46, 118), (47, 115)], [(33, 83), (37, 9)],
  [], [], [], [], [], [],
  [(50, 143), (63, 125)], [(53, 100), (54, 54), (200, 0)], [(43, 80), (47, 47), (54, 0)], [(46, 117), (57, 113), (200, 41)], [(51, 101)], [(40, 80)],
  [], [], [], [], [], [],
  [(76, 53)], [(70, 47), (87, 0)], [(58, 37), (70, 0)], [(87, 59)], [(0, 47), (60, 41)], [(0, 37), (47, 33)],
  [], [], [], [], [], [],
  [(62, 431), (63, 12)], [(44, 303), (46, 295), (53, 10), (54, 5), (200, 0)], [(31, 212), (32, 207), (43, 8), (47, 5), (54, 0)], [(200, 450)], [(0, 369), (38, 264), (51, 10)], [(0, 259), (27, 186), (40, 8)],
  [(123, 68), (193, 48)], [(153, 37), (200, 29), (241, 0)], [(123, 29), (200, 0)], [(34, 49), (241, 41)], [(0, 45), (23, 39), (152, 37)], [(0, 36), (120, 29)],
  [(143, 215), (241, 27)], [(101, 152), (229, 24), (241, 22), (282, 0)], [(71, 107), (200, 19), (241, 0)], [(171, 249), (282, 30)], [(114, 175), (189, 21)], [(80, 123), (149, 17)],
  [(123, 68), (178, 66), (323, 55)], [(226, 38), (323, 0)], [(178, 30), (258, 0)], [(289, 49)], [(258, 45)], [(200, 37)],
  [(450, 93)], [(369, 53), (450, 0)], [(259, 37), (369, 0)], [(431, 71)], [(303, 50)], [(212, 35)],
  [(323, 87)], [(226, 60), (323, 0)], [(178, 47), (258, 0)], [(289, 76)], [(258, 70)], [(200, 58)],
  [(241, 289)], [(229, 258), (241, 241), (282, 0)], [(200, 200), (241, 0)], [(282, 323)], [(189, 226)], [(149, 178)]
]

private def dyadicBag232 : Array (List UpperPoint) :=
#[
  [], [], [], [], [], [],
  [(109, 589)], [(68, 352), (75, 11), (85, 8), (127, 0)], [(47, 244), (52, 8), (69, 7), (85, 0)], [(97, 503), (127, 357)], [(0, 480), (78, 406)], [(0, 328), (55, 285)],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(64, 332), (65, 330), (80, 135), (109, 54)], [(53, 269), (75, 119), (85, 85), (127, 0)], [(37, 186), (52, 82), (69, 69), (85, 0)], [(76, 384), (98, 270), (127, 33)], [(0, 308), (60, 306), (78, 37)], [(0, 246), (42, 214), (55, 26)],
  [(230, 127), (406, 97)], [(328, 78), (480, 0)], [(230, 55), (328, 0)], [(480, 109)], [(284, 68)], [(197, 47)],
  [(503, 600)], [(406, 484), (480, 480), (589, 0)], [(285, 340), (328, 328), (480, 0)], [(589, 698)], [(352, 420)], [(244, 291)],
  [(698, 184)], [(420, 111), (698, 0)], [(291, 77), (484, 0)], [(600, 158)], [(480, 138), (484, 128)], [(328, 94), (340, 90)],
  [(463, 76)], [(460, 66), (537, 0)], [(366, 53), (460, 0)], [(537, 88)], [(428, 70)], [(299, 49)],
  [(230, 127), (698, 117)], [(420, 71), (698, 0)], [(291, 49), (484, 0)], [(600, 101)], [(480, 88), (484, 81)], [(328, 60), (340, 57)],
  [(178, 268), (190, 265), (503, 55)], [(155, 216), (480, 44), (589, 0)], [(107, 149), (285, 31), (328, 30), (480, 0)], [(221, 308), (589, 64)], [(173, 246), (352, 39)], [(113, 173), (121, 172), (244, 27)],
  [], [], [], [], [], [],
  [(77, 537), (136, 25)], [(62, 428), (114, 20), (117, 11), (200, 0)], [(43, 299), (45, 291), (80, 14), (100, 10), (117, 0)], [(67, 463), (82, 305), (98, 270), (200, 26)], [(0, 460), (54, 376), (95, 18)], [(0, 366), (38, 261), (66, 12)],
  [], [], [], [], [], [],
  [(158, 109)], [(138, 89), (184, 0)], [(90, 62), (94, 61), (138, 0)], [(184, 126)], [(0, 100), (111, 76)], [(0, 70), (77, 53)],
  [], [], [], [], [], [],
  [(136, 270)], [(114, 214), (117, 117), (200, 0)], [(80, 150), (100, 100), (117, 0)], [(200, 280)], [(95, 189)], [(66, 131)],
  [], [], [], [], [], [],
  [(72, 176), (126, 29)], [(59, 144), (66, 66), (76, 17), (100, 10), (126, 0)], [(41, 100), (53, 53), (70, 7), (100, 0)], [(83, 204), (109, 25)], [(66, 162), (89, 21)], [(46, 117), (47, 115), (61, 15), (62, 14)],
  [(80, 200), (115, 117)], [(94, 95), (134, 0)], [(65, 66), (100, 0)], [(134, 136)], [(0, 117), (100, 114)], [(0, 100), (70, 80)],
  [], [], [], [], [], [],
  [(65, 93), (88, 90), (115, 75)], [(70, 72), (94, 61), (134, 0)], [(49, 50), (65, 42), (100, 0)], [(134, 87)], [(0, 77), (66, 76), (100, 73)], [(0, 66), (53, 60), (70, 51)],
  [(126, 310)], [(76, 187), (100, 100), (126, 0)], [(53, 130), (70, 70), (100, 0)], [(109, 267)], [(89, 227)], [(61, 155), (62, 152)],
  [], [], [], [], [], [],
  [(87, 221), (101, 64)], [(73, 173), (76, 142), (77, 77), (88, 52), (127, 0)], [(51, 121), (60, 113), (66, 66), (88, 0)], [(75, 190), (90, 178), (93, 158), (117, 75), (127, 33)], [(61, 155), (72, 142)], [(42, 107), (50, 99)],
  [], [], [], [], [], [],
  [(121, 83)], [(96, 66), (121, 0)], [(68, 47), (71, 46), (96, 0)], [(104, 72)], [(0, 66), (85, 59)], [(0, 53), (59, 41)],
  [], [], [], [], [], [],
  [(101, 701)], [(88, 568), (127, 0)], [(57, 397), (60, 388), (66, 6), (88, 0)], [(117, 815), (127, 357)], [(0, 698), (71, 491), (72, 13)], [(0, 484), (49, 340), (50, 9)],
  [(172, 98), (173, 96), (308, 76)], [(246, 60), (308, 0)], [(172, 42), (173, 41), (246, 0)], [(55, 80), (265, 65), (268, 64)], [(0, 85), (44, 75), (216, 53)], [(0, 69), (30, 52), (31, 46), (149, 37)],
  [(280, 480), (384, 42)], [(189, 284), (306, 34), (308, 28), (384, 0)], [(131, 197), (214, 24), (246, 23), (308, 0)], [(270, 406), (332, 36)], [(214, 328), (269, 30)], [(150, 230), (186, 21)],
  [(172, 98), (173, 96), (223, 82), (396, 67)], [(322, 54), (460, 0)], [(223, 38), (366, 0)], [(460, 77)], [(366, 62)], [(246, 45), (256, 43)],
  [(815, 134)], [(698, 100), (815, 0)], [(484, 70), (698, 0)], [(701, 115)], [(568, 94)], [(397, 65)],
  [(396, 104)], [(322, 85), (460, 0)], [(223, 59), (366, 0)], [(460, 121)], [(366, 96)], [(246, 71), (256, 68)],
  [(384, 460)], [(306, 366), (308, 308), (384, 0)], [(214, 256), (246, 246), (308, 0)], [(332, 396)], [(269, 322)], [(186, 223)]
]

private def dyadicBags (stage : Fin 3) (r : Residue) : Array (List UpperPoint) :=
  match stage.val, r.1.val, r.2.val with
  | 0, 1, 2 => dyadicBag012
  | 0, 1, 4 => dyadicBag014
  | 0, 3, 2 => dyadicBag032
  | 1, 3, 2 => dyadicBag132
  | 1, 1, 4 => dyadicBag114
  | 2, 3, 2 => dyadicBag232
  | _, _, _ => #[]

def dyadicCap (stage : Fin 4) (r : Residue) : ℕ :=
  match stage.val, r.1.val, r.2.val with
  | 0, 1, 2 => 400
  | 0, 1, 4 => 400
  | 0, 3, 2 => 400
  | 0, 3, 4 => 400
  | 0, 5, 2 => 400
  | 0, 5, 4 => 400
  | 1, 3, 2 => 84
  | 1, 1, 4 => 250
  | 1, 3, 4 => 84
  | 1, 5, 2 => 250
  | 2, 3, 2 => 80
  | 2, 3, 4 => 80
  | _, _, _ => 0

def dyadicFrontier (stage : Fin 3) (r : Residue) (s : State) : List UpperPoint :=
  let (r, s) := if r.1.val == 5 || r == (3, 4) then
    (reflectResidue r, reflectState s) else (r, s)
  (dyadicBags stage r).getD (stateIndex s) []

def potential (r : Residue) : ℕ :=
  if r == (1, 4) || r == (5, 2) then 1 else 0

def potentialDifference (source target : Residue) : ℤ :=
  (potential target : ℤ) - (potential source : ℤ)

def parityMatches (source target : Residue) (exponent : ℤ) : Bool :=
  (source.2 == target.2) == (exponent % 2 == 0)

def firstStrictExponent (source target : Residue) : ℤ :=
  let next := potentialDifference source target + 1
  if parityMatches source target next then next else next + 1

def strictThreshold (source target : Residue) : ℕ :=
  400 * 2 ^ (firstStrictExponent source target).toNat

def liftStage (stage : Fin 3) : Fin 4 := ⟨stage.val, by omega⟩

def nextStage (stage : Fin 3) : Fin 4 := ⟨stage.val + 1, by omega⟩

def checkDyadicEnd (stage : Fin 3) (source target : Residue) (p : UpperPoint) : Bool :=
  let startWeight := 2 ^ potential source
  let endWeight := 2 ^ potential target
  let canBeEqual := parityMatches source target (potentialDifference source target) &&
    decide (400 * endWeight ≤ startWeight * (p.1 + p.2))
  (stage != 0 || decide (p.1 + p.2 < strictThreshold source target)) &&
    (!canBeEqual || (dyadicCap (nextStage stage) target != 0 &&
      decide (startWeight * p.2 ≤ endWeight * dyadicCap (nextStage stage) target)))

def checkDyadicRun (stage : Fin 3) (r : Residue) : Bool :=
  let cap := dyadicCap (liftStage stage) r
  let f := dyadicFrontier stage r
  if cap == 0 then true else
    coversUpper (cap, 200) (f (r, false, 0)) &&
      checkClosure dyadicEdges f &&
      allStates.all fun s =>
        (f s).all fun p => (dyadicDestinations s).all fun t => checkDyadicEnd stage r t p

set_option maxRecDepth 8192 in
private theorem run012 : checkDyadicRun 0 (1, 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run014 : checkDyadicRun 0 (1, 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run032 : checkDyadicRun 0 (3, 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run034 : checkDyadicRun 0 (3, 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run052 : checkDyadicRun 0 (5, 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run054 : checkDyadicRun 0 (5, 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run132 : checkDyadicRun 1 (3, 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run114 : checkDyadicRun 1 (1, 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run134 : checkDyadicRun 1 (3, 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run152 : checkDyadicRun 1 (5, 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run232 : checkDyadicRun 2 (3, 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem run234 : checkDyadicRun 2 (3, 4) = true := by
  decide +kernel

private def checkedRuns : List (Fin 3 × Residue) := [
  (0, (1, 2)),
  (0, (1, 4)),
  (0, (3, 2)),
  (0, (3, 4)),
  (0, (5, 2)),
  (0, (5, 4)),
  (1, (3, 2)),
  (1, (1, 4)),
  (1, (3, 4)),
  (1, (5, 2)),
  (2, (3, 2)),
  (2, (3, 4))
]

private theorem checkedRuns_complete :
    (List.finRange 3).all (fun stage => allResidues.all (fun r =>
      dyadicCap (liftStage stage) r == 0 || decide ((stage, r) ∈ checkedRuns))) = true := by
  decide +kernel

private theorem dyadic_runs (stage : Fin 3) (r : Residue) :
    checkDyadicRun stage r = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkedRuns_complete stage
    (List.mem_finRange stage)) r (mem_allResidues r)
  rcases Bool.or_eq_true_iff.mp h with zero | listed
  · simp [checkDyadicRun, zero]
  · have hm : (stage, r) ∈ checkedRuns := of_decide_eq_true listed
    simp only [checkedRuns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact run012
    · exact run014
    · exact run032
    · exact run034
    · exact run052
    · exact run054
    · exact run132
    · exact run114
    · exact run134
    · exact run152
    · exact run232
    · exact run234

private theorem dyadicRun_of_pos (stage : Fin 3) (r : Residue)
    (hc : 0 < dyadicCap (liftStage stage) r) :
    coversUpper (dyadicCap (liftStage stage) r, 200) (dyadicFrontier stage r (r, false, 0)) = true ∧
    checkClosure dyadicEdges (dyadicFrontier stage r) = true ∧
    (allStates.all fun s => (dyadicFrontier stage r s).all fun p =>
      (dyadicDestinations s).all fun t => checkDyadicEnd stage r t p) = true := by
  have h := dyadic_runs stage r
  have hc' : (dyadicCap (liftStage stage) r == 0) = false := by
    simp [Nat.ne_of_gt hc]
  simpa [checkDyadicRun, hc', and_assoc] using h

private theorem dyadic_end (stage : Fin 3) (r t : Residue) {s : State} {x y : Point}
    (hc : 0 < dyadicCap (liftStage stage) r)
    (hx₁ : x.1 ≤ (dyadicCap (liftStage stage) r : ℚ)) (hx₂ : x.2 ≤ 200)
    (walk : Walk dyadicEdges (r, false, 0) x s y) (endAt : t ∈ dyadicDestinations s) :
    ∃ p : UpperPoint, y.1 ≤ (p.1 : ℚ) ∧ y.2 ≤ (p.2 : ℚ) ∧
      checkDyadicEnd stage r t p = true := by
  obtain ⟨start, closed, ends⟩ := dyadicRun_of_pos stage r hc
  have hcovered := covered_walk closed (covered_start start hx₁ hx₂) walk
  obtain ⟨p, hp, hy₁, hy₂⟩ := hcovered
  have hend := List.all_eq_true.mp ends s (mem_allStates s)
  exact ⟨p, hy₁, hy₂, List.all_eq_true.mp (List.all_eq_true.mp hend p hp) t endAt⟩

/-- The terminal sum is strictly below the smallest power-of-two ratio
that could violate the potential inequality, after the initial sum is
scaled to 400. -/
theorem dyadic_sum_bound (r t : Residue) {s : State} {x y : Point}
    (hc : 0 < dyadicCap (liftStage 0) r)
    (hx₁ : x.1 ≤ (dyadicCap (liftStage 0) r : ℚ)) (hx₂ : x.2 ≤ 200)
    (walk : Walk dyadicEdges (r, false, 0) x s y) (endAt : t ∈ dyadicDestinations s) :
    y.1 + y.2 < (strictThreshold r t : ℚ) := by
  obtain ⟨p, hy₁, hy₂, hend⟩ := dyadic_end 0 r t hc hx₁ hx₂ walk endAt
  have hp : p.1 + p.2 < strictThreshold r t := by
    have hfirst := (Bool.and_eq_true_iff.mp hend).1
    simpa using hfirst
  have hp' : (p.1 : ℚ) + (p.2 : ℚ) < (strictThreshold r t : ℚ) := by exact_mod_cast hp
  exact (add_le_add hy₁ hy₂).trans_lt hp'

/-- At equality, the next carried term, rescaled by its own sum, fits the
bound of the next stage. There is no positive cap at stage three. -/
theorem dyadic_equality_cap (stage : Fin 3) (r t : Residue) {s : State} {x y : Point}
    (hc : 0 < dyadicCap (liftStage stage) r)
    (hx₁ : x.1 ≤ (dyadicCap (liftStage stage) r : ℚ)) (hx₂ : x.2 ≤ 200)
    (walk : Walk dyadicEdges (r, false, 0) x s y) (endAt : t ∈ dyadicDestinations s)
    (parity : parityMatches r t (potentialDifference r t) = true)
    (sumEq : (2 : ℚ) ^ potential r * (y.1 + y.2) = 400 * (2 : ℚ) ^ potential t) :
    0 < dyadicCap (nextStage stage) t ∧
      (2 : ℚ) ^ potential r * y.2 ≤ (2 : ℚ) ^ potential t * (dyadicCap (nextStage stage) t : ℚ) := by
  obtain ⟨p, hy₁, hy₂, hend⟩ := dyadic_end stage r t hc hx₁ hx₂ walk endAt
  have hn : 400 * 2 ^ potential t ≤ 2 ^ potential r * (p.1 + p.2) := by
    have hn' : (400 : ℚ) * 2 ^ potential t ≤ 2 ^ potential r * ((p.1 : ℚ) + (p.2 : ℚ)) := by
      rw [← sumEq]
      exact mul_le_mul_of_nonneg_left (add_le_add hy₁ hy₂) (pow_nonneg (by decide) _)
    exact_mod_cast hn'
  have h := (Bool.and_eq_true_iff.mp hend).2
  simp only [parity, decide_eq_true hn, Bool.true_and, Bool.not_true, Bool.false_or] at h
  obtain ⟨hpos, hcap⟩ := Bool.and_eq_true_iff.mp h
  have hcp : 2 ^ potential r * p.2 ≤ 2 ^ potential t * dyadicCap (nextStage stage) t :=
    of_decide_eq_true hcap
  have hcp' : (2 : ℚ) ^ potential r * (p.2 : ℚ) ≤
      (2 : ℚ) ^ potential t * (dyadicCap (nextStage stage) t : ℚ) := by exact_mod_cast hcp
  exact ⟨Nat.pos_of_ne_zero (by simpa using hpos),
    (mul_le_mul_of_nonneg_left hy₂ (pow_nonneg (by decide) _)).trans hcp'⟩

def scalePoint (c : ℚ) (x : Point) : Point := (c * x.1, c * x.2)

theorem Walk.scale {edges : Edges} {s t : State} {x y : Point} (walk : Walk edges s x t y)
    {c : ℚ} (hc : 0 ≤ c) : Walk edges s (scalePoint c x) t (scalePoint c y) := by
  induction walk with
  | nil s x => exact .nil s _
  | @cons s v t x w y d edge update _ ih =>
    refine .cons edge ⟨mul_le_mul_of_nonneg_left update.1 hc, ?_⟩ ih
    by_cases hd : d = 0
    · subst d
      have hu : w.2 ≤ 0 := update.2
      simpa [scalePoint] using mul_le_mul_of_nonneg_left hu hc
    · have hu : (d : ℚ) * w.2 ≤ x.1 + x.2 := by
        simpa [hd] using update.2
      simpa [hd, scalePoint, mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hu hc

private theorem potential_le_one (r : Residue) : potential r ≤ 1 := by
  unfold potential
  split <;> decide

private theorem firstStrict_nonneg (r t : Residue) : 0 ≤ firstStrictExponent r t := by
  have hr := potential_le_one r
  unfold firstStrictExponent potentialDifference
  dsimp
  split <;> omega

private theorem firstStrict_min (r t : Residue) {h : ℤ}
    (parity : parityMatches r t h = true) (lt : potentialDifference r t < h) :
    firstStrictExponent r t ≤ h := by
  unfold firstStrictExponent
  dsimp
  split
  · omega
  · rename_i hn
    by_cases he : h = potentialDifference r t + 1
    · exact False.elim (hn (he ▸ parity))
    · omega

theorem dyadic_exponent_bound (r t : Residue) {s : State} {x y : Point} {h : ℤ}
    (hc : 0 < dyadicCap (liftStage 0) r)
    (hx₁ : x.1 ≤ (dyadicCap (liftStage 0) r : ℚ)) (hx₂ : x.2 ≤ 200)
    (walk : Walk dyadicEdges (r, false, 0) x s y) (endAt : t ∈ dyadicDestinations s)
    (sum : y.1 + y.2 = 400 * (2 : ℚ) ^ h) (parity : parityMatches r t h = true) :
    h ≤ potentialDifference r t := by
  by_contra! ht
  have upper := dyadic_sum_bound r t hc hx₁ hx₂ walk endAt
  have hp := zpow_le_zpow_right₀ (by decide : (1 : ℚ) ≤ 2) (firstStrict_min r t parity ht)
  have hc' : (↑(strictThreshold r t : ℕ) : ℚ) = 400 * (2 : ℚ) ^ firstStrictExponent r t := by
    simp [strictThreshold, ← zpow_natCast, Int.toNat_of_nonneg (firstStrict_nonneg r t)]
  rw [sum, hc'] at upper
  exact (not_le_of_gt upper) (mul_le_mul_of_nonneg_left hp (by decide))

/-- The start of any legal divide-by-two comparison gap has the full cap. -/
theorem dyadic_initial_cap (r : Residue)
    (cop : coprimeModSix r = true) (quotient : r.2.val = 2 ∨ r.2.val = 4) :
    dyadicCap (liftStage 0) r = 400 := by
  have checked : (allResidues.all fun u => decide
      (coprimeModSix u = true → (u.2.val = 2 ∨ u.2.val = 4) →
        dyadicCap (liftStage 0) u = 400)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r (mem_allResidues r)) cop quotient

private theorem finalCap (r : Residue) : dyadicCap (nextStage 2) r = 0 := by
  rfl

/-- A gap with an exact dyadic ratio, measured in the same coordinates
throughout the gap. The next division by two has carried coordinate
`nextCarry` and quotient `nextSum / 2`. -/
def DyadicGap (r t : Residue) (sum carry nextSum nextCarry : ℚ) : Prop :=
  ∃ s : State, ∃ y : Point,
    Walk dyadicEdges (r, false, 0) (carry, sum / 2) s y ∧
    t ∈ dyadicDestinations s ∧ nextSum = y.1 + y.2 ∧ nextCarry = y.2

private theorem scale_gap (r : Residue) (s : State) (y : Point) {sum carry : ℚ}
    (pos : 0 < sum) (walk : Walk dyadicEdges (r, false, 0) (carry, sum / 2) s y) :
    Walk dyadicEdges (r, false, 0) (400 / sum * carry, 200)
      s (scalePoint (400 / sum) y) := by
  have normalization : (400 / sum * (sum / 2) : ℚ) = 200 := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ (ne_of_gt pos)]
    exact (div_eq_iff (by decide : (2 : ℚ) ≠ 0)).mpr (by ring1)
  simpa only [scalePoint, normalization] using
    walk.scale (div_nonneg (by decide : (0 : ℚ) ≤ 400) pos.le)

/-- Equality in the potential inequality forces the next normalized carried
term into the tighter cap. After three equality gaps the cap is zero,
so the last exact equality is impossible. -/
theorem dyadic_propagate_cap (stage : Fin 3) (r t : Residue)
    {sum carry nextSum nextCarry : ℚ} (positive : 0 < sum)
    (hc : 0 < dyadicCap (liftStage stage) r)
    (carryBound : 400 * carry ≤ sum * (dyadicCap (liftStage stage) r : ℚ))
    (gap : DyadicGap r t sum carry nextSum nextCarry)
    (parity : parityMatches r t (potentialDifference r t) = true)
    (eq : (2 : ℚ) ^ potential r * nextSum = (2 : ℚ) ^ potential t * sum) :
    0 < dyadicCap (nextStage stage) t ∧
    400 * nextCarry ≤ nextSum * (dyadicCap (nextStage stage) t : ℚ) := by
  obtain ⟨s, y, walk, endAt, rfl, rfl⟩ := gap
  have hz : sum ≠ 0 := ne_of_gt positive
  have scaledWalk := scale_gap r s y positive walk
  have startBound : 400 / sum * carry ≤ (dyadicCap (liftStage stage) r : ℚ) := by
    rw [div_mul_eq_mul_div₀, div_le_iff₀ positive, mul_comm _ sum]
    exact carryBound
  have scaledEq : (2 : ℚ) ^ potential r *
      ((scalePoint (400 / sum) y).1 + (scalePoint (400 / sum) y).2) =
          400 * (2 : ℚ) ^ potential t := by
    change (2 : ℚ) ^ potential r * (400 / sum * y.1 + 400 / sum * y.2) = _
    rw [← mul_add, mul_left_comm, eq, mul_left_comm (400 / sum),
      div_mul_cancel₀ 400 hz, mul_comm]
  have cap := dyadic_equality_cap stage r t hc startBound le_rfl scaledWalk endAt parity scaledEq
  refine ⟨cap.1, ?_⟩
  have h := mul_le_mul_of_nonneg_left cap.2 positive.le
  change sum * ((2 : ℚ) ^ potential r * (400 / sum * y.2)) ≤
    sum * ((2 : ℚ) ^ potential t * (dyadicCap (nextStage stage) t : ℚ)) at h
  apply le_of_mul_le_mul_left _ (pow_pos (by decide : (0 : ℚ) < 2) (potential r))
  calc
    (2 : ℚ) ^ potential r * (400 * y.2) =
        (2 : ℚ) ^ potential r * ((400 / sum * sum) * y.2) := by
      rw [div_mul_cancel₀ 400 hz]
    _ = sum * ((2 : ℚ) ^ potential r * (400 / sum * y.2)) := by ring1
    _ ≤ sum * ((2 : ℚ) ^ potential t * (dyadicCap (nextStage stage) t : ℚ)) := h
    _ = (2 : ℚ) ^ potential r * ((y.1 + y.2) * (dyadicCap (nextStage stage) t : ℚ)) := by
      rw [← mul_assoc, mul_comm sum, ← eq, mul_assoc]

theorem dyadic_no_three_equalities {r₀ r₁ r₂ r₃ : Residue}
    {s₀ c₀ s₁ c₁ s₂ c₂ s₃ c₃ : ℚ}
    (cop : coprimeModSix r₀ = true) (quotient : r₀.2.val = 2 ∨ r₀.2.val = 4)
    (pos₀ : 0 < s₀) (pos₁ : 0 < s₁) (pos₂ : 0 < s₂) (b₀ : c₀ ≤ s₀)
    (gap₀ : DyadicGap r₀ r₁ s₀ c₀ s₁ c₁)
    (gap₁ : DyadicGap r₁ r₂ s₁ c₁ s₂ c₂)
    (gap₂ : DyadicGap r₂ r₃ s₂ c₂ s₃ c₃)
    (parity₀ : parityMatches r₀ r₁ (potentialDifference r₀ r₁) = true)
    (parity₁ : parityMatches r₁ r₂ (potentialDifference r₁ r₂) = true)
    (parity₂ : parityMatches r₂ r₃ (potentialDifference r₂ r₃) = true)
    (eq₀ : (2 : ℚ) ^ potential r₀ * s₁ = (2 : ℚ) ^ potential r₁ * s₀)
    (eq₁ : (2 : ℚ) ^ potential r₁ * s₂ = (2 : ℚ) ^ potential r₂ * s₁)
    (eq₂ : (2 : ℚ) ^ potential r₂ * s₃ = (2 : ℚ) ^ potential r₃ * s₂) : False := by
  have initial := dyadic_initial_cap r₀ cop quotient
  have hc₀ : 0 < dyadicCap (liftStage 0) r₀ := by rw [initial]; decide
  have hb₀ : 400 * c₀ ≤ s₀ * (dyadicCap (liftStage 0) r₀ : ℚ) := by
    rw [initial, mul_comm s₀]
    exact mul_le_mul_of_nonneg_left b₀ (by decide)
  have h₁ := dyadic_propagate_cap 0 r₀ r₁ pos₀ hc₀ hb₀ gap₀ parity₀ eq₀
  have h₂ := dyadic_propagate_cap 1 r₁ r₂ pos₁ h₁.1 h₁.2 gap₁ parity₁ eq₁
  have h₃ := dyadic_propagate_cap 2 r₂ r₃ pos₂ h₂.1 h₂.2 gap₂ parity₂ eq₂
  have h := h₃.1
  rw [finalCap] at h
  exact (Nat.lt_irrefl _) h

/-- A power-of-two gap cannot increase the sum after dividing each sum by
the power of two prescribed by its residue potential. -/
theorem dyadic_gap_exponent_bound (r t : Residue) {sum carry nextSum nextCarry : ℚ} {h : ℤ}
    (positive : 0 < sum) (share : carry ≤ sum)
    (cop : coprimeModSix r = true) (quotient : r.2.val = 2 ∨ r.2.val = 4)
    (gap : DyadicGap r t sum carry nextSum nextCarry)
    (ratio : nextSum = sum * (2 : ℚ) ^ h) (parity : parityMatches r t h = true) :
    h ≤ potentialDifference r t := by
  obtain ⟨s, y, walk, endAt, rfl, _⟩ := gap
  have init := dyadic_initial_cap r cop quotient
  have hc : 0 < dyadicCap (liftStage 0) r := by rw [init]; decide
  have hf : 0 ≤ (400 : ℚ) / sum := div_nonneg (by decide) positive.le
  have scale : (400 : ℚ) / sum * sum = 400 := div_mul_cancel₀ _ (ne_of_gt positive)
  have bound : 400 / sum * carry ≤ (dyadicCap (liftStage 0) r : ℚ) := by
    calc
      400 / sum * carry ≤ 400 / sum * sum := mul_le_mul_of_nonneg_left share hf
      _ = (dyadicCap (liftStage 0) r : ℚ) := by simpa [init] using scale
  have exactSum :
      (scalePoint (400 / sum) y).1 + (scalePoint (400 / sum) y).2 = 400 * (2 : ℚ) ^ h := by
    change 400 / sum * y.1 + 400 / sum * y.2 = _
    rw [← mul_add, ratio, ← mul_assoc, scale]
  exact dyadic_exponent_bound r t hc bound le_rfl
    (scale_gap r s y positive walk) endAt exactSum parity

private theorem two_pow_mod_six (n : ℕ) (pos : 0 < n) :
    2 ^ n % 6 = if n % 2 = 0 then 4 else 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    rw [pow_succ, Nat.mul_mod, ih (Nat.pos_of_ne_zero hn)]
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']

/-- The output residues of two nontrivial powers of two encode the parity
of the exponent difference. -/
theorem dyadic_residue_parity (r t : Residue) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hr : r.2.val = 2 ^ i % 6) (ht : t.2.val = 2 ^ j % 6) :
    parityMatches r t ((j : ℤ) - (i : ℤ)) = true := by
  have he : r.2 = t.2 ↔ i % 2 = j % 2 := by
    rw [Fin.ext_iff, hr, ht, two_pow_mod_six i hi, two_pow_mod_six j hj]
    by_cases h₁ : i % 2 = 0 <;> by_cases h₂ : j % 2 = 0 <;> simp [h₁, h₂] <;> omega
  have hz : ((j : ℤ) - (i : ℤ)) % 2 = 0 ↔ i % 2 = j % 2 := by omega
  by_cases hn : i % 2 = j % 2
  · simp [parityMatches, he.mpr hn, hz.mpr hn]
  · simp [parityMatches, mt he.mp hn, mt hz.mp hn]

theorem scalarCapacity_positive (s : State) (start : scalarStart s = true) :
    0 < scalarCapacity s.1 s.2.2 := by
  have table : (allStates.all fun v =>
      decide (scalarStart v = true → 0 < scalarCapacity v.1 v.2.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table s (mem_allStates s)) start

/-- An arbitrary positive starting coordinate can be rescaled to the
certified capacity. The next carried coordinate divided by its capacity
decreases by at least the factor 999/1000. -/
theorem noTwo_phase_bound_scaled {s v t : State} {a b c : ℚ}
    (hs : scalarStart s = true) (positive : 0 < a)
    (walk : Walk (ordinaryEdges false) s (a, 0) v (b, c))
    (reset : t ∈ resetDestinations v) :
    1000 * (scalarCapacity s.1 s.2.2 : ℚ) * c ≤
      999 * (scalarCapacity t.1 t.2.2 : ℚ) * a := by
  let capacity : ℚ := scalarCapacity s.1 s.2.2
  have hpos : 0 < capacity := by
    change (0 : ℚ) < (scalarCapacity s.1 s.2.2 : ℚ)
    exact_mod_cast (scalarCapacity_positive s hs)
  have scale : capacity / a * a = capacity := div_mul_cancel₀ _ (ne_of_gt positive)
  have scaled := walk.scale (div_nonneg hpos.le positive.le)
  have bound := noTwo_phase_bound hs
    (show (scalePoint (capacity / a) (a, 0)).1 ≤ capacity from le_of_eq scale)
    (show (scalePoint (capacity / a) (a, 0)).2 ≤ 0 by simp [scalePoint])
    scaled reset
  have result := mul_le_mul_of_nonneg_right bound positive.le
  change 1000 * (capacity / a * c) * a ≤ 999 * (scalarCapacity t.1 t.2.2 : ℚ) * a at result
  calc
    1000 * capacity * c = 1000 * (capacity / a * a) * c := by rw [scale]
    _ = 1000 * (capacity / a * c) * a := by ring1
    _ ≤ _ := result

/-- A strict potential inequality costs at least a factor of two because
the exponent difference is an integer. -/
theorem dyadic_gap_weighted {r t : Residue} {sum nextSum : ℚ} {h : ℤ}
    (pos : 0 ≤ sum) (ratio : nextSum = sum * (2 : ℚ) ^ h)
    (bound : h ≤ potentialDifference r t) :
    (2 : ℚ) ^ potential r * nextSum ≤ (2 : ℚ) ^ potential t * sum ∧
    (h = potentialDifference r t →
      (2 : ℚ) ^ potential r * nextSum = (2 : ℚ) ^ potential t * sum) ∧
    (h < potentialDifference r t →
      2 * ((2 : ℚ) ^ potential r * nextSum) ≤ (2 : ℚ) ^ potential t * sum) := by
  have two : (2 : ℚ) ≠ 0 := by decide
  have identity : (2 : ℚ) ^ potential r * (sum * (2 : ℚ) ^ potentialDifference r t) =
      (2 : ℚ) ^ potential t * sum := by
    rw [potentialDifference, zpow_sub₀ two, zpow_natCast, zpow_natCast,
      mul_left_comm, mul_comm ((2 : ℚ) ^ potential r), div_mul_cancel₀ _ (pow_ne_zero _ two), mul_comm]
  have le (j : ℤ) (hj : j ≤ potentialDifference r t) :
      (2 : ℚ) ^ potential r * (sum * (2 : ℚ) ^ j) ≤ (2 : ℚ) ^ potential t * sum := by
    rw [← identity]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by decide) hj) pos) (pow_nonneg (by decide) _)
  refine ⟨ratio ▸ le h bound, fun he => ?_, fun hlt => ?_⟩
  · rw [ratio, he, identity]
  · calc
      2 * ((2 : ℚ) ^ potential r * nextSum) =
          (2 : ℚ) ^ potential r * (sum * (2 : ℚ) ^ (h + 1)) := by
        rw [ratio, zpow_add₀ two, zpow_one]
        ring1
      _ ≤ _ := le (h + 1) (by omega)

end A117339Comparison

end

-- oeis-a117339-infinite-comparison
section

/-!
# Descent in infinite A117339 comparison paths

This file applies the finite comparison certificate to consecutive resets and
consecutive divisions by two. Its hypotheses describe the comparison sequence
obtained from an escaping orbit in the mathematical proof.
-/

namespace A117339Comparison

set_option maxHeartbeats 3000000 in
private theorem no_constant_drop (height : ℕ → ℚ) (nonneg : ∀ n, 0 ≤ height n)
    (drop : ∀ n, height (n + 1) + 1 ≤ height n) : False := by
  have bound (n : ℕ) : height n + (n : ℚ) ≤ height 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      calc
        _ = (height (n + 1) + 1) + (n : ℚ) := by ring1
        _ ≤ height n + (n : ℚ) := add_le_add (drop n) (le_refl (n : ℚ))
        _ ≤ _ := ih
  let B := (height 0).ceil.natAbs
  have hB : height 0 ≤ (B : ℚ) := by
    refine Rat.le_ceil.trans ?_
    rw [Rat.le_iff]
    simp only [Rat.num_intCast, Rat.den_intCast, Rat.num_natCast, Rat.den_natCast,
      Int.natCast_one, Int.mul_one]
    dsimp [B]
    omega
  have hbad : ((B + 1 : ℕ) : ℚ) ≤ B := calc
    _ ≤ height (B + 1) + ((B + 1 : ℕ) : ℚ) := le_add_of_nonneg_left (nonneg _)
    _ ≤ height 0 := bound _
    _ ≤ _ := hB
  exact Nat.not_succ_le_self B (by exact_mod_cast hbad)

set_option maxHeartbeats 3000000 in
theorem no_uniform_contraction (height : ℕ → ℚ) {delta c : ℚ}
    (positive : 0 < delta) (lower : ∀ n, delta ≤ height n)
    (step : ∀ n, c * height (n + 1) ≤ (c - 1) * height n) (c_nonneg : 0 ≤ c) : False := by
  let scaled := fun n => c * height n / delta
  refine no_constant_drop scaled (fun n => div_nonneg (mul_nonneg c_nonneg (positive.le.trans (lower n)))
    positive.le) fun n => ?_
  change c * height (n + 1) / delta + 1 ≤ c * height n / delta
  rw [← div_self (ne_of_gt positive), ← add_div, div_le_div_iff_of_pos_right positive]
  calc
    _ ≤ (c - 1) * height n + delta := add_le_add (step n) (le_refl delta)
    _ ≤ (c - 1) * height n + height n := add_le_add (le_refl ((c - 1) * height n)) (lower n)
    _ = _ := by ring1

private theorem capacity_le (s : State) : scalarCapacity s.1 s.2.2 ≤ 1003 := by
  have checked : (allStates.all fun u => decide (scalarCapacity u.1 u.2.2 ≤ 1003)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked s (mem_allStates s))

/-- An infinite list of consecutive reset phases using no division by two
has carried coordinates arbitrarily close to zero. -/
theorem no_uniform_lower_bound_at_resets (state : ℕ → State) (carry : ℕ → ℚ)
    (start : ∀ n, scalarStart (state n) = true)
    (phases : ∀ n, ∃ v : State, ∃ b : ℚ,
      Walk (ordinaryEdges false) (state n) (carry n, 0) v (b, carry (n + 1)) ∧
        state (n + 1) ∈ resetDestinations v)
    {epsilon : ℚ} (positive : 0 < epsilon) (lower : ∀ n, epsilon ≤ carry n) : False := by
  let cap := fun n => (scalarCapacity (state n).1 (state n).2.2 : ℚ)
  let height := fun n => carry n / cap n
  have capPos (n : ℕ) : 0 < cap n := by
    change (0 : ℚ) < (scalarCapacity (state n).1 (state n).2.2 : ℚ)
    exact_mod_cast scalarCapacity_positive _ (start n)
  have capUpper (n : ℕ) : cap n ≤ 1003 := by
    change (scalarCapacity (state n).1 (state n).2.2 : ℚ) ≤ 1003
    exact_mod_cast capacity_le (state n)
  refine no_uniform_contraction height (delta := epsilon / 1003) (c := 1000)
      (div_pos positive (by decide)) ?_ ?_ (by decide)
  · intro n
    have numerator : epsilon * cap n ≤ carry n * 1003 :=
      mul_le_mul (lower n) (capUpper n) (capPos n).le (positive.le.trans (lower n))
    exact (div_le_div_iff₀ (by decide : (0 : ℚ) < 1003) (capPos n)).mpr numerator
  · intro n
    obtain ⟨v, b, walk, hreset⟩ := phases n
    have h := noTwo_phase_bound_scaled (start n) (positive.trans_le (lower n)) walk hreset
    change 1000 * cap n * carry (n + 1) ≤ 999 * cap (n + 1) * carry n at h
    change 1000 * (carry (n + 1) / cap (n + 1)) ≤ (1000 - 1) * (carry n / cap n)
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_div_iff₀ (capPos _) (capPos _)).mpr
    have k : (1000 - 1 : ℚ) = 999 := by ring1
    rw [k]
    calc
      _ = 1000 * cap n * carry (n + 1) := by ring1
      _ ≤ 999 * cap (n + 1) * carry n := h
      _ = _ := by ring1

/-- The potential-adjusted sum loses a factor of two in every three
consecutive dyadic gaps. A positive uniform lower bound is impossible. -/
theorem no_uniform_lower_bound_at_dyadics (residue : ℕ → Residue) (sum carry : ℕ → ℚ)
    (share : ∀ n, carry n ≤ sum n)
    (coprime : ∀ n, coprimeModSix (residue n) = true)
    (quotient : ∀ n, (residue n).2.val = 2 ∨ (residue n).2.val = 4)
    (gaps : ∀ n, DyadicGap (residue n) (residue (n + 1))
      (sum n) (carry n) (sum (n + 1)) (carry (n + 1)))
    (ratios : ∀ n, ∃ h : ℤ, sum (n + 1) = sum n * (2 : ℚ) ^ h ∧
      parityMatches (residue n) (residue (n + 1)) h = true)
    {epsilon : ℚ} (positive : 0 < epsilon) (lower : ∀ n, epsilon ≤ sum n) : False := by
  classical
  choose exponent ratio parity using ratios
  let weight := fun n => (2 : ℚ) ^ potential (residue n)
  let height := fun n => sum n / weight n
  let diff := fun n => potentialDifference (residue n) (residue (n + 1))
  have sumPos (n : ℕ) : 0 < sum n := positive.trans_le (lower n)
  have weightPos (n : ℕ) : 0 < weight n := pow_pos (by decide) _
  have weightLe (n : ℕ) : weight n ≤ 2 := by
    dsimp [weight, potential]
    split <;> simp
  have exponentLe (n : ℕ) : exponent n ≤ diff n :=
    dyadic_gap_exponent_bound _ _ (sumPos n) (share n) (coprime n) (quotient n)
      (gaps n) (ratio n) (parity n)
  have weighted (n : ℕ) := dyadic_gap_weighted (sumPos n).le (ratio n) (exponentLe n)
  have mono (n : ℕ) : height (n + 1) ≤ height n := by
    apply (div_le_div_iff₀ (weightPos _) (weightPos _)).mpr
    rw [mul_comm (sum (n + 1)), mul_comm (sum n)]
    exact (weighted n).1
  have half (n : ℕ) (h : exponent n < diff n) : 2 * height (n + 1) ≤ height n := by
    change 2 * (sum (n + 1) / weight (n + 1)) ≤ sum n / weight n
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (weightPos _) (weightPos _)).mpr
    calc
      _ = 2 * (weight n * sum (n + 1)) := by ring1
      _ ≤ weight (n + 1) * sum n := (weighted n).2.2 h
      _ = _ := mul_comm _ _
  have blocked (n : ℕ) : ¬ (exponent n = diff n ∧
      exponent (n + 1) = diff (n + 1) ∧ exponent (n + 2) = diff (n + 2)) := by
    rintro ⟨h₀, h₁, h₂⟩
    have pm (k : ℕ) (h : exponent k = diff k) :
        parityMatches (residue k) (residue (k + 1)) (diff k) = true := h ▸ parity k
    exact dyadic_no_three_equalities (coprime n) (quotient n) (sumPos n)
      (sumPos (n + 1)) (sumPos (n + 2)) (share n) (gaps n) (gaps (n + 1)) (gaps (n + 2))
      (pm n h₀) (pm (n + 1) h₁) (pm (n + 2) h₂)
      ((weighted n).2.1 h₀) ((weighted (n + 1)).2.1 h₁) ((weighted (n + 2)).2.1 h₂)
  have block (n : ℕ) : 2 * height (n + 3) ≤ height n := by
    by_cases h₀ : exponent n < diff n
    · exact (mul_le_mul_of_nonneg_left ((mono (n + 2)).trans (mono (n + 1))) (by decide)).trans (half n h₀)
    by_cases h₁ : exponent (n + 1) < diff (n + 1)
    · exact ((mul_le_mul_of_nonneg_left (mono (n + 2)) (by decide)).trans
        (half (n + 1) h₁)).trans (mono n)
    have h₂ : exponent (n + 2) < diff (n + 2) := by
      by_contra! hn
      exact blocked n ⟨le_antisymm (exponentLe n) (le_of_not_gt h₀),
        le_antisymm (exponentLe _) (le_of_not_gt h₁), le_antisymm (exponentLe _) hn⟩
    exact (half (n + 2) h₂).trans ((mono (n + 1)).trans (mono n))
  refine no_uniform_contraction (fun n => height (3 * n)) (delta := epsilon / 2) (c := 2)
      (div_pos positive (by decide)) ?_ ?_ (by decide)
  · intro n
    apply (div_le_div_iff₀ (by decide : (0 : ℚ) < 2) (weightPos _)).mpr
    exact mul_le_mul (lower _) (weightLe _) (weightPos _).le (sumPos _).le
  · intro n
    rw [Nat.mul_succ]
    have k : (2 - 1 : ℚ) = 1 := by ring1
    rw [k, one_mul]
    exact block _

theorem consecutive_marked_positions (event : ℕ → Prop) (start : ℕ)
    (cofinal : ∀ a, ∃ i, a ≤ i ∧ event i) :
    ∃ f : ℕ → ℕ, (∀ n, start ≤ f n ∧ event (f n)) ∧
      (∀ n, f n < f (n + 1)) ∧
      (∀ n i, f n < i → i < f (n + 1) → ¬ event i) := by
  classical
  let next (a : ℕ) := Nat.find (cofinal a)
  have atLeast (a : ℕ) : a ≤ next a := (Nat.find_spec (cofinal a)).1
  have marked (a : ℕ) : event (next a) := (Nat.find_spec (cofinal a)).2
  let f : ℕ → ℕ := Nat.rec (next start) (fun _ i => next (i + 1))
  have hs (n : ℕ) : f n < f (n + 1) := Nat.lt_of_succ_le (atLeast (f n + 1))
  have firstBound (n : ℕ) : start ≤ f n := by
    induction n with
    | zero => exact atLeast start
    | succ n ih => exact ih.trans (hs n).le
  refine ⟨f, fun n => ⟨firstBound n, ?_⟩, hs, fun n i hn hi he => ?_⟩
  · cases n with
    | zero => exact marked start
    | succ n => exact marked (f n + 1)
  · exact Nat.find_min (cofinal (f n + 1)) hi ⟨Nat.succ_le_of_lt hn, he⟩

theorem walk_of_interval (edges : Edges) (state : ℕ → State) (point : ℕ → Point)
    {lo hi : ℕ} (ordered : lo ≤ hi)
    (steps : ∀ i, lo ≤ i → i < hi →
      ∃ d : ℕ, (state (i + 1), d) ∈ edges (state i) ∧
        FitsUpdate d (point i) (point (i + 1))) :
    Walk edges (state lo) (point lo) (state hi) (point hi) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction len generalizing lo with
  | zero => exact .nil _ _
  | succ len ih =>
    obtain ⟨d, edge, update⟩ := steps lo le_rfl (by omega)
    have rest : Walk edges (state (lo + 1)) (point (lo + 1))
        (state ((lo + 1) + len)) (point ((lo + 1) + len)) := by
      apply ih (by omega)
      intro i hlo hhi
      exact steps i (by omega) (by omega)
    have endpoint : (lo + 1) + len = lo + (len + 1) := by omega
    rw [endpoint] at rest
    exact .cons edge update rest

private theorem scalarStart_of_reset {s t : State} (h : t ∈ resetDestinations s) :
    scalarStart t = true := by
  rcases s with ⟨r, odd, count⟩
  obtain ⟨c, hfilter, rfl⟩ := List.mem_map.mp h
  have hc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hfilter).2).1
  change coprimeModSix (successor r c) = true at hc
  change (coprimeModSix (successor r c) && !false && afterResetCount count != 0) = true
  simp only [hc, Bool.not_false, Bool.true_and]
  unfold afterResetCount
  split <;> decide

private theorem residue_of_dyadic {s : State} {t : Residue} (ht : t ∈ dyadicDestinations s) :
    coprimeModSix t = true ∧ (t.2.val = 2 ∨ t.2.val = 4) := by
  rcases s with ⟨r, odd, count⟩
  change t ∈ (if odd && count == 2 then
    ((List.finRange 6).filter fun c =>
      coprimeModSix (successor r c) && congruent r c 2 &&
        (c.val == 2 || c.val == 4)).map (successor r) else []) at ht
  split at ht
  · obtain ⟨c, hfilter, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hc, hquotient⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hfilter).2
    exact ⟨(Bool.and_eq_true_iff.mp hc).1, by simpa [successor] using hquotient⟩
  · exact (List.not_mem_nil ht).elim

/-- A rational comparison trajectory, with each edge denominator recording
either a reset (0), division by two (2), or an admissible lower bound on
an ordinary divisor. The two smooth-sum spacing rules are recorded in
the allowed residue transitions. -/
structure Orbit where
  state : ℕ → State
  point : ℕ → Point
  divisor : ℕ → ℕ
  first_nonneg : ∀ i, 0 ≤ (point i).1
  carry : ∀ i, (point (i + 1)).1 = (point i).2
  reset : ∀ i, divisor i = 0 →
    state (i + 1) ∈ resetDestinations (state i) ∧ (point (i + 1)).2 = 0
  dyadic : ∀ i, divisor i = 2 →
    (state (i + 1)).1 ∈ dyadicDestinations (state i) ∧
    state (i + 1) = ((state (i + 1)).1, false, 0) ∧
    (point (i + 1)).2 = ((point i).1 + (point i).2) / 2
  ordinary : ∀ i, divisor i ≠ 0 → divisor i ≠ 2 →
    (state (i + 1), divisor i) ∈ ordinaryEdges false (state i) ∧
    FitsUpdate (divisor i) (point i) (point (i + 1))
  even_ordinary : ∀ i j, j < i → divisor j = 2 → divisor i ≠ 0 → divisor i ≠ 2 →
    (state (i + 1), divisor i) ∈ ordinaryEdges true (state i)

def Orbit.sum (o : Orbit) (i : ℕ) : ℚ := (o.point i).1 + (o.point i).2

private theorem Orbit.no_uniform_lower_bound_after_last_dyadic (o : Orbit) (start : ℕ)
    (noTwo : ∀ i ≥ start, o.divisor i ≠ 2)
    (resets : ∀ n, ∃ i ≥ n, o.divisor i = 0)
    {epsilon : ℚ} (positive : 0 < epsilon) (lower : ∀ i, epsilon ≤ o.sum i) : False := by
  obtain ⟨r, resetAt, increasing, consecutive⟩ :=
    consecutive_marked_positions (fun i => o.divisor i = 0) start resets
  let s := fun n => o.state (r n + 1)
  let c := fun n => (o.point (r n + 1)).1
  have zero (n : ℕ) : (o.point (r n + 1)).2 = 0 := (o.reset _ (resetAt n).2).2
  refine no_uniform_lower_bound_at_resets s c (fun n => scalarStart_of_reset (o.reset _ (resetAt n).2).1)
    ?_ positive ?_
  · intro n
    have ord : r n + 1 ≤ r (n + 1) := Nat.succ_le_of_lt (increasing n)
    have walk := walk_of_interval (ordinaryEdges false) o.state o.point ord (fun i hli hui => by
      have nonzero := consecutive n i (by omega) hui
      obtain ⟨edge, update⟩ := o.ordinary i nonzero (noTwo i (by have := (resetAt n).1; omega))
      exact ⟨o.divisor i, edge, update⟩)
    have hstart : o.point (r n + 1) = (c n, 0) := Prod.ext rfl (zero n)
    have hend : o.point (r (n + 1)) = ((o.point (r (n + 1))).1, c (n + 1)) :=
      Prod.ext rfl (o.carry _).symm
    rw [hstart, hend] at walk
    exact ⟨_, _, walk, (o.reset _ (resetAt (n + 1)).2).1⟩
  · intro n
    simpa [Orbit.sum, c, zero n] using lower (r n + 1)

private theorem Orbit.no_uniform_lower_bound_with_cofinal_dyadics (o : Orbit)
    (cofinal : ∀ n, ∃ i ≥ n, o.divisor i = 2)
    (ratios : ∀ i j, i < j → o.divisor i = 2 → o.divisor j = 2 →
      ∃ h : ℤ, o.sum j = o.sum i * (2 : ℚ) ^ h ∧
        parityMatches (o.state (i + 1)).1 (o.state (j + 1)).1 h = true)
    {epsilon : ℚ} (positive : 0 < epsilon) (lower : ∀ i, epsilon ≤ o.sum i) : False := by
  obtain ⟨d, dyadicAt, increasing, consecutive⟩ :=
    consecutive_marked_positions (fun i => o.divisor i = 2) 0 cofinal
  let r := fun n => (o.state (d n + 1)).1
  let sum := fun n => o.sum (d n)
  let carry := fun n => (o.point (d n)).2
  have dest (n : ℕ) := (o.dyadic (d n) (dyadicAt n).2).1
  refine no_uniform_lower_bound_at_dyadics r sum carry
    (fun n => le_add_of_nonneg_left (o.first_nonneg (d n)))
    (fun n => (residue_of_dyadic (dest n)).1) (fun n => (residue_of_dyadic (dest n)).2)
    ?_ (fun n => ratios _ _ (increasing n) (dyadicAt n).2 (dyadicAt (n + 1)).2)
    positive (fun n => lower (d n))
  intro n
  have ord : d n + 1 ≤ d (n + 1) := Nat.succ_le_of_lt (increasing n)
  have walk := walk_of_interval dyadicEdges o.state o.point ord (fun i hli hui => by
    have notTwo := consecutive n i (by omega) hui
    have first := (o.carry i).le
    by_cases hz : o.divisor i = 0
    · obtain ⟨edge, second⟩ := o.reset i hz
      have hed : (o.state (i + 1), 0) ∈ dyadicEdges (o.state i) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, edge, rfl⟩)
      exact ⟨0, hed, ⟨first, second.le⟩⟩
    · have edge := o.even_ordinary i (d n) (by omega) (dyadicAt n).2 hz notTwo
      exact ⟨_, List.mem_append_left _ edge, (o.ordinary i hz notTwo).2⟩)
  have hs : o.state (d n + 1) = (r n, false, 0) := (o.dyadic _ (dyadicAt n).2).2.1
  have hx : o.point (d n + 1) = (carry n, sum n / 2) :=
    Prod.ext (o.carry _) (o.dyadic _ (dyadicAt n).2).2.2
  rw [hs, hx] at walk
  exact ⟨_, _, walk, dest (n + 1), rfl, rfl⟩

/-- No infinite comparison satisfying the spacing, parity, and dyadic-ratio
constraints can maintain a positive lower bound on all sums. -/
theorem Orbit.no_uniform_lower_bound (o : Orbit)
    (resets : ∀ n, ∃ i ≥ n, o.divisor i = 0)
    (ratios : ∀ i j, i < j → o.divisor i = 2 → o.divisor j = 2 →
      ∃ h : ℤ, o.sum j = o.sum i * (2 : ℚ) ^ h ∧
        parityMatches (o.state (i + 1)).1 (o.state (j + 1)).1 h = true)
    {epsilon : ℚ} (positive : 0 < epsilon) (lower : ∀ i, epsilon ≤ o.sum i) : False := by
  classical
  by_cases h : ∀ n, ∃ i ≥ n, o.divisor i = 2
  · exact o.no_uniform_lower_bound_with_cofinal_dyadics h ratios positive lower
  · obtain ⟨start, start_spec⟩ : ∃ start, ∀ i, ¬ (start ≤ i ∧ o.divisor i = 2) := by
      simpa only [not_forall, not_exists] using h
    exact o.no_uniform_lower_bound_after_last_dyadic start
      (fun i hi hd => start_spec i ⟨hi, hd⟩) resets positive lower

end A117339Comparison

end

-- oeis-a117339-dyadic-alignment
section

/-!
# Dyadic comparison labels from exact marked-sum alignment

One division by two forces all exactly aligned sums to be even in
sufficiently large windows. A pair of divisions by two also supplies
an integral exponent difference and its parity label.
-/

namespace A117339DyadicAlignment
open A117339Spacing A117339Seeds A117339Comparison OMA.S_oeis_a117339

theorem divisor_two_pow {s : ℕ} (hs : 2 ≤ s) (dyadic : stepDivisor s = 2) :
    ∃ e : ℕ, 0 < e ∧ s = 2 ^ (e + 1) ∧ reduceSum s = 2 ^ e := by
  have hp : ¬ s.Prime := by
    intro h
    simp [stepDivisor, h] at dyadic
  have largest := (composite_divisor s hs hp).2
  have power : s = 2 ^ s.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hq hd =>
      le_antisymm ((largest _ hq hd).trans_eq dyadic) hq.two_le)
  have hn : 1 < s.primeFactorsList.length := by
    by_contra! small
    have cases : s.primeFactorsList.length = 0 ∨ s.primeFactorsList.length = 1 := by omega
    rcases cases with h | h
    · rw [h] at power
      simp at power
      omega
    · rw [h] at power
      simp at power
      exact hp (power ▸ Nat.prime_two)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.primeFactorsList.length ≠ 0)
  rw [he] at power hn
  have eq := (divisor_spec hs).2
  rw [dyadic] at eq
  have eq' : 2 * reduceSum s = 2 * 2 ^ e :=
    eq.trans (by simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ e)] using power)
  exact ⟨e, by omega, power, by omega⟩

/-- The fixed denominator of an exact ratio is eventually smaller than the
power of two. Its paired integer must then be even. -/
theorem even_of_aligned_power_two {s t u v : ℕ}
    (vpos : 0 < v) (larger : v < s) (power : ∃ e : ℕ, s = 2 ^ e)
    (ratio : (t : ℚ) / (s : ℚ) = (u : ℚ) / (v : ℚ)) : 2 ∣ t := by
  have sp : 0 < s := vpos.trans larger
  have nzS : (s : ℚ) ≠ 0 := by exact_mod_cast sp.ne'
  have nzV : (v : ℚ) ≠ 0 := by exact_mod_cast vpos.ne'
  have eqn : t * v = u * s := by exact_mod_cast (div_eq_div_iff nzS nzV).mp ratio
  by_contra odd
  obtain ⟨e, rfl⟩ := power
  have hc : (2 ^ e).Coprime t := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left _
  have d : 2 ^ e ∣ t * v := ⟨u, by rw [eqn, Nat.mul_comm]⟩
  exact (not_le_of_gt larger) (Nat.le_of_dvd vpos (hc.dvd_of_dvd_mul_left d))

/-- An exactly aligned pair of divide-by-two sums supplies the dyadic
ratio and residue parity expected by the infinite comparison theorem. -/
theorem ratio_and_parity {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (twoS : stepDivisor s = 2) (twoT : stepDivisor t = 2)
    {r z : Residue} (labelS : r.2.val = reduceSum s % 6) (labelT : z.2.val = reduceSum t % 6)
    {u v : ℚ} (up : 0 < u) (aligned : v / u = (t : ℚ) / (s : ℚ)) :
    ∃ h : ℤ, v = u * (2 : ℚ) ^ h ∧ parityMatches r z h = true := by
  obtain ⟨i, hi, eqS, quoS⟩ := divisor_two_pow hs twoS
  obtain ⟨j, hj, eqT, quoT⟩ := divisor_two_pow ht twoT
  refine ⟨(j : ℤ) - (i : ℤ), ?_, dyadic_residue_parity r z hi hj
    (labelS.trans (by rw [quoS])) (labelT.trans (by rw [quoT]))⟩
  have ratio : (t : ℚ) / (s : ℚ) = (2 : ℚ) ^ ((j : ℤ) - (i : ℤ)) := by
    rw [eqS, eqT, Nat.cast_pow, Nat.cast_pow, zpow_sub₀ (by decide : (2 : ℚ) ≠ 0),
      zpow_natCast, zpow_natCast, pow_succ, pow_succ]
    simp only [Nat.cast_ofNat]
    rw [mul_comm ((2 : ℚ) ^ j), mul_comm ((2 : ℚ) ^ i), mul_div_mul_left _ _ (by decide)]
  rw [ratio] at aligned
  exact ((div_eq_iff up.ne').mp aligned).trans (mul_comm _ _)

end A117339DyadicAlignment

end

-- oeis-a117339-edge-bridge
section

/-!
# Actual A117339 updates in the finite comparison graph

For a large composite divisor the graph uses the smallest allowed
denominator in its residue class. An omitted quotient has a reset edge
with the same residue labels as the actual update.
-/

namespace A117339EdgeBridge

open A117339Comparison A117339FiveSmooth A117339Spacing A117339Seeds
open OMA.S_oeis_a117339

def residues (a b : ℕ) : Residue := (res a, res b)

theorem coprime_residues {a b : ℕ} (h : a.Coprime b) :
    coprimeModSix (residues a b) = true := by
  let g := ((a % 6).gcd (b % 6)).gcd 6
  have h6 : g ∣ 6 := Nat.gcd_dvd_right _ _
  have hpair : g ∣ (a % 6).gcd (b % 6) := Nat.gcd_dvd_left _ _
  have ha : g ∣ a := (Nat.dvd_mod_iff h6).mp (hpair.trans (Nat.gcd_dvd_left _ _))
  have hb : g ∣ b := (Nat.dvd_mod_iff h6).mp (hpair.trans (Nat.gcd_dvd_right _ _))
  have one : g ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd ha hb
  exact beq_iff_eq.mpr (Nat.dvd_one.mp one)

theorem successor_coprime {a b : ℕ} (hs : 2 ≤ a + b) (h : a.Coprime b) :
    b.Coprime (reduceSum (a + b)) := by
  have divides : reduceSum (a + b) ∣ a + b :=
    ⟨stepDivisor (a + b), by rw [Nat.mul_comm]; exact (divisor_spec hs).2.symm⟩
  exact Nat.Coprime.coprime_dvd_right divides (Nat.coprime_add_self_right.mpr h.symm)

theorem term_pair_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (i : ℕ) :
    (term a b i).Coprime (term a b (i + 1)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hx := positive_term a b i ha hb
    have hy := positive_term a b (i + 1) ha hb
    exact successor_coprime (by omega) ih

theorem update_congruent {a b d : ℕ} (hs : 2 ≤ a + b)
    (hd : d % 6 = stepDivisor (a + b) % 6) :
    congruent (residues a b) (res (reduceSum (a + b))) d = true := by
  apply beq_iff_eq.mpr
  change (a % 6 + b % 6) % 6 = (d * (reduceSum (a + b) % 6)) % 6
  rw [← Nat.add_mod, Nat.mul_mod d, Nat.mod_mod, hd, ← Nat.mul_mod, (divisor_spec hs).2]

private theorem prime_of_large_divisor {s : ℕ} (hs : 2 ≤ s) (large : 5 < stepDivisor s) :
    (stepDivisor s).Prime := by
  have composite : ¬ s.Prime := by
    intro prime
    simp [stepDivisor, prime] at large
  exact (composite_divisor s hs composite).1

/-- Use the graph's rough denominator for an actual divisor above five. -/
def comparisonDivisor (d : ℕ) : ℕ :=
  if 5 < d then
    if d % 6 = 1 then 7 else 11
  else d

def edgeDivisor (s : ℕ) : ℕ := comparisonDivisor (stepDivisor s)

theorem edgeDivisor_spec {s : ℕ} (hs : 2 ≤ s) :
    0 < edgeDivisor s ∧ edgeDivisor s ≤ stepDivisor s ∧
      edgeDivisor s % 6 = stepDivisor s % 6 := by
  by_cases large : 5 < stepDivisor s
  · have prime := prime_of_large_divisor hs large
    rcases primeRes _ prime large with one | five
    · simp [edgeDivisor, comparisonDivisor, large, one]
      omega
    · simp [edgeDivisor, comparisonDivisor, large, five]
      omega
  · simpa [edgeDivisor, comparisonDivisor, large] using (divisor_spec hs).1

theorem fits_edgeDivisor {s : ℕ} (hs : 2 ≤ s) {x y : Point} (nonneg : 0 ≤ y.2)
    (carry : y.1 = x.2) (update : (stepDivisor s : ℚ) * y.2 = x.1 + x.2) :
    FitsUpdate (edgeDivisor s) x y := by
  obtain ⟨pos, bound, _⟩ := edgeDivisor_spec hs
  have boundRat : (edgeDivisor s : ℚ) ≤ (stepDivisor s : ℚ) := by exact_mod_cast bound
  exact ⟨carry.le, by
    simpa only [if_neg pos.ne'] using (mul_le_mul_of_nonneg_right boundRat nonneg).trans_eq update⟩

private theorem divisor_small_cases {s : ℕ} (hs : 2 ≤ s) (small : stepDivisor s ≤ 5) :
    stepDivisor s = 1 ∨ stepDivisor s = 2 ∨ stepDivisor s = 3 ∨ stepDivisor s = 5 := by
  by_cases prime : s.Prime
  · exact Or.inl (by simp [stepDivisor, prime])
  · have hprime := (composite_divisor s hs prime).1
    have four : stepDivisor s ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hprime)
    have least := hprime.two_le
    omega

theorem divisor_three_quotient {s : ℕ} (hs : 2 ≤ s) (three : stepDivisor s = 3) :
    2 ∣ reduceSum s ∨ 3 ∣ reduceSum s := by
  have composite : ¬ s.Prime := by
    intro prime
    simp [stepDivisor, prime] at three
  obtain ⟨primeDivisor, largest⟩ := composite_divisor s hs composite
  have product := (divisor_spec hs).2
  have quotientNe : reduceSum s ≠ 1 := by
    intro one
    rw [one, Nat.mul_one] at product
    exact composite (product ▸ primeDivisor)
  let p := (reduceSum s).minFac
  have primeP : p.Prime := Nat.minFac_prime quotientNe
  have divides : p ∣ reduceSum s := Nat.minFac_dvd _
  have dividesSum : p ∣ s :=
    product ▸ dvd_mul_of_dvd_right divides (stepDivisor s)
  have bound := (largest p primeP dividesSum).trans_eq three
  have least := primeP.two_le
  have cases : p = 2 ∨ p = 3 := by omega
  rcases cases with hp | hp
  · exact Or.inl (hp ▸ divides)
  · exact Or.inr (hp ▸ divides)

theorem divisor_two_quotient_residue {s : ℕ} (hs : 2 ≤ s) (two : stepDivisor s = 2) :
    (res (reduceSum s)).val = 2 ∨ (res (reduceSum s)).val = 4 := by
  have composite : ¬ s.Prime := by
    intro prime
    simp [stepDivisor, prime] at two
  have product := (divisor_spec hs).2
  rw [two] at product
  have even : 2 ∣ reduceSum s := (reduceSum_even_iff s hs).mpr ⟨_, product.symm⟩
  have notThree : ¬ 3 ∣ reduceSum s := by
    intro three
    have dividesSum : 3 ∣ s := product ▸ dvd_mul_of_dvd_right three 2
    have bound := (composite_divisor s hs composite).2 3 (by decide) dividesSum
    omega
  change reduceSum s % 6 = 2 ∨ reduceSum s % 6 = 4
  omega

private theorem ordinary_choice {a b : ℕ} (large : 5 < a + b)
    (notTwo : stepDivisor (a + b) ≠ 2) (allowSmooth : Bool)
    (allow : stepDivisor (a + b) = 3 ∨ stepDivisor (a + b) = 5 → allowSmooth = true) :
    edgeDivisor (a + b) ∈
      divisorChoices (residues a b) (res (reduceSum (a + b))) allowSmooth := by
  have hs : 2 ≤ a + b := by omega
  have hcong := update_congruent hs (edgeDivisor_spec hs).2.2
  by_cases rough : 5 < stepDivisor (a + b)
  · by_cases residueOne : stepDivisor (a + b) % 6 = 1
    · have hd : edgeDivisor (a + b) = 7 := by simp [edgeDivisor, comparisonDivisor, rough, residueOne]
      rw [hd] at hcong ⊢
      simp [divisorChoices, hcong]
    · have hd : edgeDivisor (a + b) = 11 := by simp [edgeDivisor, comparisonDivisor, rough, residueOne]
      rw [hd] at hcong ⊢
      simp [divisorChoices, hcong]
  have same : edgeDivisor (a + b) = stepDivisor (a + b) := by simp [edgeDivisor, comparisonDivisor, rough]
  rw [same] at hcong ⊢
  rcases divisor_small_cases hs (by omega) with one | two | three | five
  · have prime : (a + b).Prime := by
      by_contra composite
      have h := (composite_divisor (a + b) hs composite).1.two_le
      omega
    have quotient : reduceSum (a + b) = a + b := by simp [reduceSum, prime]
    have residue : (res (reduceSum (a + b))).val = 1 ∨
        (res (reduceSum (a + b))).val = 5 := by
      rw [quotient]
      exact primeRes _ prime large
    rw [one] at hcong ⊢
    rcases residue with h | h <;> simp [divisorChoices, hcong, h]
  · exact False.elim (notTwo two)
  · have permit := allow (Or.inl three)
    have quotient := divisor_three_quotient hs three
    have residue : (res (reduceSum (a + b))).val % 2 = 0 ∨
        (res (reduceSum (a + b))).val % 3 = 0 := by
      change reduceSum (a + b) % 6 % 2 = 0 ∨ reduceSum (a + b) % 6 % 3 = 0
      omega
    rw [three] at hcong ⊢
    rcases residue with h | h <;> simp [divisorChoices, hcong, h, permit]
  · have permit := allow (Or.inr five)
    rw [five] at hcong ⊢
    simp [divisorChoices, hcong, permit]

/-- The actual residue labels give a permitted ordinary edge. Restrictions
on parity and the number of interposed resets apply only to smooth sums. -/
theorem ordinary_edge {a b : ℕ} (hcop : a.Coprime b) (large : 5 < a + b)
    (notTwo : stepDivisor (a + b) ≠ 2) (evenSmoothOnly odd : Bool) (count : Fin 3)
    (spacing : stepDivisor (a + b) = 3 ∨ stepDivisor (a + b) = 5 →
      odd = true ∧ count = 2)
    (even : evenSmoothOnly = true →
      stepDivisor (a + b) = 3 ∨ stepDivisor (a + b) = 5 → 2 ∣ a + b) :
    ((residues b (reduceSum (a + b)), !odd,
      if edgeDivisor (a + b) == 3 || edgeDivisor (a + b) == 5 then 0 else count),
      edgeDivisor (a + b)) ∈ ordinaryEdges evenSmoothOnly (residues a b, odd, count) := by
  let allowSmooth := odd && count == 2 &&
    (!evenSmoothOnly || sumResidue (residues a b) % 2 == 0)
  have permit (smooth : stepDivisor (a + b) = 3 ∨ stepDivisor (a + b) = 5) :
      allowSmooth = true := by
    obtain ⟨oddTrue, countTwo⟩ := spacing smooth
    cases flag : evenSmoothOnly
    · simp [allowSmooth, oddTrue, countTwo, flag]
    · have actualEven := even flag smooth
      have residueEven : sumResidue (residues a b) % 2 = 0 := by
        change (a % 6 + b % 6) % 2 = 0
        omega
      simp [allowSmooth, oddTrue, countTwo, flag, residueEven]
  have choices := ordinary_choice large notTwo allowSmooth permit
  have coprimeNext := coprime_residues (successor_coprime (by omega : 2 ≤ a + b) hcop)
  apply List.mem_flatMap.mpr
  refine ⟨res (reduceSum (a + b)), List.mem_finRange _, ?_⟩
  change _ ∈ (if coprimeModSix (residues b (reduceSum (a + b))) then
    (divisorChoices (residues a b) (res (reduceSum (a + b))) allowSmooth).map _ else [])
  simp only [coprimeNext, if_true]
  exact List.mem_map.mpr ⟨edgeDivisor (a + b), choices, rfl⟩

/-- A large divisor whose comparison quotient vanishes yields a reset edge. -/
theorem reset_edge {a b : ℕ} (hs : 2 ≤ a + b) (hcop : a.Coprime b) (odd : Bool) (count : Fin 3)
    (large : 5 < stepDivisor (a + b)) :
    (residues b (reduceSum (a + b)), false, afterResetCount count) ∈
      resetDestinations (residues a b, odd, count) := by
  have coprimeNext := coprime_residues (successor_coprime hs hcop)
  have prime := prime_of_large_divisor hs large
  have congruences : (congruent (residues a b) (res (reduceSum (a + b))) 7 ||
      congruent (residues a b) (res (reduceSum (a + b))) 11) = true := by
    apply Bool.or_eq_true_iff.mpr
    rcases primeRes _ prime large with h | h
    · exact Or.inl (update_congruent hs h.symm)
    · exact Or.inr (update_congruent hs h.symm)
  apply List.mem_map.mpr
  refine ⟨res (reduceSum (a + b)), List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
  rw [Bool.and_eq_true]
  exact ⟨coprimeNext, congruences⟩

/-- A division by two has the dyadic destination with its actual residues. -/
theorem dyadic_edge {a b : ℕ} (hs : 2 ≤ a + b) (hcop : a.Coprime b)
    (two : stepDivisor (a + b) = 2) :
    residues b (reduceSum (a + b)) ∈ dyadicDestinations (residues a b, true, 2) := by
  have hcong := update_congruent hs (d := 2) (by rw [two])
  have hcop' := coprime_residues (successor_coprime hs hcop)
  have hquot := divisor_two_quotient_residue hs two
  unfold dyadicDestinations
  simp only [Bool.true_and, beq_self_eq_true, if_true]
  apply List.mem_map.mpr
  refine ⟨res (reduceSum (a + b)), List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨hcop', hcong⟩, Bool.or_eq_true_iff.mpr (hquot.imp beq_iff_eq.mpr beq_iff_eq.mpr)⟩

open A117339Windows

/-- The quotient labels which represent composite five-smooth sums. -/
def SmoothDivisor (d : ℕ) : Prop := d = 2 ∨ d = 3 ∨ d = 5

theorem smooth_iff_smooth_divisor {s : ℕ} (large : 5 < s) :
    (∀ p ∈ s.primeFactorsList, p ≤ 5) ↔ SmoothDivisor (stepDivisor s) := by
  have hs : 2 ≤ s := by omega
  by_cases prime : s.Prime
  · have hmem : s ∈ s.primeFactorsList :=
      (Nat.mem_primeFactorsList (by omega)).mpr ⟨prime, dvd_rfl⟩
    simp only [SmoothDivisor, stepDivisor, prime, if_true]
    constructor
    · intro sm
      exact False.elim (large.not_ge (sm s hmem))
    · omega
  obtain ⟨primeDiv, largest⟩ := composite_divisor s hs prime
  constructor
  · intro sm
    have qDvd : stepDivisor s ∣ s := ⟨_, (divisor_spec hs).2.symm⟩
    have bound := sm _ ((Nat.mem_primeFactorsList (by omega)).mpr ⟨primeDiv, qDvd⟩)
    have least := primeDiv.two_le
    have notFour : stepDivisor s ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ primeDiv)
    unfold SmoothDivisor
    omega
  · intro small p hp
    obtain ⟨pprime, pdiv⟩ := (Nat.mem_primeFactorsList (by omega)).mp hp
    have bound := largest p pprime pdiv
    unfold SmoothDivisor at small
    omega

theorem comparisonDivisor_eq_zero {d : ℕ} : comparisonDivisor d = 0 ↔ d = 0 := by
  by_cases h : 5 < d
  · by_cases m : d % 6 = 1 <;> simp [comparisonDivisor, h, m] <;> omega
  · simp [comparisonDivisor, h]

theorem comparisonDivisor_eq_two {d : ℕ} : comparisonDivisor d = 2 ↔ d = 2 := by
  by_cases h : 5 < d
  · by_cases m : d % 6 = 1 <;> simp [comparisonDivisor, h, m] <;> omega
  · simp [comparisonDivisor, h]

private theorem comparisonDivisor_smooth_choice (d : ℕ) :
    (comparisonDivisor d == 3 || comparisonDivisor d == 5) = (d == 3 || d == 5) := by
  by_cases h : 5 < d
  · have h3 : d ≠ 3 := by omega
    have h5 : d ≠ 5 := by omega
    by_cases m : d % 6 = 1 <;> simp [comparisonDivisor, h, m, h3, h5]
  · simp [comparisonDivisor, h]

/-- Parity recorded by the comparison graph before each update. A reset or
a division by two begins a new graph phase. -/
def runOdd (d : ℕ → ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => if d i = 0 ∨ d i = 2 then false else !runOdd d i

/-- Number of resets since the most recent smooth label, saturated at two.
The starting count allows an initial smooth label after an odd run. -/
def resetCount (d : ℕ → ℕ) : ℕ → Fin 3
  | 0 => 2
  | i + 1 => if d i = 0 then afterResetCount (resetCount d i)
    else if d i == 2 || d i == 3 || d i == 5 then 0 else resetCount d i

theorem _root_.A117339Windows.FutureWindows.eventually_sum_exceeds {a b : ℕ} {start : ℕ → ℕ}
    (w : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b) (i B : ℕ) :
    ∃ K, ∀ k ≥ K, B < orbitSum a b (start k + i) := by
  obtain ⟨K, hK⟩ := w.divergent (1610 * B)
  refine ⟨K, fun k hk => ?_⟩
  have low := (w.bounds ha hb k i).1
  by_contra! h
  exact (hK k hk).not_ge (low.trans (Nat.mul_le_mul_left _ h))

private theorem eventually_divisor_case {q : ℕ → ℕ} {d : ℕ} (h : DivisorLimit q d) :
    ∃ K, ∀ k ≥ K, if d = 0 then 5 < q k else q k = d := by
  rcases h with ⟨rfl, escapes⟩ | ⟨positive, K, hK⟩
  · simpa using escapes 5
  · exact ⟨K, fun k hk => by simpa [positive.ne'] using hK k hk⟩

private theorem ordinary_successor_count {d : ℕ → ℕ} (i : ℕ) (nonzero : d i ≠ 0) (notTwo : d i ≠ 2) :
    resetCount d (i + 1) =
      if comparisonDivisor (d i) == 3 || comparisonDivisor (d i) == 5 then 0 else resetCount d i := by
  simp [resetCount, nonzero, notTwo, comparisonDivisor_smooth_choice]

/-- Witnesses at sufficiently late windows give a permitted update at each
fixed offset. The spacing and evenness hypotheses are exactly the graph
conditions which are not consequences of the actual arithmetic alone. -/
theorem exists_orbit_of_window_samples
    (t : ℕ → ℕ → ℕ) (ρ : ℕ → Residue) (d : ℕ → ℕ)
    (updates : ∀ k i, t k (i + 2) = reduceSum (t k i + t k (i + 1)))
    (coprime : ∀ k i, (t k i).Coprime (t k (i + 1)))
    (large : ∀ i, ∃ K, ∀ k ≥ K, 5 < t k i + t k (i + 1))
    (labels : ∀ i, ∃ K, ∀ k ≥ K, residues (t k i) (t k (i + 1)) = ρ i)
    (divisors : ∀ i, DivisorLimit (fun k => stepDivisor (t k i + t k (i + 1))) (d i))
    (spacing : ∀ i, SmoothDivisor (d i) → runOdd d i = true ∧ resetCount d i = 2)
    (evenAfter : ∀ i j, j < i → d j = 2 → SmoothDivisor (d i) →
      ∃ K, ∀ k ≥ K, 2 ∣ t k i + t k (i + 1)) :
    ∃ o : Orbit, (∀ i, (o.state i).1 = ρ i) ∧
      (∀ i, o.point i = (comparisonTerm d i, comparisonTerm d (i + 1))) ∧
      (∀ i, o.divisor i = comparisonDivisor (d i)) := by
  let state : ℕ → State := fun i => (ρ i, runOdd d i, resetCount d i)
  let point : ℕ → Point := fun i => (comparisonTerm d i, comparisonTerm d (i + 1))
  let divisor : ℕ → ℕ := fun i => comparisonDivisor (d i)
  let s := fun k i => t k i + t k (i + 1)
  have sample (i : ℕ) : ∃ K, ∀ k ≥ K,
      5 < s k i ∧ residues (t k i) (t k (i + 1)) = ρ i ∧
      residues (t k (i + 1)) (reduceSum (s k i)) = ρ (i + 1) ∧
      (if d i = 0 then 5 < stepDivisor (s k i) else stepDivisor (s k i) = d i) := by
    obtain ⟨A, high⟩ := large i
    obtain ⟨B, current⟩ := labels i
    obtain ⟨C, next⟩ := labels (i + 1)
    obtain ⟨D, div⟩ := eventually_divisor_case (divisors i)
    refine ⟨A + B + C + D, fun k hk => ⟨high k (by omega), current k (by omega), ?_,
      div k (by omega)⟩⟩
    exact (congrArg (residues (t k (i + 1))) (updates k i)).symm.trans (next k (by omega))
  have ordinaryMem (i : ℕ) (nonzero : d i ≠ 0) (notTwo : d i ≠ 2)
      (evenOnly : Bool) (hEven : ∃ K, ∀ k ≥ K, evenOnly = true → SmoothDivisor (d i) → 2 ∣ s k i) :
      (state (i + 1), divisor i) ∈ ordinaryEdges evenOnly (state i) := by
    obtain ⟨A, hA⟩ := sample i
    obtain ⟨B, hB⟩ := hEven
    let k := max A B
    obtain ⟨high, current, next, qcase⟩ := hA k (le_max_left ..)
    have qeq : stepDivisor (s k i) = d i := by simpa only [if_neg nonzero] using qcase
    have saw : stepDivisor (s k i) ≠ 2 := qeq ▸ notTwo
    have edge := ordinary_edge (coprime k i) high saw evenOnly (runOdd d i) (resetCount d i)
      (fun h => spacing i (by rw [qeq] at h; exact Or.inr h))
      (fun flag h => hB k (le_max_right ..) flag (by rw [qeq] at h; exact Or.inr h))
    change ((residues (t k (i + 1)) (reduceSum (s k i)), !runOdd d i, _),
      edgeDivisor (s k i)) ∈ ordinaryEdges evenOnly
        (residues (t k i) (t k (i + 1)), runOdd d i, resetCount d i) at edge
    rw [current, next, edgeDivisor, qeq] at edge
    have nextOdd : runOdd d (i + 1) = !runOdd d i := by simp [runOdd, nonzero, notTwo]
    simpa only [state, divisor, nextOdd, ordinary_successor_count i nonzero notTwo] using edge
  let o : Orbit := {
    state := state
    point := point
    divisor := divisor
    first_nonneg := fun i => comparisonTerm_nonneg d i
    carry := fun _ => rfl
    reset := by
      intro i reset
      have zero := comparisonDivisor_eq_zero.mp reset
      obtain ⟨K, hK⟩ := sample i
      obtain ⟨high, current, next, qcase⟩ := hK K le_rfl
      have qlarge : 5 < stepDivisor (s K i) := by simpa only [zero, if_true] using qcase
      have h := reset_edge (by omega : 2 ≤ s K i) (coprime K i) (runOdd d i) (resetCount d i) qlarge
      change (residues (t K (i + 1)) (reduceSum (s K i)), false, _) ∈
        resetDestinations (residues (t K i) (t K (i + 1)), runOdd d i, resetCount d i) at h
      rw [current, next] at h
      exact ⟨by simpa [state, runOdd, resetCount, zero] using h,
        by simp [point, comparisonTerm, zero]⟩
    dyadic := by
      intro i dyadic
      have two := comparisonDivisor_eq_two.mp dyadic
      obtain ⟨odd, count⟩ := spacing i (Or.inl two)
      obtain ⟨K, hK⟩ := sample i
      obtain ⟨high, current, next, qcase⟩ := hK K le_rfl
      have qtwo : stepDivisor (s K i) = 2 := by simpa [two] using qcase
      have h := dyadic_edge (by omega : 2 ≤ s K i) (coprime K i) qtwo
      change residues (t K (i + 1)) (reduceSum (s K i)) ∈
        dyadicDestinations (residues (t K i) (t K (i + 1)), true, 2) at h
      rw [current, next] at h
      exact ⟨by simpa [state, odd, count] using h,
        by simp [state, runOdd, resetCount, two],
        by simp [point, comparisonTerm, two]⟩
    ordinary := by
      intro i h0 h2
      have nonzero : d i ≠ 0 := fun eq => h0 (comparisonDivisor_eq_zero.mpr eq)
      have notTwo : d i ≠ 2 := fun eq => h2 (comparisonDivisor_eq_two.mpr eq)
      refine ⟨ordinaryMem i nonzero notTwo false ⟨0, fun _ _ h => Bool.noConfusion h⟩, ?_⟩
      obtain ⟨K, hK⟩ := sample i
      obtain ⟨high, _, _, qcase⟩ := hK K le_rfl
      have qeq : stepDivisor (s K i) = d i := by simpa only [if_neg nonzero] using qcase
      have hd : (d i : ℚ) ≠ 0 := by exact_mod_cast nonzero
      have update :
          (d i : ℚ) * comparisonTerm d (i + 2) = comparisonTerm d i + comparisonTerm d (i + 1) := by
        rw [comparisonTerm, if_neg nonzero, mul_comm, div_mul_cancel₀ _ hd]
      have fit : FitsUpdate (edgeDivisor (s K i)) (point i) (point (i + 1)) :=
        fits_edgeDivisor (by omega) (comparisonTerm_nonneg d _) rfl (by simpa only [qeq] using update)
      simpa only [divisor, edgeDivisor, qeq] using fit
    even_ordinary := by
      intro i j ordered prev h0 h2
      have nonzero : d i ≠ 0 := fun eq => h0 (comparisonDivisor_eq_zero.mpr eq)
      have notTwo : d i ≠ 2 := fun eq => h2 (comparisonDivisor_eq_two.mpr eq)
      apply ordinaryMem i nonzero notTwo true
      by_cases sm : SmoothDivisor (d i)
      · obtain ⟨K, even⟩ := evenAfter i j ordered (comparisonDivisor_eq_two.mp prev) sm
        exact ⟨K, fun k hk _ _ => even k hk⟩
      · exact ⟨0, fun _ _ _ h => False.elim (sm h)⟩
  }
  exact ⟨o, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A genuine odd-length run following a reset uses the graph's odd
parity, provided no divide-by-two transition interrupts the run. -/
theorem runOdd_of_ordinary_interval {d : ℕ → ℕ} {j i : ℕ} (begin : j ≤ i)
    (initial : runOdd d j = false)
    (ordinary : ∀ k, j ≤ k → k < i → d k ≠ 0 ∧ d k ≠ 2) :
    runOdd d i = decide ((i - j) % 2 = 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le begin
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => exact initial
  | succ n ih =>
    have hn : j + n < j + (n + 1) := by omega
    obtain ⟨nonzero, notTwo⟩ := ordinary (j + n) (by omega) hn
    rw [show j + (n + 1) = (j + n) + 1 by omega, runOdd]
    simp only [nonzero, notTwo, or_self, if_false]
    rw [ih (by omega) fun k hk hb => ordinary k hk (hb.trans hn)]
    by_cases e : n % 2 = 1
    · have h : (n + 1) % 2 ≠ 1 := by omega
      simp [e, h]
    · have h : (n + 1) % 2 = 1 := by omega
      simp [e, h]

private theorem resetCount_step_mono {d : ℕ → ℕ} {i : ℕ} (rough : ¬ SmoothDivisor (d i)) :
    (resetCount d i).val ≤ (resetCount d (i + 1)).val := by
  have two : d i ≠ 2 := fun h => rough (Or.inl h)
  have three : d i ≠ 3 := fun h => rough (Or.inr (Or.inl h))
  have five : d i ≠ 5 := fun h => rough (Or.inr (Or.inr h))
  by_cases hz : d i = 0
  · rw [resetCount, if_pos hz]
    unfold afterResetCount
    split
    · rename_i hc
      have h : resetCount d i = 0 := beq_iff_eq.mp hc
      rw [h]
      decide
    · have small := (resetCount d i).isLt
      change (resetCount d i).val ≤ 2
      omega
  · simp [resetCount, hz, two, three, five]

private theorem resetCount_interval_mono {d : ℕ → ℕ} {i j : ℕ} (ordered : i ≤ j)
    (rough : ∀ k, i ≤ k → k < j → ¬ SmoothDivisor (d k)) :
    (resetCount d i).val ≤ (resetCount d j).val := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h : i + n < i + (n + 1) := by omega
    exact (ih (by omega) fun k hi hlt => rough k hi (hlt.trans h)).trans
      (resetCount_step_mono (rough _ (by omega) h))

private theorem resetCount_eq_two_of_le {d : ℕ → ℕ} {i : ℕ}
    (h : 2 ≤ (resetCount d i).val) : resetCount d i = 2 := by
  apply Fin.ext
  have := (resetCount d i).isLt
  change (resetCount d i).val = 2
  omega

/-- Two resets after the last smooth divisor fill the graph's saturated
counter. If there is no previous smooth divisor, the initial count suffices. -/
theorem resetCount_of_two_resets_between_smooth {d : ℕ → ℕ}
    (spacing : ∀ j i, j < i → SmoothDivisor (d j) → SmoothDivisor (d i) →
      ∃ r s, j < r ∧ r < s ∧ s < i ∧ d r = 0 ∧ d s = 0)
    {i : ℕ} (smooth : SmoothDivisor (d i)) : resetCount d i = 2 := by
  classical
  by_cases previous : ∃ j < i, SmoothDivisor (d j)
  · obtain ⟨j, jlt, jsm⟩ := previous
    let last := Nat.findGreatest (fun k => SmoothDivisor (d k)) (i - 1)
    have jlast : j ≤ last := Nat.le_findGreatest (by omega) jsm
    have lastsmooth : SmoothDivisor (d last) :=
      Nat.findGreatest_spec (P := fun k => SmoothDivisor (d k)) (n := i - 1) (by omega) jsm
    have lastlt : last < i := by
      have h : last ≤ i - 1 := Nat.findGreatest_le _
      omega
    have noSmooth (k : ℕ) (later : last < k) (hlt : k < i) : ¬ SmoothDivisor (d k) := by
      intro ksm
      have h : k ≤ last := Nat.le_findGreatest (by omega) ksm
      omega
    obtain ⟨r, s, rlt, rs, slt, resetR, resetS⟩ := spacing last i lastlt lastsmooth smooth
    have first : 1 ≤ (resetCount d (r + 1)).val := by
      rw [resetCount, if_pos resetR]
      unfold afterResetCount
      split <;> decide
    have prior : 1 ≤ (resetCount d s).val := first.trans
      (resetCount_interval_mono (by omega) fun k hr hlt => noSmooth k (by omega) (hlt.trans slt))
    have atTwo : resetCount d (s + 1) = 2 := by
      rw [resetCount, if_pos resetS]
      have nonzero : resetCount d s ≠ 0 := by
        intro h
        simp [h] at prior
      simp [afterResetCount, nonzero]
    apply resetCount_eq_two_of_le
    have bound := resetCount_interval_mono (by omega : s + 1 ≤ i)
      (fun k low high => noSmooth k (by omega) high)
    simpa [atTwo] using bound
  · apply resetCount_eq_two_of_le
    have bound := resetCount_interval_mono (Nat.zero_le i)
      (fun k _ hlt hsm => previous ⟨k, hlt, hsm⟩)
    simpa [resetCount] using bound

/-- The parity in an ordinary interval after the last reset agrees with
the graph parity at the next smooth update. -/
theorem runOdd_of_last_reset {d : ℕ → ℕ} {j i : ℕ} (reset : d j = 0) (hlt : j < i)
    (ordinary : ∀ k, j < k → k < i → d k ≠ 0 ∧ d k ≠ 2)
    (odd : (i - (j + 1)) % 2 = 1) : runOdd d i = true := by
  have eq := runOdd_of_ordinary_interval (by omega : j + 1 ≤ i)
    (by simp [runOdd, reset]) (fun k hk hi => ordinary k (by omega) hi)
  simpa [odd] using eq

/-- On a tail at each fixed offset the stabilized small divisor is
equivalent to the actual window being marked smooth. -/
theorem eventually_smooth_iff_limit {s : ℕ → ℕ} {d : ℕ}
    (large : ∃ K, ∀ k ≥ K, 5 < s k)
    (limit : DivisorLimit (fun k => stepDivisor (s k)) d) :
    ∃ K, ∀ k ≥ K, (∀ p ∈ (s k).primeFactorsList, p ≤ 5) ↔ SmoothDivisor d := by
  obtain ⟨A, hA⟩ := large
  obtain ⟨B, hB⟩ := eventually_divisor_case limit
  refine ⟨max A B, fun k hk => ?_⟩
  have eq := smooth_iff_smooth_divisor (hA k ((le_max_left ..).trans hk))
  have v := hB k ((le_max_right ..).trans hk)
  rw [eq]
  by_cases reset : d = 0
  · have big : 5 < stepDivisor (s k) := by simpa [reset] using v
    simp only [SmoothDivisor, reset]
    omega
  · rw [show stepDivisor (s k) = d by simpa [reset] using v]

theorem exists_stable_residues {a b : ℕ} {start : ℕ → ℕ}
    (stable : ∀ j, Stable (fun k => orbitLabel a b (start k + j))) (base : ℕ) :
    ∃ ρ : ℕ → Residue, ∀ i, ∃ K, ∀ k ≥ K, (orbitLabel a b (start k + (base + i))).1 = ρ i := by
  classical
  have h (i : ℕ) : ∃ r : Residue, ∃ K, ∀ k ≥ K,
      (orbitLabel a b (start k + (base + i))).1 = r := by
    obtain ⟨label, K, hk⟩ := stable (base + i)
    exact ⟨label.1, K, fun k h => congrArg Prod.fst (hk k h)⟩
  choose ρ K hK using h
  exact ⟨ρ, fun i => ⟨K i, hK i⟩⟩

/-- The graph constructor specialized to future-minimum windows of the
actual A117339 orbit. -/
theorem exists_orbit_of_stabilized_windows {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {start : ℕ → ℕ} (windows : FutureWindows a b start) (base : ℕ) (ρ : ℕ → Residue) (d : ℕ → ℕ)
    (labels : ∀ i, ∃ K, ∀ k ≥ K, (orbitLabel a b (start k + (base + i))).1 = ρ i)
    (divisors : ∀ i, DivisorLimit (fun k => orbitDivisor a b (start k + (base + i))) (d i))
    (spacing : ∀ i, SmoothDivisor (d i) → runOdd d i = true ∧ resetCount d i = 2)
    (evenAfter : ∀ i j, j < i → d j = 2 → SmoothDivisor (d i) →
      ∃ K, ∀ k ≥ K, 2 ∣ orbitSum a b (start k + (base + i))) :
    ∃ o : Orbit, (∀ i, (o.state i).1 = ρ i) ∧
      (∀ i, o.point i = (comparisonTerm d i, comparisonTerm d (i + 1))) ∧
      (∀ i, o.divisor i = comparisonDivisor (d i)) := by
  let t := fun k i => term a b (start k + (base + i))
  apply exists_orbit_of_window_samples t ρ d
  · intro k i
    have update :
        term a b (start k + (base + i) + 2) =
          reduceSum (term a b (start k + (base + i)) + term a b (start k + (base + i) + 1)) :=
      rfl
    simpa only [t, Nat.add_assoc] using update
  · intro k i
    simpa only [t, Nat.add_assoc] using
      term_pair_coprime ha hb hc (start k + (base + i))
  · intro i
    simpa only [t, orbitSum, Nat.add_assoc] using
      windows.eventually_sum_exceeds ha hb (base + i) 5
  · intro i
    simpa only [t, orbitLabel, residues, Nat.add_assoc] using labels i
  · intro i
    simpa only [t, orbitSum, orbitDivisor, Nat.add_assoc] using divisors i
  · exact spacing
  · intro i j hj h2 hsm
    simpa only [t, orbitSum, Nat.add_assoc] using evenAfter i j hj h2 hsm

private theorem natural_fraction (q : ℚ) (nonnegative : 0 ≤ q) :
    ∃ u v : ℕ, 0 < v ∧ q = (u : ℚ) / (v : ℚ) := by
  refine ⟨q.num.toNat, q.den, Nat.pos_of_ne_zero q.den_nz, ?_⟩
  have num : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonnegative)
  have casts : (q.num : ℚ) = (q.num.toNat : ℚ) := by exact_mod_cast num.symm
  rw [← casts]
  exact q.num_div_den.symm

def comparisonSum (d : ℕ → ℕ) (i : ℕ) : ℚ :=
  comparisonTerm d i + comparisonTerm d (i + 1)

open A117339DyadicAlignment

/-- Exact ratios at every marked pair of smooth sums rule out uniformly
positive comparison sums once the phase conditions have been established.
This theorem uses no Diophantine approximation assumption. -/
theorem no_normalized_windows_with_exact_ratios
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {start : ℕ → ℕ} (windows : FutureWindows a b start) (base : ℕ) (d : ℕ → ℕ)
    (stable : ∀ i, Stable (fun k => orbitLabel a b (start k + i)))
    (divisors : ∀ i, DivisorLimit (fun k => orbitDivisor a b (start k + (base + i))) (d i))
    (spacing : ∀ i, SmoothDivisor (d i) → runOdd d i = true ∧ resetCount d i = 2)
    (resets : ∀ N, ∃ i ≥ N, d i = 0)
    (aligned : ∀ i j, i < j → SmoothDivisor (d i) → SmoothDivisor (d j) →
      ∃ K, ∀ k ≥ K, comparisonSum d j / comparisonSum d i =
        (orbitSum a b (start k + (base + j)) : ℚ) / (orbitSum a b (start k + (base + i)) : ℚ))
    {ε : ℚ} (positive : 0 < ε) (lower : ∀ i, ε ≤ comparisonSum d i) : False := by
  have compPos (i : ℕ) : 0 < comparisonSum d i := positive.trans_le (lower i)
  have fixedDyadic (i : ℕ) (two : d i = 2) :
      ∃ K, ∀ k ≥ K, orbitDivisor a b (start k + (base + i)) = 2 := by
    simpa only [two, Nat.reduceEqDiff, if_false] using eventually_divisor_case (divisors i)
  have evenAfter (i j : ℕ) (hj : j < i) (two : d j = 2) (smooth : SmoothDivisor (d i)) :
      ∃ K, ∀ k ≥ K, 2 ∣ orbitSum a b (start k + (base + i)) := by
    obtain ⟨u, v, vPos, hfrac⟩ := natural_fraction (comparisonSum d i / comparisonSum d j)
      (div_nonneg (compPos i).le (compPos j).le)
    obtain ⟨A, atTwo⟩ := fixedDyadic j two
    obtain ⟨B, atRatio⟩ := aligned j i hj (Or.inl two) smooth
    obtain ⟨C, large⟩ := windows.eventually_sum_exceeds ha hb (base + j) v
    refine ⟨A + B + C, fun k hk => ?_⟩
    have above := large k (by omega)
    obtain ⟨e, _, sumEq, _⟩ := divisor_two_pow (by omega) (atTwo k (by omega))
    exact even_of_aligned_power_two vPos above ⟨e + 1, sumEq⟩
      ((atRatio k (by omega)).symm.trans hfrac)
  obtain ⟨ρ, labels⟩ := exists_stable_residues stable base
  obtain ⟨o, state, points, div⟩ :=
    exists_orbit_of_stabilized_windows ha hb hc windows base ρ d labels divisors spacing evenAfter
  have sums (i : ℕ) : o.sum i = comparisonSum d i := by
    rw [Orbit.sum, points, comparisonSum]
  have quoLabel (i k : ℕ)
      (eq : (orbitLabel a b (start k + (base + (i + 1)))).1 = ρ (i + 1)) :
      (ρ (i + 1)).2.val = reduceSum (orbitSum a b (start k + (base + i))) % 6 := by
    rw [← eq]
    change term a b (start k + (base + (i + 1)) + 1) % 6 =
      reduceSum (orbitSum a b (start k + (base + i))) % 6
    rw [show start k + (base + (i + 1)) + 1 = start k + (base + i) + 2 by omega]
    rfl
  have ratios (i j : ℕ) (hi : i < j) (iTwo : o.divisor i = 2) (jTwo : o.divisor j = 2) :
      ∃ h : ℤ, o.sum j = o.sum i * (2 : ℚ) ^ h ∧
        parityMatches (o.state (i + 1)).1 (o.state (j + 1)).1 h = true := by
    have rawI := comparisonDivisor_eq_two.mp ((div i).symm.trans iTwo)
    have rawJ := comparisonDivisor_eq_two.mp ((div j).symm.trans jTwo)
    obtain ⟨A, atI⟩ := fixedDyadic i rawI
    obtain ⟨B, atJ⟩ := fixedDyadic j rawJ
    obtain ⟨C, atRatio⟩ := aligned i j hi (Or.inl rawI) (Or.inl rawJ)
    obtain ⟨D, labelI⟩ := labels (i + 1)
    obtain ⟨E, labelJ⟩ := labels (j + 1)
    let k := A + B + C + D + E
    have above (j : ℕ) : 2 ≤ orbitSum a b (start k + (base + j)) := by
      have ht := positive_term a b (start k + (base + j)) ha hb
      have ht' := positive_term a b (start k + (base + j) + 1) ha hb
      unfold orbitSum
      omega
    have labI := quoLabel i k (labelI k (by dsimp [k]; omega))
    have labJ := quoLabel j k (labelJ k (by dsimp [k]; omega))
    rw [sums, sums, state, state]
    exact ratio_and_parity (above i) (above j)
      (atI k (by dsimp [k]; omega)) (atJ k (by dsimp [k]; omega))
      labI labJ (compPos i) (atRatio k (by dsimp [k]; omega))
  exact o.no_uniform_lower_bound
    (fun N => by
      obtain ⟨i, hi, zero⟩ := resets N
      exact ⟨i, hi, (div i).trans (comparisonDivisor_eq_zero.mpr zero)⟩)
    ratios positive (fun i => (sums i).symm ▸ lower i)

/-- Every pair of smooth offsets has two intervening resets. -/
def TwoResetsBetweenSmooth (d : ℕ → ℕ) : Prop :=
  ∀ j i, j < i → SmoothDivisor (d j) → SmoothDivisor (d i) →
    ∃ r s, j < r ∧ r < s ∧ s < i ∧ d r = 0 ∧ d s = 0

/-- The comparison starts just after a reset. Thus the ordinary phase at
an offset begins either at zero or just after its most recent reset. -/
def OddPhaseAt (d : ℕ → ℕ) (i : ℕ) : Prop :=
  ((∀ k < i, d k ≠ 0) ∧ i % 2 = 1) ∨
    ∃ j < i, d j = 0 ∧ (∀ k, j < k → k < i → d k ≠ 0) ∧ (i - (j + 1)) % 2 = 1

def OddPhaseAtSmooth (d : ℕ → ℕ) : Prop :=
  ∀ i, SmoothDivisor (d i) → OddPhaseAt d i

theorem clocks_of_phase_conditions {d : ℕ → ℕ} (separation : TwoResetsBetweenSmooth d)
    (phase : OddPhaseAtSmooth d) (i : ℕ) (smooth : SmoothDivisor (d i)) :
    runOdd d i = true ∧ resetCount d i = 2 := by
  refine ⟨?_, resetCount_of_two_resets_between_smooth separation smooth⟩
  rcases phase i smooth with ⟨before, odd⟩ | ⟨j, hj, reset, between, odd⟩
  · have h := runOdd_of_ordinary_interval (j := 0) (Nat.zero_le i) rfl (d := d)
        (fun k _ hlt => ⟨before k hlt, fun two => by
          obtain ⟨r, s, _, rs, si, reset, _⟩ := separation k i hlt (Or.inl two) smooth
          exact (before r (rs.trans si)) reset⟩)
    simpa [odd] using h
  · exact runOdd_of_last_reset reset hj
      (fun k hk hlt => ⟨between k hk hlt, fun two => by
        obtain ⟨r, s, kr, rs, si, rz, _⟩ := separation k i hlt (Or.inl two) smooth
        exact (between r (hk.trans kr) (rs.trans si)) rz⟩) odd

theorem cofinal_smooth_of_windows {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {start : ℕ → ℕ} (windows : FutureWindows a b start) (base : ℕ) (d : ℕ → ℕ)
    (stable : ∀ i, Stable (fun k => orbitLabel a b (start k + i)))
    (divisors : ∀ i, DivisorLimit (fun k => orbitDivisor a b (start k + (base + i))) (d i))
    (N : ℕ) : ∃ i ≥ N, SmoothDivisor (d i) := by
  obtain ⟨j, hj, K, hK⟩ := windows.frequent_smooth ha hb stable (base + N)
  obtain ⟨i, eq⟩ := Nat.exists_eq_add_of_le (by omega : base ≤ j)
  have K' := eventually_smooth_iff_limit
    (windows.eventually_sum_exceeds ha hb (base + i) 5) (divisors i)
  obtain ⟨A, hA⟩ := K'
  let k := max K A
  exact ⟨i, by omega, (hA k (le_max_right ..)).mp (by
    rw [eq] at hK
    exact hK k (le_max_left ..))⟩

theorem cofinal_resets_of_separation {d : ℕ → ℕ} (h : TwoResetsBetweenSmooth d)
    (smooth : ∀ N, ∃ i ≥ N, SmoothDivisor (d i)) (N : ℕ) : ∃ j ≥ N, d j = 0 := by
  obtain ⟨i, hi, hs⟩ := smooth N
  obtain ⟨j, hj, hsj⟩ := smooth (i + 1)
  obtain ⟨r, s, hri, _, _, reset, _⟩ := h i j (by omega) hs hsj
  exact ⟨r, by omega, reset⟩

/-- The final contradiction expressed in terms of the ordinary phases
and the exact smooth ratios, before assigning the graph clocks. -/
theorem no_normalized_windows_with_phase_conditions
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {start : ℕ → ℕ} (windows : FutureWindows a b start) (base : ℕ) (d : ℕ → ℕ)
    (stable : ∀ i, Stable (fun k => orbitLabel a b (start k + i)))
    (divisors : ∀ i, DivisorLimit (fun k => orbitDivisor a b (start k + (base + i))) (d i))
    (separation : TwoResetsBetweenSmooth d) (phase : OddPhaseAtSmooth d)
    (aligned : ∀ i j, i < j → SmoothDivisor (d i) → SmoothDivisor (d j) →
      ∃ K, ∀ k ≥ K, comparisonSum d j / comparisonSum d i =
        (orbitSum a b (start k + (base + j)) : ℚ) / (orbitSum a b (start k + (base + i)) : ℚ))
    {ε : ℚ} (positive : 0 < ε) (lower : ∀ i, ε ≤ comparisonSum d i) : False :=
  no_normalized_windows_with_exact_ratios ha hb hc windows base d stable divisors
    (clocks_of_phase_conditions separation phase)
    (cofinal_resets_of_separation separation (cofinal_smooth_of_windows ha hb windows base d stable divisors))
    aligned positive lower

end A117339EdgeBridge

end

-- oeis-a117339-shadow-windows
section

/-!
# Reset spacing in exactly aligned finite windows

Finite prefixes of the limiting divisor word can be compared with actual
integer orbit windows. Scaling by one marked sum makes all the marked sums
in the chosen finite window exact. The argument applies the shadow height
only within that window.
-/

namespace A117339ShadowWindows

open A117339Alignment A117339EdgeBridge A117339Shadow A117339Spacing A117339Windows
open OMA.S_oeis_a117339

def actualSum (t : ℕ → ℕ → ℕ) (k i : ℕ) : ℕ := t k i + t k (i + 1)

def actualDivisor (t : ℕ → ℕ → ℕ) (k i : ℕ) : ℕ := stepDivisor (actualSum t k i)

/-- At every fixed prefix all marked ratios are eventually exact. The
cross-product statement keeps the hypothesis independent of division. -/
def ExactRatiosOnPrefixes (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ stop : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ i ≤ stop, ∀ j ≤ stop,
    SmoothDivisor (d i) → SmoothDivisor (d j) →
    (actualSum t k i : ℚ) * comparisonSum d j = (actualSum t k j : ℚ) * comparisonSum d i

/-- A sample consists of genuine positive coprime integer updates, with
large sums and stabilized or divergent divisor columns. -/
structure Samples (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) : Prop where
  positive : ∀ k i, 0 < t k i
  coprime : ∀ k i, (t k i).Coprime (t k (i + 1))
  updates : ∀ k i, t k (i + 2) = reduceSum (actualSum t k i)
  large : ∀ i, ∃ K, ∀ k ≥ K, 5 < actualSum t k i
  divisors : ∀ i, DivisorLimit (fun k => actualDivisor t k i) (d i)

theorem Samples.divisor_equation {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ}
    (samples : Samples t d) (k i : ℕ) :
    0 < actualDivisor t k i ∧ actualDivisor t k i * t k (i + 2) = actualSum t k i := by
  have first := samples.positive k i
  have second := samples.positive k (i + 1)
  have hs : 2 ≤ actualSum t k i := by unfold actualSum; omega
  rw [samples.updates k i]
  exact divisor_spec hs

private theorem smooth_divisor_nonzero {d : ℕ} (smooth : SmoothDivisor d) : d ≠ 0 := by
  rcases smooth with h | h | h <;> omega

private theorem divisor_column_case {q : ℕ → ℕ} {d : ℕ} (lim : DivisorLimit q d) :
    ∃ K : ℕ, ∀ k ≥ K, if d = 0 then 5 < q k else q k = d := by
  rcases lim with ⟨rfl, escapes⟩ | ⟨positive, K, column⟩
  · simpa using escapes 5
  · exact ⟨K, fun k hk => by simpa [positive.ne'] using column k hk⟩

def shadowScale (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor : ℕ) : ℚ :=
  (actualSum t k anchor : ℚ) / comparisonSum d anchor

def shadow (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor i : ℕ) : ℚ :=
  shadowScale t d k anchor * comparisonTerm d i

def error (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor i : ℕ) : ℚ :=
  (t k i : ℚ) - shadow t d k anchor i

def errorHeight (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor i : ℕ) : ℚ :=
  negativeHeight (t k i) (t k (i + 1)) (error t d k anchor i) (error t d k anchor (i + 1))

structure Prefix (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor stop : ℕ)
    (alignAt : ℕ → Prop := fun i => SmoothDivisor (d i)) : Prop where
  large : ∀ i ≤ stop, 5 < actualSum t k i
  divisor_case : ∀ i ≤ stop, if d i = 0 then 5 < actualDivisor t k i else actualDivisor t k i = d i
  aligned : ∀ i ≤ stop, alignAt i → error t d k anchor i + error t d k anchor (i + 1) = 0

theorem Samples.eventually_prefix_at {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    {anchor stop : ℕ} {alignAt : ℕ → Prop} (positive : 0 < comparisonSum d anchor)
    (ratios : ∃ K, ∀ k ≥ K, ∀ i ≤ stop, alignAt i →
      (actualSum t k anchor : ℚ) * comparisonSum d i =
        (actualSum t k i : ℚ) * comparisonSum d anchor) :
    ∃ K, ∀ k ≥ K, Prefix t d k anchor stop alignAt := by
  obtain ⟨A, hA⟩ := eventually_uniform _ (stop + 1)
    (fun i _ => samples.large i)
  obtain ⟨B, hB⟩ := eventually_uniform _ (stop + 1)
    (fun i _ => divisor_column_case (samples.divisors i))
  obtain ⟨C, hC⟩ := ratios
  refine ⟨max A (max B C), fun k hk => ⟨fun i hi => hA k (by omega) i (by omega),
    fun i hi => hB k (by omega) i (by omega), ?_⟩⟩
  intro i hi aligned
  have actual := hC k (by omega) i hi aligned
  have sums : shadow t d k anchor i + shadow t d k anchor (i + 1) = (actualSum t k i : ℚ) := by
    change shadowScale t d k anchor * comparisonTerm d i +
      shadowScale t d k anchor * comparisonTerm d (i + 1) = _
    rw [← mul_add]
    change shadowScale t d k anchor * comparisonSum d i = _
    unfold shadowScale
    rw [div_mul_eq_mul_div₀, actual, mul_div_cancel_right₀ _ positive.ne']
  unfold error
  calc
    _ = (actualSum t k i : ℚ) - (shadow t d k anchor i + shadow t d k anchor (i + 1)) := by
      simp only [actualSum, Nat.cast_add]
      ring1
    _ = 0 := by rw [sums, sub_self]

theorem Samples.exists_prefix_at {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    {anchor stop : ℕ} {alignAt : ℕ → Prop} (positive : 0 < comparisonSum d anchor)
    (ratios : ∃ K, ∀ k ≥ K, ∀ i ≤ stop, alignAt i →
      (actualSum t k anchor : ℚ) * comparisonSum d i =
        (actualSum t k i : ℚ) * comparisonSum d anchor) :
    ∃ k, Prefix t d k anchor stop alignAt := by
  obtain ⟨K, hK⟩ := samples.eventually_prefix_at positive ratios
  exact ⟨K, hK K le_rfl⟩

theorem Samples.exists_prefix {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    (ratios : ExactRatiosOnPrefixes t d) {anchor stop : ℕ}
    (anchor_le : anchor ≤ stop) (marked : SmoothDivisor (d anchor))
    (positive : 0 < comparisonSum d anchor) : ∃ k, Prefix t d k anchor stop := by
  obtain ⟨K, hK⟩ := ratios stop
  exact samples.exists_prefix_at positive ⟨K, fun k hk i hi => hK k hk anchor anchor_le i hi marked⟩

theorem Prefix.smooth_iff {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    (win : Prefix t d k anchor stop) {i : ℕ} (hi : i ≤ stop) :
    (∀ p ∈ (actualSum t k i).primeFactorsList, p ≤ 5) ↔ SmoothDivisor (d i) := by
  rw [smooth_iff_smooth_divisor (win.large i hi)]
  change SmoothDivisor (actualDivisor t k i) ↔ SmoothDivisor (d i)
  by_cases h : d i = 0
  · have large : 5 < actualDivisor t k i := by simpa [h] using win.divisor_case i hi
    unfold SmoothDivisor
    omega
  · have eq : actualDivisor t k i = d i := by simpa [h] using win.divisor_case i hi
    rw [eq]

private theorem shadow_ordinary (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor i : ℕ)
    (nonreset : d i ≠ 0) :
    (d i : ℚ) * shadow t d k anchor (i + 2) =
      shadow t d k anchor i + shadow t d k anchor (i + 1) := by
  have hd : (d i : ℚ) ≠ 0 := by exact_mod_cast nonreset
  have recur : (d i : ℚ) * comparisonTerm d (i + 2) = comparisonSum d i := by
    rw [comparisonTerm, if_neg nonreset, mul_comm, div_mul_cancel₀ _ hd]
    rfl
  unfold shadow
  rw [mul_left_comm (d i : ℚ), recur, comparisonSum, mul_add]

private theorem shadow_at_reset (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k anchor i : ℕ)
    (reset : d i = 0) : shadow t d k anchor (i + 2) = 0 := by
  simp [shadow, comparisonTerm, reset]

theorem Prefix.error_ordinary {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    {alignAt : ℕ → Prop} (win : Prefix t d k anchor stop alignAt) (samples : Samples t d)
    {i : ℕ} (hi : i ≤ stop) (nonreset : d i ≠ 0) :
    0 < (actualDivisor t k i : ℚ) ∧
      (actualDivisor t k i : ℚ) * error t d k anchor (i + 2) =
        error t d k anchor i + error t d k anchor (i + 1) := by
  obtain ⟨pos, eq⟩ := samples.divisor_equation k i
  have actual : (actualDivisor t k i : ℚ) * (t k (i + 2) : ℚ) =
      (t k i : ℚ) + (t k (i + 1) : ℚ) := by
    exact_mod_cast eq
  have same : actualDivisor t k i = d i := by
    simpa [nonreset] using win.divisor_case i hi
  have comp := shadow_ordinary t d k anchor i nonreset
  rw [← same] at comp
  refine ⟨by exact_mod_cast pos, ?_⟩
  unfold error
  rw [mul_sub, actual, comp]
  ring1

theorem Samples.error_reset {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    (k anchor i : ℕ) (hi : d i = 0) : 1 ≤ error t d k anchor (i + 2) := by
  rw [error, shadow_at_reset t d k anchor i hi, sub_zero]
  exact_mod_cast Nat.succ_le_of_lt (samples.positive k (i + 2))

private theorem Samples.error_initial_positive {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ}
    (samples : Samples t d) (k anchor : ℕ) : 0 < error t d k anchor 1 := by
  simp only [error, shadow, comparisonTerm, mul_zero, sub_zero]
  exact_mod_cast samples.positive k 1

theorem Prefix.live {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    {alignAt : ℕ → Prop} (win : Prefix t d k anchor stop alignAt) (samples : Samples t d)
    (i : ℕ) (hi : i ≤ stop) :
    ¬ (error t d k anchor i = 0 ∧ error t d k anchor (i + 1) = 0) := by
  induction i with
  | zero => exact fun hh => (samples.error_initial_positive k anchor).ne' hh.2
  | succ i ih =>
    by_cases reset : d i = 0
    · exact fun hh => (lt_of_lt_of_le (by decide) (samples.error_reset k anchor i reset)).ne' hh.2
    · refine nonzero_on_ordinary_run (error t d k anchor) (fun i => actualDivisor t k i)
        (Nat.le_succ i) ?_ (ih (by omega))
      intro j hlo hj
      have eq : j = i := by omega
      subst j
      exact win.error_ordinary samples (by omega) reset

theorem Prefix.error_positive_after_sum {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    {alignAt : ℕ → Prop} (win : Prefix t d k anchor stop alignAt) (samples : Samples t d)
    {i : ℕ} (hi : i ≤ stop) (sum : 0 < error t d k anchor i + error t d k anchor (i + 1)) :
    0 < error t d k anchor (i + 2) := by
  by_cases hr : d i = 0
  · exact lt_of_lt_of_le (by decide) (samples.error_reset k anchor i hr)
  · obtain ⟨dpos, eq⟩ := win.error_ordinary samples hi hr
    exact pos_of_mul_pos_right (eq.symm ▸ sum) dpos.le

theorem Prefix.second_error_negative_at {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    {alignAt : ℕ → Prop} (win : Prefix t d k anchor stop alignAt) (samples : Samples t d)
    {i j : ℕ} (before : i < j) (hj : j ≤ stop)
    (ordinary : d i ≠ 0) (mark_i : alignAt i) (mark_j : alignAt j) :
    error t d k anchor (i + 1) < 0 := by
  have hi : i ≤ stop := before.le.trans hj
  refine aligned_second_negative (error t d k anchor) (fun h => actualDivisor t k h) before
    (win.error_ordinary samples hi ordinary)
    (win.live samples i hi) (win.aligned i hi mark_i) (win.aligned j hj mark_j)
    (fun _ _ hhi => win.error_positive_after_sum samples (hhi.le.trans hj))

/-- Two marked offsets cannot lie in a single ordinary phase. -/
theorem reset_between_marks {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    (ratios : ExactRatiosOnPrefixes t d) (positive : ∀ i, 0 < comparisonSum d i)
    {i j : ℕ} (before : i < j) (mark_i : SmoothDivisor (d i)) (mark_j : SmoothDivisor (d j)) :
    ∃ r, i < r ∧ r < j ∧ d r = 0 := by
  obtain ⟨k, win⟩ := samples.exists_prefix ratios before.le mark_i (positive i)
  by_contra none
  have ord : OrdinaryOn (error t d k i) (fun h => actualDivisor t k h) i j := by
    intro h hlo hhi
    apply win.error_ordinary samples hhi.le
    intro reset
    by_cases eq : h = i
    · exact (smooth_divisor_nonzero mark_i) (eq ▸ reset)
    · exact none ⟨h, lt_of_le_of_ne hlo (Ne.symm eq), hhi, reset⟩
  exact no_two_alignments_in_ordinary_run (error t d k i) (fun h => actualDivisor t k h)
    le_rfl before ord (win.live samples i before.le) (win.aligned i before.le mark_i)
    (win.aligned j le_rfl mark_j)

theorem resets_cofinal {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    (ratios : ExactRatiosOnPrefixes t d) (positive : ∀ i, 0 < comparisonSum d i)
    (marks : ∀ N, ∃ j ≥ N, SmoothDivisor (d j)) : ∀ N, ∃ j ≥ N, d j = 0 := by
  intro N
  obtain ⟨i, hi, mark_i⟩ := marks N
  obtain ⟨j, hj, mark_j⟩ := marks (i + 1)
  obtain ⟨r, hir, _, reset⟩ := reset_between_marks samples ratios positive (Nat.lt_of_succ_le hj)
    mark_i mark_j
  exact ⟨r, hi.trans hir.le, reset⟩

theorem Prefix.height_contracts {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    (win : Prefix t d k anchor stop) (samples : Samples t d) {i : ℕ}
    (hi : i ≤ stop) (rough : ¬ SmoothDivisor (d i)) :
    10000 * errorHeight t d k anchor (i + 1) ≤ 9997 * errorHeight t d k anchor i := by
  have actual_rough : ∃ p ∈ (actualSum t k i).primeFactorsList, 5 < p := by
    by_contra! absent
    exact rough ((win.smooth_iff hi).mp absent)
  have step : (actualDivisor t k i : ℚ) * error t d k anchor (i + 2) =
      error t d k anchor i + error t d k anchor (i + 1) ∨ 0 ≤ error t d k anchor (i + 2) := by
    by_cases reset : d i = 0
    · exact Or.inr ((by decide : (0 : ℚ) ≤ 1).trans (samples.error_reset k anchor i reset))
    · exact Or.inl (win.error_ordinary samples hi reset).2
  unfold errorHeight
  rw [show i + 1 + 1 = i + 2 by omega, samples.updates k i]
  exact negativeHeight_rough_decreases (samples.positive k i) (samples.positive k (i + 1))
    actual_rough step

theorem Prefix.height_nonincreasing {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    (win : Prefix t d k anchor stop) (samples : Samples t d) {i : ℕ} (hi : i ≤ stop) :
    errorHeight t d k anchor (i + 1) ≤ errorHeight t d k anchor i := by
  by_cases smooth : SmoothDivisor (d i)
  · obtain ⟨pos, step⟩ := win.error_ordinary samples hi (smooth_divisor_nonzero smooth)
    rw [win.aligned i hi smooth] at step
    have out := (mul_eq_zero.mp step).resolve_left pos.ne'
    unfold errorHeight
    rw [show i + 1 + 1 = i + 2 by omega, samples.updates k i, out]
    exact negativeHeight_zero_output_decreases (samples.positive k i) (samples.positive k (i + 1))
      (samples.coprime k i) _ _
  · apply (mul_le_mul_iff_right₀ (by decide : (0 : ℚ) < 10000)).mp
    exact (win.height_contracts samples hi smooth).trans
      (mul_le_mul_of_nonneg_right (by decide : (9997 : ℚ) ≤ 10000) (negativeHeight_nonneg ..))

private theorem reset_indices {d : ℕ → ℕ} (cofinal : ∀ N, ∃ j ≥ N, d j = 0) (start : ℕ) :
    ∃ resets : ℕ → ℕ, StrictMono resets ∧ ∀ n, start ≤ resets n ∧ d (resets n) = 0 := by
  classical
  let next (N : ℕ) := Nat.find (cofinal N)
  have next_spec (N : ℕ) : N ≤ next N ∧ d (next N) = 0 := Nat.find_spec (cofinal N)
  let resets : ℕ → ℕ := Nat.rec (next start) (fun _ n => next (n + 1))
  have reset_step (n : ℕ) : resets (n + 1) = next (resets n + 1) := rfl
  have increasing (n : ℕ) : resets n < resets (n + 1) := by
    rw [reset_step]
    exact Nat.lt_of_succ_le (next_spec _).1
  refine ⟨resets, strictMono_nat_of_lt_succ increasing, ?_⟩
  intro n
  induction n with
  | zero => exact next_spec start
  | succ n ih =>
    exact ⟨ih.1.trans (increasing n).le, (next_spec (resets n + 1)).2⟩

private def fixedDivisor (d : ℕ → ℕ) (h : ℕ) : ℚ := (max 1 (d h) : ℕ)

private theorem fixedDivisor_positive (d : ℕ → ℕ) (h : ℕ) : 0 < fixedDivisor d h := by
  unfold fixedDivisor
  exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_max_left 1 (d h)))

private theorem fixedDivisor_eq {d : ℕ → ℕ} {h : ℕ} (not_reset : d h ≠ 0) :
    fixedDivisor d h = (d h : ℚ) := by
  unfold fixedDivisor
  rw [max_eq_right (by omega : 1 ≤ d h)]

private def alpha (d : ℕ → ℕ) (i : ℕ) : ℚ := comparisonTerm d i / comparisonSum d i

private theorem alpha_nonneg {d : ℕ → ℕ} {i : ℕ} (positive : 0 < comparisonSum d i) :
    0 ≤ alpha d i := div_nonneg (comparisonTerm_nonneg d i) positive.le

private theorem alpha_le_one {d : ℕ → ℕ} {i : ℕ} (positive : 0 < comparisonSum d i) :
    alpha d i ≤ 1 := by
  unfold alpha
  apply (div_le_iff₀ positive).mpr
  rw [one_mul]
  exact le_add_of_nonneg_right (comparisonTerm_nonneg d (i + 1))

private theorem shadow_first_scale (t : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (k i : ℕ) :
    shadow t d k i i = alpha d i * (actualSum t k i : ℚ) := by
  unfold shadow shadowScale alpha
  rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, mul_comm]

private theorem shadow_second_scale (t : ℕ → ℕ → ℕ) {d : ℕ → ℕ} (k : ℕ) {i : ℕ}
    (positive : 0 < comparisonSum d i) :
    shadow t d k i (i + 1) = (1 - alpha d i) * (actualSum t k i : ℚ) := by
  have second : 1 - alpha d i = comparisonTerm d (i + 1) / comparisonSum d i := by
    unfold alpha
    calc
      _ = comparisonSum d i / comparisonSum d i - comparisonTerm d i / comparisonSum d i := by
        rw [div_self positive.ne']
      _ = (comparisonSum d i - comparisonTerm d i) / comparisonSum d i := by rw [sub_div]
      _ = _ := by unfold comparisonSum; rw [add_sub_cancel_left]
  rw [second, shadow, shadowScale, div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, mul_comm]

private def gap_witness {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    {k stop i r j : ℕ} {alignAt : ℕ → Prop} (win : Prefix t d k i stop alignAt)
    (before : i < r) (after : r < j)
    (hj : j ≤ stop) (mark_i : alignAt i) (mark_j : alignAt j)
    (positive : 0 < comparisonSum d i) (reset : d r = 0)
    (ordinary_before : ∀ h, i ≤ h → h < r → d h ≠ 0)
    (ordinary_after : ∀ h, r + 1 ≤ h → h < j → d h ≠ 0) :
    AlignedSingleResetGap (fixedDivisor d) (alpha d i) i r j (error t d k i) := by
  have hi : i ≤ stop := (before.trans after).le.trans hj
  have error_with_fixed_divisor (h : ℕ) (hle : h ≤ stop) (not_reset : d h ≠ 0) :
      0 < fixedDivisor d h ∧ fixedDivisor d h * error t d k i (h + 2) =
        error t d k i h + error t d k i (h + 1) := by
    have eq : actualDivisor t k h = d h := by
      simpa [not_reset] using win.divisor_case h hle
    have step := (win.error_ordinary samples hle not_reset).2
    rw [eq] at step
    exact ⟨fixedDivisor_positive d h, by rw [fixedDivisor_eq not_reset]; exact step⟩
  refine {
    shadow := shadow t d k i
    left := t k i
    right := t k (i + 1)
    cofactor := t k (r + 2)
    resetDivisor := actualDivisor t k r
    coprime := samples.coprime k i
    cofactor_pos := samples.positive k (r + 2)
    first_term := by unfold error; ring1
    shadow_first := shadow_first_scale t d k i
    shadow_second := shadow_second_scale t k positive
    error_before := fun h h₁ h₂ =>
      error_with_fixed_divisor h ((h₂.trans after).le.trans hj) (ordinary_before h h₁ h₂)
    shadow_before := fun h h₁ h₂ => ⟨fixedDivisor_positive d h, by
      rw [fixedDivisor_eq (ordinary_before h h₁ h₂)]
      exact shadow_ordinary t d k i h (ordinary_before h h₁ h₂)⟩
    error_after := fun h h₁ h₂ =>
      error_with_fixed_divisor h (h₂.le.trans hj) (ordinary_after h h₁ h₂)
    first_alignment := win.aligned i hi mark_i
    next_alignment := win.aligned j hj mark_j
    initial_sign := ?_
    reset_output := by rw [error, shadow_at_reset t d k i r reset, sub_zero]
    reset_equation := ?_
  }
  · have neg := win.second_error_negative_at samples (before.trans after) hj
      (ordinary_before i le_rfl before) mark_i mark_j
    apply le_of_not_gt
    intro bad
    exact (add_neg bad neg).ne (win.aligned i hi mark_i)
  · have divide := (samples.divisor_equation k r).2
    have cast :
        (actualDivisor t k r : ℚ) * (t k (r + 2) : ℚ) = (t k r : ℚ) + (t k (r + 1) : ℚ) := by
      exact_mod_cast divide
    rw [cast]
    unfold error
    ring1

/-- Exact alignment in each fixed prefix forces at least two resets
between any two marked smooth offsets. -/
theorem two_resets_between_marks {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    (ratios : ExactRatiosOnPrefixes t d) (positive : ∀ i, 0 < comparisonSum d i)
    (marks : ∀ N, ∃ j ≥ N, SmoothDivisor (d j)) :
    ∀ i j, i < j → SmoothDivisor (d i) → SmoothDivisor (d j) →
      ∃ r s, i < r ∧ r < s ∧ s < j ∧ d r = 0 ∧ d s = 0 := by
  intro i j ordered mark_i mark_j
  by_contra none
  obtain ⟨r, before, after, reset⟩ := reset_between_marks samples ratios positive ordered mark_i mark_j
  have ordinary_before (h : ℕ) (h₁ : i ≤ h) (h₂ : h < r) : d h ≠ 0 := by
    intro hr
    by_cases eq : h = i
    · exact (smooth_divisor_nonzero mark_i) (eq ▸ hr)
    · exact none ⟨h, r, lt_of_le_of_ne h₁ (Ne.symm eq), h₂, after, hr, reset⟩
  have ordinary_after (h : ℕ) (h₁ : r + 1 ≤ h) (h₂ : h < j) : d h ≠ 0 :=
    fun hr => none ⟨r, h, before, Nat.lt_of_succ_le h₁, h₂, reset, hr⟩
  obtain ⟨places, growing, reset_at⟩ := reset_indices (resets_cofinal samples ratios positive marks) j
  apply no_single_reset_between_alignments_of_arbitrary_windows (fixedDivisor d)
    (fixedDivisor_positive d) (alpha d i) (alpha_nonneg (positive i)) (alpha_le_one (positive i))
    i r j before after (fun h => d h = 0)
  intro count
  obtain ⟨stop, stop_ge, mark_stop⟩ := marks (places count + 2)
  have hj : j ≤ stop := (reset_at count).1.trans (by omega)
  obtain ⟨k, win⟩ := samples.exists_prefix ratios (ordered.le.trans hj) mark_i (positive i)
  let window : WeightedAlignedWindow (fun h => d h = 0) i count := {
    stop := stop
    error := error t d k i
    divisor := fun h => actualDivisor t k h
    height := errorHeight t d k i
    resets := places
    reset_output := fun h _ hr => samples.error_reset k i h hr
    ordinary := fun h hlt not_reset => win.error_ordinary samples hlt.le not_reset
    nonnegative := fun _ => negativeHeight_nonneg ..
    control := fun _ _ => negativeHeight_controls_second ..
    monotone := fun _ _ hlt => win.height_nonincreasing samples hlt.le
    contraction := fun h _ hlt hr => win.height_contracts samples hlt.le
      (fun sm => (smooth_divisor_nonzero sm) hr)
    aligned := win.aligned stop le_rfl mark_stop
    increasing := fun h _ => growing (Nat.lt_succ_self h)
    positions := fun h hlt => by
      have place_le : places h ≤ places count := (growing hlt).le
      exact ⟨ordered.le.trans (reset_at h).1, by omega, (reset_at h).2⟩
  }
  refine ⟨window, gap_witness samples win before after hj mark_i mark_j (positive i) reset
    ordinary_before ordinary_after, ?_⟩
  rfl

/-- The current ordinary phase starts after the greatest earlier reset,
or at zero when the initial reset is the only preceding one. -/
private theorem phase_start (d : ℕ → ℕ) (i : ℕ) :
    ∃ start ≤ i, (start = 0 ∨ ∃ r, start = r + 1 ∧ d r = 0) ∧
      ∀ k, start ≤ k → k < i → d k ≠ 0 := by
  classical
  by_cases h : ∃ r < i, d r = 0
  · obtain ⟨r, hri, hreset⟩ := h
    let last := Nat.findGreatest (fun r => d r = 0) (i - 1)
    have bound : last ≤ i - 1 := Nat.findGreatest_le _
    have hlast : d last = 0 :=
      Nat.findGreatest_spec (P := fun r => d r = 0) (n := i - 1) (by omega) hreset
    refine ⟨last + 1, by omega, Or.inr ⟨last, rfl, hlast⟩, ?_⟩
    intro k hlo hhi hr
    have hkl : k ≤ last :=
      Nat.le_findGreatest (P := fun r => d r = 0) (n := i - 1) (by omega) hr
    omega
  · exact ⟨0, Nat.zero_le _, Or.inl rfl, fun k _ hk hr => h ⟨k, hk, hr⟩⟩

/-- Two exact alignments suffice to fix the phase parity at the first one. -/
theorem Prefix.odd_phase_at {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {k anchor stop : ℕ}
    {alignAt : ℕ → Prop} (win : Prefix t d k anchor stop alignAt) (samples : Samples t d)
    {i j : ℕ} (before : i < j) (hj : j ≤ stop) (nonreset : d i ≠ 0)
    (mark_i : alignAt i) (mark_j : alignAt j) : OddPhaseAt d i := by
  have hi : i ≤ stop := before.le.trans hj
  obtain ⟨start, start_le, initial, ordinary⟩ := phase_start d i
  have initial_pos : 0 < error t d k anchor (start + 1) := by
    rcases initial with h | ⟨r, hr, reset⟩
    · rw [h]
      exact samples.error_initial_positive k anchor
    · rw [hr]
      exact lt_of_lt_of_le (by decide) (samples.error_reset k anchor r reset)
  have ord := fun h hlo hhi => win.error_ordinary samples (hhi.le.trans hi)
    (ordinary h hlo hhi)
  have neg := win.second_error_negative_at samples before hj nonreset mark_i mark_j
  have align := win.aligned i hi mark_i
  have ending : start + (i - start) = i := Nat.add_sub_of_le start_le
  have odd : (i - start) % 2 = 1 :=
    odd_ordinary_run_to_alignment (error t d k anchor) (fun h => actualDivisor t k h)
      start (i - start) (by rw [ending]; exact ord) initial_pos
      (by rw [ending]; exact neg) (by rw [ending]; exact align)
  rcases initial with hstart | ⟨r, hr, reset⟩
  · left
    rw [hstart, Nat.sub_zero] at odd
    exact ⟨fun h hlt => ordinary h (by rw [hstart]; omega) hlt, odd⟩
  · right
    refine ⟨r, by omega, reset, fun h hl hh => ordinary h (by omega) hh, ?_⟩
    simpa only [hr] using odd

theorem odd_phase_at_marks {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (samples : Samples t d)
    (ratios : ExactRatiosOnPrefixes t d) (positive : ∀ i, 0 < comparisonSum d i)
    (marks : ∀ N, ∃ j ≥ N, SmoothDivisor (d j)) : OddPhaseAtSmooth d := by
  intro i mark_i
  obtain ⟨j, ordered, mark_j⟩ := marks (i + 1)
  have before : i < j := Nat.lt_of_succ_le ordered
  obtain ⟨_, win⟩ := samples.exists_prefix ratios before.le mark_i (positive i)
  exact win.odd_phase_at samples before le_rfl (smooth_divisor_nonzero mark_i) mark_i mark_j

/-- Eventual equality of each ordered pair of marked ratios suffices
for exact cross-products throughout every fixed prefix. -/
theorem exact_prefixes_of_eventual_ratios {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ}
    (samples : Samples t d) (positive : ∀ i, 0 < comparisonSum d i)
    (ratios : ∀ i j, i < j → SmoothDivisor (d i) → SmoothDivisor (d j) →
      ∃ K, ∀ k ≥ K, comparisonSum d j / comparisonSum d i =
        (actualSum t k j : ℚ) / (actualSum t k i : ℚ)) :
    ExactRatiosOnPrefixes t d := by
  let equation (i j k : ℕ) : Prop :=
    (actualSum t k i : ℚ) * comparisonSum d j = (actualSum t k j : ℚ) * comparisonSum d i
  have ordered (i j : ℕ) (h : i < j) (si : SmoothDivisor (d i)) (sj : SmoothDivisor (d j)) :
      ∃ K, ∀ k ≥ K, equation i j k := by
    obtain ⟨K, hK⟩ := ratios i j h si sj
    refine ⟨K, fun k hk => ?_⟩
    have actualPos : 0 < actualSum t k i :=
      Nat.add_pos_left (samples.positive k i) _
    have actualNe : (actualSum t k i : ℚ) ≠ 0 := by exact_mod_cast actualPos.ne'
    have c := (div_eq_div_iff (positive i).ne' actualNe).mp (hK k hk)
    unfold equation
    rw [mul_comm (actualSum t k i : ℚ)]
    exact c
  have pair (i j : ℕ) : ∃ K, ∀ k ≥ K, SmoothDivisor (d i) → SmoothDivisor (d j) → equation i j k := by
    by_cases si : SmoothDivisor (d i)
    · by_cases sj : SmoothDivisor (d j)
      · rcases lt_trichotomy i j with hij | eq | hji
        · obtain ⟨K, hK⟩ := ordered i j hij si sj
          exact ⟨K, fun k hk _ _ => hK k hk⟩
        · subst j
          exact ⟨0, fun _ _ _ _ => rfl⟩
        · obtain ⟨K, hK⟩ := ordered j i hji sj si
          exact ⟨K, fun k hk _ _ => (hK k hk).symm⟩
      · exact ⟨0, fun _ _ _ bad => False.elim (sj bad)⟩
    · exact ⟨0, fun _ _ bad _ => False.elim (si bad)⟩
  intro stop
  obtain ⟨K, hK⟩ := eventually_uniform
    (fun i k => ∀ j < stop + 1, SmoothDivisor (d i) → SmoothDivisor (d j) → equation i j k)
    (stop + 1) (fun i _ => eventually_uniform
      (fun j k => SmoothDivisor (d i) → SmoothDivisor (d j) → equation i j k) (stop + 1)
      (fun j _ => pair i j))
  exact ⟨K, fun k hk i hi j hj => hK k hk i (by omega) j (by omega)⟩

theorem actual_samples_of_windows {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {start : ℕ → ℕ} (windows : FutureWindows a b start) (base : ℕ) (d : ℕ → ℕ)
    (columns : ∀ i, DivisorLimit (fun k => orbitDivisor a b (start k + (base + i))) (d i)) :
    Samples (fun k i => term a b (start k + (base + i))) d := by
  refine ⟨fun k i => positive_term a b _ ha hb, ?_, ?_, ?_, ?_⟩
  · intro k i
    simpa only [Nat.add_assoc] using term_pair_coprime ha hb hc (start k + (base + i))
  · intro k i
    have update : term a b (start k + (base + i) + 2) =
        reduceSum (term a b (start k + (base + i)) + term a b (start k + (base + i) + 1)) := rfl
    simpa only [actualSum, Nat.add_assoc] using update
  · intro i
    simpa only [actualSum, orbitSum, Nat.add_assoc] using windows.eventually_sum_exceeds ha hb (base + i) 5
  · intro i
    simpa only [actualDivisor, actualSum, orbitDivisor, orbitSum, Nat.add_assoc] using columns i

/-- No normalized orbit windows satisfy eventual exact alignment at all
ordered marked pairs. The phase conditions are derived inside the proof. -/
theorem no_normalized_windows_with_eventually_exact_ratios
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {start : ℕ → ℕ} (windows : FutureWindows a b start) (base : ℕ) (d : ℕ → ℕ)
    (stable : ∀ i, Stable (fun k => orbitLabel a b (start k + i)))
    (divisors : ∀ i, DivisorLimit (fun k => orbitDivisor a b (start k + (base + i))) (d i))
    (aligned : ∀ i j, i < j → SmoothDivisor (d i) → SmoothDivisor (d j) →
      ∃ K, ∀ k ≥ K, comparisonSum d j / comparisonSum d i =
        (orbitSum a b (start k + (base + j)) : ℚ) / (orbitSum a b (start k + (base + i)) : ℚ))
    {ε : ℚ} (positive : 0 < ε) (lower : ∀ i, ε ≤ comparisonSum d i) : False := by
  let t := fun k i => term a b (start k + (base + i))
  have samples : Samples t d := actual_samples_of_windows ha hb hc windows base d divisors
  have sums (i : ℕ) : 0 < comparisonSum d i := positive.trans_le (lower i)
  have exact_prefixes : ExactRatiosOnPrefixes t d := by
    apply exact_prefixes_of_eventual_ratios samples sums
    intro i j hij hi hj
    simpa only [t, actualSum, orbitSum, Nat.add_assoc] using aligned i j hij hi hj
  have marks := cofinal_smooth_of_windows ha hb windows base d stable divisors
  exact no_normalized_windows_with_phase_conditions ha hb hc windows base d stable divisors
    (two_resets_between_marks samples exact_prefixes sums marks)
    (odd_phase_at_marks samples exact_prefixes sums marks) aligned positive lower

end A117339ShadowWindows

end

-- oeis-a117339-conditional
section

/-!
# A117339 from smooth-number separation

This proves the exact eventual-periodicity statement from the sequence-level
separation theorem. Either the uniform smooth gap or the primitive two-variable
fixed-forms Subspace Theorem supplies that explicit number-theoretic premise.
-/

namespace A117339Conditional

open A117339Windows A117339Separation A117339EdgeBridge A117339Scales

theorem periodic_of_exact_window_alignment
    (align : ∀ {a b r : ℕ} {start : ℕ → ℕ}, FutureWindows a b start → 0 < a → 0 < b →
      PolynomiallyLarge (fun k => orbitDivisor a b (start k + r))
        (fun k => A117339Bounded.height a b (start k)) →
      ∀ (d : ℕ → ℕ), (∀ j, DivisorLimit (fun k => windowDivisor a b r start k j) (d j)) →
      ∀ {ε : ℚ}, 0 < ε → (∀ j, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1)) →
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ len,
        ExactPrefixAlignment (fun k => windowSum a b r start (f k)) d (Marked a b r start) len) :
    type_of% @OMA.S_oeis_a117339.main := by
  apply A117339Seeds.target_iff_coprime.mpr
  intro a b ha hb hc
  by_contra escape
  obtain ⟨start, r, d, windows, stable, anchor, columns, _normalized, ε, εpos, lower⟩ :=
    exists_normalized_windows a b ha hb hc escape
  obtain ⟨f, hf, ratios⟩ :=
    align windows ha hb anchor d columns εpos lower
  have marked (j : ℕ) (smooth : SmoothDivisor (d j)) : Marked a b r start j := by
    obtain ⟨K, hK⟩ := eventually_smooth_iff_limit
      (windows.eventually_sum_exceeds ha hb (r + 1 + j) 5) (columns j)
    exact ⟨K, fun k hk => (hK k hk).mpr smooth⟩
  have stableF (j : ℕ) : Stable (fun k => orbitLabel a b ((start ∘ f) k + j)) := by
    obtain ⟨label, K, hK⟩ := stable j
    exact ⟨label, K, fun k hk => hK _ (hk.trans (index_le_of_strictMono hf k))⟩
  have aligned (i j : ℕ) (_ : i < j) (si : SmoothDivisor (d i)) (sj : SmoothDivisor (d j)) :
      ∃ K, ∀ k ≥ K, comparisonSum d j / comparisonSum d i =
        (orbitSum a b ((start ∘ f) k + (r + 1 + j)) : ℚ) /
          (orbitSum a b ((start ∘ f) k + (r + 1 + i)) : ℚ) := by
    obtain ⟨K, hK⟩ := ratios (max i j) j (le_max_right _ _) i (le_max_left _ _)
      (marked j sj) (marked i si)
    refine ⟨K, fun k hk => ?_⟩
    simpa only [windowSum, windowTerm, orbitSum, comparisonSum, Function.comp_apply, Nat.add_assoc]
      using (hK k hk).symm
  exact A117339ShadowWindows.no_normalized_windows_with_eventually_exact_ratios ha hb hc
    (windows.subseq hf) (r + 1) d stableF (fun j => (columns j).comp hf) aligned εpos lower

end A117339Conditional

end

-- oeis-a117339-logarithmic-gap
section

/-!
# A117339 from a weighted bound for four logarithms

The fourth base is the ratio of the clearing coefficients. The weighted
coefficient parameter divides the contribution from the three fixed bases
by the logarithmic height bound of that fourth base.
-/

namespace A117339Separation

def GapEquality (K : ℝ) (degree : ℕ) : Prop :=
  ∀ {u v m n : ℕ} {C Q : ℝ}, Smooth u → Smooth v → 0 < m → 0 < n →
    0 < C → 2 * C ≤ Q →
    (Nat.dist (m * u) (n * v) : ℝ) / (max (m * u) (n * v) : ℕ) ≤ C / Q →
    K * Real.log (max 5 (m * n) : ℕ) ^ degree *
      (1 + Real.log (max 1 (Real.log (max (m * u) (n * v) : ℕ)))) + Real.log (2 * C) < Real.log Q →
    m * u = n * v

end A117339Separation

namespace A117339Conditional

end A117339Conditional

end

-- oeis-a117339-logarithmic-cutoffs
section

/-!
# Separated logarithmic cutoffs

The cutoffs are defined on the logarithm of the window scale. A fixed
cutoff remains smaller than any fixed positive power of the scale.
-/

namespace A117339Scales

open Filter
open scoped Topology

noncomputable def logBandScale (z : ℝ) : ℝ := 2 + max 0 (Real.log z)

def logBandPower (degree band : ℕ) : ℕ := (degree + 2) ^ band

noncomputable def logBandCutoff (degree : ℕ) (z : ℝ) (band : ℕ) : ℕ :=
  ⌈Real.exp (logBandScale z ^ logBandPower degree band)⌉₊

theorem logBandScale_ge (z : ℝ) : 2 ≤ logBandScale z :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem logBandScale_eventually_gt (b : ℝ) : ∀ᶠ z : ℝ in atTop, b < logBandScale z := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop b] with z hz
  have hlog : Real.log z ≤ max 0 (Real.log z) := le_max_right _ _
  unfold logBandScale
  linarith

theorem logBandPower_pos (degree band : ℕ) : 0 < logBandPower degree band := by
  unfold logBandPower
  positivity

theorem logBandPower_gap (degree band : ℕ) :
    degree * logBandPower degree band + 1 < logBandPower degree (band + 1) := by
  have positive := logBandPower_pos degree band
  rw [show logBandPower degree (band + 1) = (degree + 2) * logBandPower degree band by
    rw [logBandPower, pow_succ, logBandPower, Nat.mul_comm]]
  rw [Nat.add_mul]
  omega

theorem logBandCutoff_monotone (degree : ℕ) (z : ℝ) : Monotone (logBandCutoff degree z) := by
  intro a b order
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  have ge : 1 ≤ logBandScale z := (by norm_num : (1 : ℝ) ≤ 2).trans (logBandScale_ge z)
  apply pow_le_pow_right₀ ge
  exact Nat.pow_le_pow_right (by omega : 0 < degree + 2) order

theorem logBandCutoff_pos (degree band : ℕ) (z : ℝ) : 0 < logBandCutoff degree z band := by
  have positive := (Real.exp_pos (logBandScale z ^ logBandPower degree band)).trans_le
    (Nat.le_ceil (Real.exp (logBandScale z ^ logBandPower degree band)))
  exact_mod_cast positive

theorem logBandCutoff_two_le (degree band : ℕ) (z : ℝ) : 2 ≤ logBandCutoff degree z band := by
  have base : 0 < logBandScale z := (by norm_num : (0 : ℝ) < 2).trans_le (logBandScale_ge z)
  have expLarge : 1 < Real.exp (logBandScale z ^ logBandPower degree band) := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact pow_pos base _
  have positive := expLarge.trans_le
    (Nat.le_ceil (Real.exp (logBandScale z ^ logBandPower degree band)))
  exact Nat.succ_le_of_lt (by exact_mod_cast positive)

theorem logBandCutoff_log_bounds (degree band : ℕ) (z : ℝ) :
    logBandScale z ^ logBandPower degree band ≤ Real.log (logBandCutoff degree z band) ∧
      Real.log (logBandCutoff degree z band) ≤ logBandScale z ^ logBandPower degree band + Real.log 2 := by
  let x := logBandScale z ^ logBandPower degree band
  have expOne : 1 ≤ Real.exp x := Real.one_le_exp (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans
    (logBandScale_ge z)) _)
  have lower := Real.log_le_log (Real.exp_pos x) (Nat.le_ceil (Real.exp x))
  rw [Real.log_exp] at lower
  refine ⟨lower, ?_⟩
  have ceilUpper : (logBandCutoff degree z band : ℝ) ≤ 2 * Real.exp x :=
    (Nat.ceil_lt_add_one (Real.exp_nonneg x)).le.trans (by linarith)
  have upper := Real.log_le_log (by exact_mod_cast logBandCutoff_pos degree band z :
    (0 : ℝ) < logBandCutoff degree z band) ceilUpper
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, add_comm] at upper
  exact upper

/-- Each cutoff has logarithmic size smaller than any positive multiple of
the logarithm of the window scale. -/
theorem logBandCutoff_eventually_below (degree band : ℕ) {p : ℝ} (positive : 0 < p) :
    ∀ᶠ z : ℝ in atTop, p * Real.log (logBandCutoff degree z band) < z := by
  let power := logBandPower degree band
  let weight : ℝ := 2 * p * 2 ^ power
  have wPos : 0 < weight := by dsimp [weight]; positivity
  have small := (Real.isLittleO_pow_log_id_atTop (n := power)).bound
    (c := 1 / (2 * weight)) (by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ), small]
    with z hz zPos hSmall
  have logZ : 0 ≤ Real.log z := (by norm_num : (0 : ℝ) ≤ 2).trans hz
  have base : logBandScale z ≤ 2 * Real.log z := by
    simp only [logBandScale, max_eq_right logZ]
    linarith
  have logTwo : Real.log 2 ≤ logBandScale z ^ power := by
    have one : 1 ≤ logBandScale z := (by norm_num : (1 : ℝ) ≤ 2).trans (logBandScale_ge z)
    have large := pow_le_pow_right₀ one (Nat.succ_le_of_lt (logBandPower_pos degree band))
    rw [pow_one] at large
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      ((by linarith [one] : (2 : ℝ) - 1 ≤ logBandScale z).trans large)
  have major : Real.log (logBandCutoff degree z band) ≤ 2 * (2 * Real.log z) ^ power := by
    have first := (logBandCutoff_log_bounds degree band z).2
    have second := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2).trans (logBandScale_ge z)) base power
    linarith only [first, second, logTwo]
  have realSmall : Real.log z ^ power ≤ (1 / (2 * weight)) * z := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg zPos.le, abs_of_nonneg (pow_nonneg logZ _)] using hSmall
  calc
    _ ≤ p * (2 * (2 * Real.log z) ^ power) := mul_le_mul_of_nonneg_left major positive.le
    _ = weight * Real.log z ^ power := by rw [mul_pow]; dsimp [weight]; ring1
    _ ≤ weight * ((1 / (2 * weight)) * z) := mul_le_mul_of_nonneg_left realSmall wPos.le
    _ = z / 2 := by field_simp
    _ < z := by linarith

theorem logBandCutoff_succ_pow_eventually_le (degree band exponent : ℕ) (Y : ℕ → ℕ)
    (large : Tendsto Y atTop atTop) :
    ∀ᶠ k in atTop, (logBandCutoff degree (Real.log (Y k)) band + 1) ^ exponent ≤ Y k := by
  have logLarge := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have bound := logLarge.eventually (logBandCutoff_eventually_below degree band
    (p := 2 * (exponent + 1 : ℕ)) (by positivity))
  filter_upwards [bound, large.eventually_ge_atTop 2] with k hk ybig
  let Q := logBandCutoff degree (Real.log (Y k)) band
  have qbig := logBandCutoff_two_le degree band (Real.log (Y k))
  have qle : Q + 1 ≤ Q ^ 2 := by
    have twice := Nat.mul_le_mul_left Q qbig
    rw [pow_two]
    dsimp [Q] at *
    omega
  have logQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
  have exponentLe : ((2 * exponent : ℕ) : ℝ) ≤ 2 * (exponent + 1 : ℕ) := by push_cast; linarith
  have logY := (mul_le_mul_of_nonneg_right exponentLe logQ).trans_lt hk
  change ((2 * exponent : ℕ) : ℝ) * Real.log Q < Real.log (Y k) at logY
  rw [← Real.log_pow] at logY
  have qPowPos : (0 : ℝ) < (Q : ℝ) ^ (2 * exponent) := by
    have h : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    positivity
  have yp : (0 : ℝ) < Y k := by exact_mod_cast (by omega : 0 < Y k)
  have qPow : Q ^ (2 * exponent) ≤ Y k := by
    exact_mod_cast ((Real.log_le_log_iff qPowPos yp).mp logY.le)
  exact (Nat.pow_le_pow_left qle exponent).trans (by simpa [pow_mul] using qPow)

/-- The first band controls the coefficient height, and the next band
dominates its entire cost in the polynomial logarithmic estimate. -/
theorem logBandCutoff_eventually_dominates (degree band : ℕ) (K a b c : ℝ) :
    ∀ᶠ z : ℝ in atTop,
      K * (a * logBandScale z ^ logBandPower degree band) ^ degree * (b * logBandScale z) + c <
        Real.log (logBandCutoff degree z (band + 1)) := by
  let power := degree * logBandPower degree band + 1
  let constant := K * a ^ degree * b
  let C := constant + max 0 c
  filter_upwards [logBandScale_eventually_gt C] with z hC
  let L := logBandScale z
  have Lgreat : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans (logBandScale_ge z)
  have Lpos : 0 < L := zero_lt_one.trans_le Lgreat
  have one : 1 ≤ L ^ power := one_le_pow₀ Lgreat
  have cCost : c ≤ max 0 c * L ^ power := (le_max_right _ _).trans
    (le_mul_of_one_le_right (le_max_left _ _) one)
  calc
    _ = constant * L ^ power + c := by
      change K * (a * L ^ logBandPower degree band) ^ degree * (b * L) + c = _
      rw [mul_pow, ← pow_mul, Nat.mul_comm (logBandPower degree band) degree]
      unfold constant power
      rw [pow_succ L (degree * logBandPower degree band)]
      ring1
    _ ≤ C * L ^ power := by
      unfold C
      rw [add_mul]
      exact add_le_add le_rfl cCost
    _ < L * L ^ power := mul_lt_mul_of_pos_right (show C < L from hC) (pow_pos Lpos _)
    _ = L ^ (power + 1) := (pow_succ' L power).symm
    _ ≤ L ^ logBandPower degree (band + 1) :=
      pow_le_pow_right₀ Lgreat (Nat.succ_le_of_lt (logBandPower_gap degree band))
    _ ≤ _ := (logBandCutoff_log_bounds degree (band + 1) z).1

end A117339Scales

namespace A117339Separation

open A117339Scales Filter
open scoped Topology

theorem log_clearing_height_of_band {m n exponent degree band : ℕ} (z : ℝ)
    (mp : 0 < m) (np : 0 < n) (bound : m * n ≤ (logBandCutoff degree z band + 1) ^ exponent) :
    Real.log (max 5 (m * n) : ℕ) ≤ (2 + 3 * (exponent : ℝ)) * logBandScale z ^ logBandPower degree band := by
  let Q := logBandCutoff degree z band
  let P := logBandScale z ^ logBandPower degree band
  have Qp : (0 : ℝ) < (Q : ℝ) := by
    dsimp [Q]
    exact_mod_cast logBandCutoff_pos degree band z
  have Qbig : (1 : ℝ) ≤ Q := by
    exact_mod_cast Nat.succ_le_of_lt (logBandCutoff_pos degree band z)
  have Pbig : 2 ≤ P := by
    have base := logBandScale_ge z
    have p := pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans base)
      (Nat.succ_le_of_lt (logBandPower_pos degree band))
    simpa only [pow_one] using base.trans (show logBandScale z ≤ P by simpa only [pow_one] using p)
  have logTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have logQ := (logBandCutoff_log_bounds degree band z).2
  change Real.log Q ≤ P + Real.log 2 at logQ
  have logNext : Real.log ((Q : ℝ) + 1) ≤ 3 * P := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (Q : ℝ) + 1) (by linarith : (Q : ℝ) + 1 ≤ 2 * Q)
    rw [Real.log_mul (by norm_num) Qp.ne'] at h
    linarith only [h, logQ, logTwo, Pbig]
  rcases le_total 5 (m * n) with small | large
  · have castBound : ((m * n : ℕ) : ℝ) ≤ ((Q : ℝ) + 1) ^ exponent := by exact_mod_cast bound
    have h := Real.log_le_log (by exact_mod_cast Nat.mul_pos mp np : (0 : ℝ) < ((m * n : ℕ) : ℝ)) castBound
    rw [Real.log_pow] at h
    have hl := mul_le_mul_of_nonneg_left logNext (Nat.cast_nonneg exponent)
    rw [max_eq_right small]
    change _ ≤ (2 + 3 * (exponent : ℝ)) * P
    nlinarith only [h, hl, Pbig]
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    rw [max_eq_left large, Nat.cast_ofNat]
    change Real.log 5 ≤ (2 + 3 * (exponent : ℝ)) * P
    have extra : 0 ≤ (exponent : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith only [h, Pbig, extra]

theorem log_scaled_height_of_power {H Y exponent : ℕ} (hH : 0 < H) (loge : 1 ≤ Real.log Y)
    (size : H ≤ Y ^ exponent) :
    1 + Real.log (max 1 (Real.log H)) ≤ (2 + (exponent : ℝ)) * logBandScale (Real.log Y) := by
  let z := Real.log Y
  have castBound : (H : ℝ) ≤ (Y : ℝ) ^ exponent := by exact_mod_cast size
  have h := Real.log_le_log (by exact_mod_cast hH : (0 : ℝ) < H) castBound
  rw [Real.log_pow] at h
  have upper : max 1 (Real.log H) ≤ ((exponent : ℝ) + 1) * z := by
    have extra : 0 ≤ (exponent : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact max_le (by nlinarith [loge, extra]) (h.trans (by nlinarith [loge]))
  have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left (1 : ℝ) _)) upper
  have coeffPos : 0 < (exponent : ℝ) + 1 := by positivity
  have zpos : 0 < z := zero_lt_one.trans_le loge
  rw [Real.log_mul coeffPos.ne' zpos.ne'] at hlog
  have logCoeff := Real.log_le_sub_one_of_pos coeffPos
  have zlog : 0 ≤ Real.log z := Real.log_nonneg loge
  have scale : logBandScale z = 2 + Real.log z := by simp [logBandScale, max_eq_right zlog]
  rw [scale]
  have extra : 0 ≤ (exponent : ℝ) * Real.log z := mul_nonneg (Nat.cast_nonneg _) zlog
  nlinarith only [hlog, logCoeff, zlog, extra, Nat.cast_nonneg (α := ℝ) exponent]

/-- The polynomial logarithmic estimate forces exact alignment across a
separated band. The heights of the clearing coefficients are controlled by
the lower cutoff, and the error is controlled by the upper cutoff. -/
theorem eventually_equal_of_logBand {K a b C : ℝ} {degree band : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K) (Cpos : 0 < C)
    (z : ℕ → ℝ) (large : Tendsto z atTop atTop) (U V m n : ℕ → ℕ)
    (smooth : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k) ∧ 0 < m k ∧ 0 < n k)
    (coeff : ∀ᶠ k in atTop, Real.log (max 5 (m k * n k) : ℕ) ≤
      a * logBandScale (z k) ^ logBandPower degree band)
    (height : ∀ᶠ k in atTop,
      1 + Real.log (max 1 (Real.log (max (m k * U k) (n k * V k) : ℕ))) ≤ b * logBandScale (z k))
    (close : ∀ᶠ k in atTop, (Nat.dist (m k * U k) (n k * V k) : ℝ) /
      (max (m k * U k) (n k * V k) : ℕ) ≤ C / logBandCutoff degree (z k) (band + 1)) :
    ∀ᶠ k in atTop, m k * U k = n k * V k := by
  have dominance := large.eventually (logBandCutoff_eventually_dominates degree band K a b (Real.log (2 * C)))
  have enough := large.eventually (logBandCutoff_eventually_dominates degree band 0 0 0 (Real.log (2 * C)))
  filter_upwards [smooth, coeff, height, close, dominance, enough] with k hs hc hh he hg hq
  obtain ⟨hu, hv, hm, hn⟩ := hs
  let H := max (m k * U k) (n k * V k)
  let A := Real.log (max 5 (m k * n k) : ℕ)
  let Q : ℝ := logBandCutoff degree (z k) (band + 1)
  have Qpos : 0 < Q := by
    change (0 : ℝ) < (logBandCutoff degree (z k) (band + 1) : ℝ)
    exact_mod_cast logBandCutoff_pos degree (band + 1) (z k)
  have hQ : 2 * C ≤ Q := by
    apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < 2 * C) Qpos).mp
    simpa only [neg_zero, zero_mul, zero_add] using hq.le
  have Afinal : 0 ≤ A := Real.log_nonneg (by exact_mod_cast ((by decide : (1 : ℕ) ≤ 5).trans (le_max_left ..)))
  have hA := pow_le_pow_left₀ Afinal hc degree
  have hH : 0 ≤ 1 + Real.log (max 1 (Real.log H)) := by
    linarith [Real.log_nonneg (le_max_left 1 (Real.log H))]
  have major := mul_le_mul hA hh hH (pow_nonneg (Afinal.trans hc) _)
  have major' := mul_le_mul_of_nonneg_left major Kpos.le
  apply estimate hu hv hm hn Cpos hQ he
  have bound : K * A ^ degree * (1 + Real.log (max 1 (Real.log H))) + Real.log (2 * C) ≤
      K * (a * logBandScale (z k) ^ logBandPower degree band) ^ degree * (b * logBandScale (z k)) +
        Real.log (2 * C) := by
    simpa only [H, mul_assoc] using add_le_add major' (le_refl (Real.log (2 * C)))
  exact bound.trans_lt hg

end A117339Separation

namespace A117339Word

open A117339Scales A117339Separation Filter
open scoped Topology

/-- Bounded-length comparison words determine the exact ratio of two
smooth sums when the divisor cutoffs separate their coefficient heights
from their approximation errors. -/
theorem eventually_align_words_of_logBands {K : ℝ} {degree band lenW lenZ exponent : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K) {C : ℚ} (Cpos : 0 < C)
    (Y U V : ℕ → ℕ) (large : Tendsto Y atTop atTop) (w z : ℕ → List ℕ) (B : ℕ → ℚ)
    (positiveW : ∀ k, 0 < sumCoefficient (w k)) (positiveZ : ∀ k, 0 < sumCoefficient (z k))
    (lengthW : ∀ k, (w k).length ≤ lenW) (lengthZ : ∀ k, (z k).length ≤ lenZ)
    (retained : ∀ᶠ k in atTop, ∀ d, d ∈ w k ∨ d ∈ z k → d ≤ logBandCutoff degree (Real.log (Y k)) band)
    (smooth : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k))
    (size : ∀ᶠ k in atTop, U k ≤ Y k ^ exponent ∧ V k ≤ Y k ^ exponent)
    (close : ∀ᶠ k in atTop, ∃ lower t : ℚ,
      0 < lower ∧ lower ≤ (U k : ℚ) ∧ lower ≤ (V k : ℚ) ∧
        |(U k : ℚ) - B k * sumCoefficient (w k)| ≤ t ∧
        |(V k : ℚ) - B k * sumCoefficient (z k)| ≤ t ∧
        2 * t / lower ≤ C / logBandCutoff degree (Real.log (Y k)) (band + 1)) :
    ∀ᶠ k in atTop, (U k : ℚ) / (V k : ℚ) = sumCoefficient (w k) / sumCoefficient (z k) := by
  classical
  choose m n clear using fun k => clear_positive_sums (w k) (z k) (positiveW k) (positiveZ k)
  let logY (k : ℕ) := Real.log (Y k)
  let total := lenW + lenZ + (lenW + lenZ)
  have powerBound : ∀ᶠ k in atTop, m k * n k ≤ (logBandCutoff degree (logY k) band + 1) ^ total := by
    filter_upwards [retained] with k h
    let Q := logBandCutoff degree (logY k) band
    have wUpper : coefficientBound (w k) ≤ (Q + 1) ^ lenW :=
      (coefficientBound_le_pow _ _ (fun d hd => h d (Or.inl hd))).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (lengthW k))
    have zUpper : coefficientBound (z k) ≤ (Q + 1) ^ lenZ :=
      (coefficientBound_le_pow _ _ (fun d hd => h d (Or.inr hd))).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (lengthZ k))
    have both := Nat.mul_le_mul wUpper zUpper
    rw [← pow_add] at both
    have hm := (clear k).2.2.2.1.trans both
    have hn := (clear k).2.2.2.2.trans both
    simpa only [total, pow_add] using Nat.mul_le_mul hm hn
  have coefficients : ∀ᶠ k in atTop, Real.log (max 5 (m k * n k) : ℕ) ≤
      (2 + 3 * (total : ℝ)) * logBandScale (logY k) ^ logBandPower degree band := by
    filter_upwards [powerBound] with k hk
    exact log_clearing_height_of_band (logY k) (clear k).1 (clear k).2.1 hk
  have logLarge : Tendsto logY atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have totalBound := logBandCutoff_succ_pow_eventually_le degree band total Y large
  have heights : ∀ᶠ k in atTop,
      1 + Real.log (max 1 (Real.log (max (m k * U k) (n k * V k) : ℕ))) ≤
        (2 + ((exponent + 1 : ℕ) : ℝ)) * logBandScale (logY k) := by
    filter_upwards [powerBound, totalBound, size, smooth, logLarge.eventually_ge_atTop 1] with k hp hY hs hSm hlog
    have mn := hp.trans hY
    have mY := (Nat.le_mul_of_pos_right _ (clear k).2.1).trans mn
    have nY := (Nat.le_mul_of_pos_left _ (clear k).1).trans mn
    apply log_scaled_height_of_power ((Nat.mul_pos (clear k).1 hSm.1.1).trans_le (le_max_left _ _)) hlog
    rw [pow_succ']
    exact max_le (Nat.mul_le_mul mY hs.1) (Nat.mul_le_mul nY hs.2)
  have smoothAndPos : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k) ∧ 0 < m k ∧ 0 < n k := by
    filter_upwards [smooth] with k hs
    exact ⟨hs.1, hs.2, (clear k).1, (clear k).2.1⟩
  have relative : ∀ᶠ k in atTop,
      (Nat.dist (m k * U k) (n k * V k) : ℝ) / (max (m k * U k) (n k * V k) : ℕ) ≤
        (C : ℝ) / logBandCutoff degree (logY k) (band + 1) := by
    filter_upwards [close] with k hk
    obtain ⟨lower, t, hl, hu, hv, hwe, hze, herror⟩ := hk
    have hm : (0 : ℚ) < m k := by exact_mod_cast (clear k).1
    have hn : (0 : ℚ) < n k := by exact_mod_cast (clear k).2.1
    have cleared := relative_cleared_error hm hn hl hu hv hwe hze (clear k).2.2.1
    have rat : (Nat.dist (m k * U k) (n k * V k) : ℚ) / (max (m k * U k) (n k * V k) : ℕ) ≤
        C / logBandCutoff degree (logY k) (band + 1) := by
      simpa only [cast_dist_eq_abs, Nat.cast_mul, Nat.cast_max] using cleared.trans herror
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr rat
  have equality := eventually_equal_of_logBand estimate Kpos (by exact_mod_cast Cpos) logY logLarge
    U V m n smoothAndPos coefficients heights relative
  filter_upwards [equality, smooth] with k he hs
  have heq : (m k : ℚ) * (U k : ℚ) = (n k : ℚ) * (V k : ℚ) := by exact_mod_cast he
  have vm : (m k : ℚ) ≠ 0 := by exact_mod_cast (clear k).1.ne'
  have vV : (V k : ℚ) ≠ 0 := by exact_mod_cast hs.2.1.ne'
  apply (div_eq_div_iff vV (positiveZ k).ne').mpr
  apply mul_left_cancel₀ vm
  calc
    _ = ((m k : ℚ) * (U k : ℚ)) * sumCoefficient (z k) := by ring1
    _ = ((n k : ℚ) * (V k : ℚ)) * sumCoefficient (z k) := by rw [heq]
    _ = (V k : ℚ) * ((n k : ℚ) * sumCoefficient (z k)) := by ring1
    _ = (V k : ℚ) * ((m k : ℚ) * sumCoefficient (w k)) := by rw [(clear k).2.2.1]
    _ = _ := by ring1

end A117339Word

end

-- oeis-a117339-logarithmic-alignment
section

/-!
# Finite prefix cuts for the polynomial logarithm estimate

The lower cutoff bounds every retained divisor, and the upper cutoff is
passed by the omitted divisors and by any polynomially large anchor.
-/

namespace A117339Windows

open A117339Scales Filter
open scoped Topology

/-- Choose a fixed mask and a fixed band on a subsequence. The upper
cutoff lies below every prescribed positive power of the large scale,
and a divisor fixed on a tail stays outside the omitted columns. -/
theorem logBand_prefix_plan (q : ℕ → ℕ → ℕ) (Y d : ℕ → ℕ) (len degree power : ℕ)
    (large : Tendsto Y atTop atTop)
    (fixed : ∀ h, d h ≠ 0 → ∃ K, ∀ k ≥ K, q k h = d h) :
    ∃ (m : Fin (len + 1)) (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧
      (∀ h, cut h = true → d h = 0) ∧
      (∀ k, logBandCutoff degree (Real.log (Y (f k))) ((m : ℕ) + 1) ^ power < Y (f k)) ∧
      ∀ k h, h < len →
        (cut h = true → logBandCutoff degree (Real.log (Y (f k))) ((m : ℕ) + 1) ≤ q (f k) h) ∧
        (cut h = false → q (f k) h ≤ logBandCutoff degree (Real.log (Y (f k))) m) := by
  obtain ⟨m, g, cut, mono, outside, bands⟩ := exists_separated_prefix_cut q
    (fun k => logBandCutoff degree (Real.log (Y k))) len
    (fun k => logBandCutoff_monotone degree (Real.log (Y k)))
  let high (k : ℕ) := logBandCutoff degree (Real.log (Y k)) ((m : ℕ) + 1)
  have below : ∀ᶠ k in atTop, high k ^ power < Y k := by
    filter_upwards [logBandCutoff_succ_pow_eventually_le degree ((m : ℕ) + 1) (power + 1) Y large]
      with k hk
    have qPos : 0 < high k := logBandCutoff_pos degree ((m : ℕ) + 1) (Real.log (Y k))
    exact ((Nat.pow_le_pow_left (Nat.le_succ (high k)) power).trans_lt
      (Nat.pow_lt_pow_right (by omega : 1 < high k + 1) (Nat.lt_succ_self power))).trans_le hk
  have logLarge : Tendsto (fun k => Real.log (Y k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have rises (B : ℕ) : ∀ᶠ k in atTop, B < high k := by
    by_cases zero : B = 0
    · exact Eventually.of_forall (fun k => by
        simpa only [zero, high] using logBandCutoff_pos degree ((m : ℕ) + 1) (Real.log (Y k)))
    · have threshold := logLarge.eventually (logBandCutoff_eventually_dominates degree m 0 0 0 (Real.log B))
      filter_upwards [threshold] with k hk
      have hp : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero zero
      have hq : (0 : ℝ) < high k := by
        change (0 : ℝ) < (logBandCutoff degree (Real.log (Y k)) ((m : ℕ) + 1) : ℝ)
        exact_mod_cast logBandCutoff_pos degree ((m : ℕ) + 1) (Real.log (Y k))
      have logs : Real.log B < Real.log (high k) := by simpa only [zero_mul, zero_add] using hk
      exact_mod_cast (Real.log_lt_log_iff hp hq).mp logs
  have valid (h : ℕ) (dropped : cut h = true) : d h = 0 := by
    by_contra nonzero
    have inside : h < len := by
      by_contra! beyond
      rw [outside h beyond] at dropped
      contradiction
    obtain ⟨K, hK⟩ := fixed h nonzero
    obtain ⟨M, hM⟩ := eventually_atTop.mp (rises (d h))
    let k := max K M
    have later := index_le_of_strictMono mono k
    have highFixed := hM (g k) ((le_max_right ..).trans later)
    have dEq := hK (g k) ((le_max_left ..).trans later)
    have upper := (bands k h inside).1 dropped
    rw [dEq] at upper
    exact highFixed.not_ge upper
  obtain ⟨N, hN⟩ := eventually_atTop.mp below
  let f (k : ℕ) := g (N + k)
  have grows : StrictMono f := fun _ _ order => mono (Nat.add_lt_add_left order N)
  refine ⟨m, f, cut, grows, valid, fun k => hN (f k) ?_, fun k h hi => bands (N + k) h hi⟩
  exact (Nat.le_add_right ..).trans (index_le_of_strictMono mono (N + k))

end A117339Windows

namespace A117339Word

open A117339Scales A117339Separation Filter
open scoped Topology

private theorem retained_entries_le {q : ℕ → ℕ} {cut : ℕ → Bool} {l Q : ℕ}
    (small : ∀ h < l, cut h = false → q h ≤ Q) (d : ℕ) (member : d ∈ retainedPrefix q cut l) : d ≤ Q := by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp member
  cases flag : cut h
  · simpa only [flag, Bool.false_eq_true, if_false] using small h (List.mem_range.mp hh) flag
  · simp

/-- The omitted updates in a finite recurrence prefix are small enough
for exact alignment when their divisors exceed the upper cutoff. -/
theorem eventually_align_tagged_of_logBands {K : ℝ} {degree band exponent C : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K) (Cpos : 0 < C)
    (x divisor : ℕ → ℕ → ℕ) (cut : ℕ → Bool) (i j : ℕ) (Y : ℕ → ℕ) (large : Tendsto Y atTop atTop)
    (positiveI : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut i))
    (positiveJ : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut j))
    (smooth : ∀ᶠ k in atTop, Smooth (x k i + x k (i + 1)) ∧ Smooth (x k j + x k (j + 1)))
    (size : ∀ᶠ k in atTop,
      x k i + x k (i + 1) ≤ Y k ^ exponent ∧ x k j + x k (j + 1) ≤ Y k ^ exponent)
    (retained : ∀ k h, h < max i j → cut h = false → divisor k h ≤ logBandCutoff degree (Real.log (Y k)) band)
    (recurrence : ∀ k h, h < max i j →
      0 < divisor k h ∧ divisor k h * x k (h + 2) = x k h + x k (h + 1))
    (windows : ∀ k, ∃ H L : ℚ,
      0 ≤ H ∧ 0 < L ∧ H ≤ (C : ℚ) * L ∧
      (x k 1 : ℚ) ≤ H / (logBandCutoff degree (Real.log (Y k)) (band + 1) : ℕ) ∧
      L ≤ (x k i : ℚ) + (x k (i + 1) : ℚ) ∧ L ≤ (x k j : ℚ) + (x k (j + 1) : ℚ) ∧
      (∀ h < max i j, (x k h : ℚ) + (x k (h + 1) : ℚ) ≤ H) ∧
      (∀ h < max i j, cut h = true → logBandCutoff degree (Real.log (Y k)) (band + 1) ≤ divisor k h)) :
    ∀ᶠ k in atTop,
      ((x k i + x k (i + 1) : ℕ) : ℚ) / ((x k j + x k (j + 1) : ℕ) : ℚ) =
        sumCoefficient (retainedPrefix (divisor k) cut i) / sumCoefficient (retainedPrefix (divisor k) cut j) := by
  let n := max i j
  let C' : ℚ := (2 : ℚ) ^ (n + 2) * C
  refine eventually_align_words_of_logBands (band := band) estimate Kpos (C := C') (by positivity) Y
    (fun k => x k i + x k (i + 1)) (fun k => x k j + x k (j + 1)) large
    (fun k => retainedPrefix (divisor k) cut i) (fun k => retainedPrefix (divisor k) cut j)
    (fun k => (x k 0 : ℚ)) positiveI positiveJ
    (lenW := i) (lenZ := j) (fun _ => by simp [retainedPrefix, prefixWord])
    (fun _ => by simp [retainedPrefix, prefixWord]) ?_ smooth size ?_
  · refine Eventually.of_forall fun k d member => ?_
    have bounded (l : ℕ) (hl : l ≤ n) (hd : d ∈ retainedPrefix (divisor k) cut l) :
        d ≤ logBandCutoff degree (Real.log (Y k)) band :=
      retained_entries_le (fun h hh => retained k h (hh.trans_le hl)) d hd
    exact member.elim (bounded i (le_max_left _ _)) (bounded j (le_max_right _ _))
  · refine Eventually.of_forall fun k => ?_
    obtain ⟨H, L, hH, hL, major, start, lowI, lowJ, upper, omitted⟩ := windows k
    let Q := logBandCutoff degree (Real.log (Y k)) (band + 1)
    have Qp : 0 < (Q : ℚ) := by
      dsimp [Q]
      exact_mod_cast logBandCutoff_pos degree (band + 1) (Real.log (Y k))
    let bound := (2 : ℚ) ^ (n + 1) * (H / Q)
    have err (l : ℕ) (leN : l ≤ n) :
        |((x k l + x k (l + 1) : ℕ) : ℚ) -
          (x k 0 : ℚ) * sumCoefficient (retainedPrefix (divisor k) cut l)| ≤ bound := by
      rw [Nat.cast_add]
      have raw := sum_error_of_word_prefix (x k) (divisor k) cut l hH Qp start
        (fun h hh => recurrence k h (hh.trans_le leN))
        (fun h hh => upper h (hh.trans_le leN))
        (fun h hh hc => by exact_mod_cast omitted h (hh.trans_le leN) hc)
      exact raw.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) (Nat.succ_le_succ leN))
        (div_nonneg hH Qp.le))
    refine ⟨L, bound, hL, by simpa only [Nat.cast_add] using lowI, by simpa only [Nat.cast_add] using lowJ,
      err i (le_max_left _ _), err j (le_max_right _ _), ?_⟩
    apply (div_le_div_iff₀ hL Qp).mpr
    have identity : 2 * bound * (Q : ℚ) = (2 : ℚ) ^ (n + 2) * H := by
      dsimp only [bound]
      rw [pow_succ]
      field_simp
      ring1
    rw [identity]
    simpa only [C', mul_assoc] using mul_le_mul_of_nonneg_left major (by positivity : (0 : ℚ) ≤ 2 ^ (n + 2))

/-- After the first alignment, use the old word to obtain bounded
representatives of the exact smooth ratio before cutting a further band. -/
theorem preserve_aligned_ratio_of_logBands {K : ℝ} {degree band : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K)
    (divisor : ℕ → ℕ → ℕ) (cut : ℕ → Bool) (i j : ℕ) (Y U V : ℕ → ℕ) (large : Tendsto Y atTop atTop)
    {lower : ℚ} (lowerPos : 0 < lower)
    (positiveI : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut i))
    (positiveJ : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut j))
    (smooth : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k))
    (previous : ∀ᶠ k in atTop, (U k : ℚ) / (V k : ℚ) =
      sumCoefficient (prefixWord (divisor k) i) / sumCoefficient (prefixWord (divisor k) j))
    (oldLower : ∀ k, lower ≤ sumCoefficient (prefixWord (divisor k) i) ∧
      lower ≤ sumCoefficient (prefixWord (divisor k) j))
    (oldBounds : ∀ k h, h < max i j → divisor k h ≤ Y k)
    (retained : ∀ k h, h < max i j → cut h = false → divisor k h ≤ logBandCutoff degree (Real.log (Y k)) band)
    (omitted : ∀ k h, h < max i j → cut h = true → logBandCutoff degree (Real.log (Y k)) (band + 1) ≤ divisor k h) :
    ∀ᶠ k in atTop, (U k : ℚ) / (V k : ℚ) =
      sumCoefficient (retainedPrefix (divisor k) cut i) / sumCoefficient (retainedPrefix (divisor k) cut j) := by
  classical
  let oldI (k : ℕ) := prefixWord (divisor k) i
  let oldJ (k : ℕ) := prefixWord (divisor k) j
  let bound (k : ℕ) := coefficientBound (oldI k) * coefficientBound (oldJ k)
  let P (k : ℕ) := (Smooth (U k) ∧ Smooth (V k)) ∧
    (U k : ℚ) / (V k : ℚ) = sumCoefficient (oldI k) / sumCoefficient (oldJ k)
  have reduced (k : ℕ) : ∃ u v : ℕ, P k → Smooth u ∧ Smooth v ∧ u ≤ bound k ∧ v ≤ bound k ∧
      (u : ℚ) / (v : ℚ) = (U k : ℚ) / (V k : ℚ) := by
    by_cases hk : P k
    · obtain ⟨u, v, hu, hv, bu, bv, ratio⟩ := reduced_ratio_of_word hk.1.1 hk.1.2
        (lowerPos.trans_le (oldLower k).1) (lowerPos.trans_le (oldLower k).2) hk.2
      exact ⟨u, v, fun _ => ⟨hu, hv, bu, bv, ratio⟩⟩
    · exact ⟨1, 1, fun h => (hk h).elim⟩
  choose u v spec using reduced
  have onTail : ∀ᶠ k in atTop, P k := smooth.and previous
  have repSmooth : ∀ᶠ k in atTop, Smooth (u k) ∧ Smooth (v k) := by
    filter_upwards [onTail] with k hk
    exact ⟨(spec k hk).1, (spec k hk).2.1⟩
  have size : ∀ᶠ k in atTop, u k ≤ Y k ^ (2 * i + 2 * j) ∧ v k ≤ Y k ^ (2 * i + 2 * j) := by
    filter_upwards [onTail, large.eventually_ge_atTop 2] with k hk ybig
    have coeff (m : ℕ) (hm : m ≤ max i j) : coefficientBound (prefixWord (divisor k) m) ≤ Y k ^ (2 * m) := by
      have entry (d : ℕ) (hd : d ∈ prefixWord (divisor k) m) : d ≤ Y k := by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hd
        exact oldBounds k h ((List.mem_range.mp hh).trans_le hm)
      simpa only [prefixWord, List.length_map, List.length_range] using
        coefficientBound_le_scale_power (prefixWord (divisor k) m) ybig entry
    have both : bound k ≤ Y k ^ (2 * i + 2 * j) := by
      rw [pow_add]
      exact Nat.mul_le_mul (coeff i (le_max_left _ _)) (coeff j (le_max_right _ _))
    exact ⟨(spec k hk).2.2.1.trans both, (spec k hk).2.2.2.1.trans both⟩
  let B (k : ℕ) := (v k : ℚ) / sumCoefficient (oldJ k)
  let n := max i j
  let C : ℚ := (2 : ℚ) ^ (n + 2) * (2 : ℚ) ^ n / lower
  have align := eventually_align_words_of_logBands (band := band) estimate Kpos (C := C) (by positivity)
    Y u v large (fun k => retainedPrefix (divisor k) cut i) (fun k => retainedPrefix (divisor k) cut j)
    B positiveI positiveJ (lenW := i) (lenZ := j) (fun _ => by simp [retainedPrefix, prefixWord])
    (fun _ => by simp [retainedPrefix, prefixWord]) ?_ repSmooth size ?_
  · filter_upwards [align, onTail] with k ha hk
    exact (spec k hk).2.2.2.2.symm.trans ha
  · exact Eventually.of_forall fun k d member => member.elim
      (retained_entries_le (fun h hh => retained k h (hh.trans_le (le_max_left _ _))) d)
      (retained_entries_le (fun h hh => retained k h (hh.trans_le (le_max_right _ _))) d)
  · filter_upwards [onTail] with k hk
    let Q : ℚ := logBandCutoff degree (Real.log (Y k)) (band + 1)
    have Qpos : 0 < Q := by
      dsimp [Q]
      exact_mod_cast logBandCutoff_pos degree (band + 1) (Real.log (Y k))
    let t : ℚ := (2 : ℚ) ^ (n + 1) * ((2 : ℚ) ^ n / Q)
    have vPos : (0 : ℚ) < v k := by exact_mod_cast (spec k hk).2.1.1
    have oldJPos : 0 < sumCoefficient (oldJ k) := lowerPos.trans_le (oldLower k).2
    have Bpos : 0 < B k := div_pos vPos oldJPos
    have eqV : B k * sumCoefficient (oldJ k) = v k := div_mul_cancel₀ _ oldJPos.ne'
    have eqU : B k * sumCoefficient (oldI k) = u k := by
      have ratio := (spec k hk).2.2.2.2.trans hk.2
      have cross := (div_eq_div_iff vPos.ne' oldJPos.ne').mp ratio
      dsimp only [B]
      rw [div_mul_eq_mul_div₀, mul_comm (v k : ℚ), ← cross, mul_div_cancel_right₀ _ oldJPos.ne']
    have err (l : ℕ) (hl : l ≤ n) :
        |sumCoefficient (prefixWord (divisor k) l) - sumCoefficient (retainedPrefix (divisor k) cut l)| ≤ t := by
      have raw := cut_error_prefix_coefficient (divisor k) cut l Qpos
        (fun h hh drop => by
          dsimp only [Q]
          exact_mod_cast omitted k h (hh.trans_le hl) drop)
      exact raw.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hl))
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hl) Qpos.le)
        (by positivity) (by positivity))
    refine ⟨B k * lower, B k * t, mul_pos Bpos lowerPos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← eqU]
      exact mul_le_mul_of_nonneg_left (oldLower k).1 Bpos.le
    · rw [← eqV]
      exact mul_le_mul_of_nonneg_left (oldLower k).2 Bpos.le
    · rw [← eqU, ← mul_sub, abs_mul, abs_of_nonneg Bpos.le]
      exact mul_le_mul_of_nonneg_left (err i (le_max_left _ _)) Bpos.le
    · rw [← eqV, ← mul_sub, abs_mul, abs_of_nonneg Bpos.le]
      exact mul_le_mul_of_nonneg_left (err j (le_max_right _ _)) Bpos.le
    · change 2 * (B k * t) / (B k * lower) ≤ C / Q
      rw [mul_left_comm (2 : ℚ), mul_div_mul_left _ _ Bpos.ne']
      apply le_of_eq
      dsimp only [C, t]
      rw [pow_succ]
      ring1

end A117339Word

namespace A117339Windows

open A117339Scales A117339Separation A117339Word A117339Spacing A117339Bounded
open OMA.S_oeis_a117339 Filter
open scoped Topology

private theorem tendsto_of_escapes {Y : ℕ → ℕ} (large : Escapes Y) : Tendsto Y atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := large B
  exact eventually_atTop.mpr ⟨N, fun k hk => (hN k hk).le⟩

private theorem logBand_word_positive {q : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {cut : ℕ → Bool} {len : ℕ}
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h)) (valid : ∀ h, cut h = true → d h = 0)
    {ε : ℚ} (εpos : 0 < ε) (lower : ∀ h ≤ len, ε ≤ comparisonTerm d h + comparisonTerm d (h + 1)) :
    ∃ N, ∀ k ≥ N, ∀ h ≤ len, 0 < sumCoefficient (retainedPrefix (q k) cut h) := by
  obtain ⟨N, hN⟩ := sumCoefficient_eventually_lower_bound q d (fun _ => cut) columns
    (fun _ h hc => valid h hc) (len + 1) εpos (fun h hh => lower h (by omega))
  exact ⟨N, fun k hk h hh => (div_pos εpos (by norm_num : (0 : ℚ) < 2)).trans_le
    (hN k hk h (Nat.lt_succ_of_le hh))⟩

/-- The first prefix alignment using the polynomial logarithmic estimate.
The anchor divisor is already polynomially large and is omitted regardless
of which separated band is selected. -/
theorem first_alignment_of_logBands {K : ℝ} {degree : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K)
    {a b r : ℕ} {start : ℕ → ℕ} (windows : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b)
    (anchor : PolynomiallyLarge (fun k => orbitDivisor a b (start k + r)) (fun k => height a b (start k)))
    (d : ℕ → ℕ) (columns : ∀ h, DivisorLimit (fun k => windowDivisor a b r start k h) (d h))
    (len : ℕ) {ε : ℚ} (εpos : 0 < ε)
    (lower : ∀ h ≤ len, ε ≤ comparisonTerm d h + comparisonTerm d (h + 1)) :
    ∃ (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧ (∀ h, cut h = true → d h = 0) ∧
      AlignedPrefix (fun k => windowSum a b r start (f k))
        (fun k => windowDivisor a b r start (f k)) cut (Marked a b r start) len := by
  let X (k : ℕ) := height a b (start k)
  let q := windowDivisor a b r start
  obtain ⟨p, anchorLarge⟩ := anchor
  have fixed (h : ℕ) (ordinary : d h ≠ 0) : ∃ N, ∀ k ≥ N, q k h = d h := by
    rcases columns h with ⟨zero, _⟩ | ⟨_, N, hN⟩
    · exact (ordinary zero).elim
    · exact ⟨N, hN⟩
  obtain ⟨band, g, cut, mono, valid, high, split⟩ :=
    logBand_prefix_plan q X d len degree (p + 1) (tendsto_of_escapes windows.divergent) fixed
  obtain ⟨N, wordPos⟩ := logBand_word_positive (fun h => (columns h).comp mono) valid εpos lower
  let f (k : ℕ) := g (N + k)
  have grows : StrictMono f := fun _ _ order => mono (Nat.add_lt_add_left order N)
  let t := windowTerm a b r (start ∘ f)
  let divisor := windowDivisor a b r (start ∘ f)
  let Y (k : ℕ) := X (f k)
  let Q (k : ℕ) := logBandCutoff degree (Real.log (Y k)) ((band : ℕ) + 1)
  let cap := 2 * 3220 ^ (r + 1 + len)
  let C := cap * 1610
  have Cpos : 0 < C := by dsimp [C, cap]; positivity
  have late : Tendsto Y atTop atTop := tendsto_of_escapes (windows.subseq grows).divergent
  have positive (k h : ℕ) (hh : h ≤ len) : 0 < sumCoefficient (retainedPrefix (divisor k) cut h) :=
    wordPos (N + k) (Nat.le_add_right ..) h hh
  have sumEq (k h : ℕ) : t k h + t k (h + 1) = orbitSum a b (start (f k) + (r + 1 + h)) := by
    simp only [t, windowTerm, orbitSum, Function.comp_apply, Nat.add_assoc]
  have sumBound (k h : ℕ) (hh : h ≤ r + 1 + len) : orbitSum a b (start (f k) + h) ≤ cap * Y k := by
    refine ((windows.bounds ha hb (f k) h).2).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide : 0 < (3220 : ℕ)) hh))
  have upper (k h : ℕ) (hh : h ≤ len) : t k h + t k (h + 1) ≤ cap * Y k := by
    rw [sumEq]
    exact sumBound k _ (by omega)
  have low (k h : ℕ) : Y k ≤ 1610 * (t k h + t k (h + 1)) := by
    rw [sumEq]
    exact (windows.bounds ha hb (f k) (r + 1 + h)).1
  refine ⟨f, cut, grows, valid, ?_⟩
  intro i hi j hj markI markJ
  have pairSmooth (h : ℕ) (mark : Marked a b r start h) : ∀ᶠ k in atTop, Smooth (t k h + t k (h + 1)) := by
    obtain ⟨M, hM⟩ := mark.comp grows
    refine eventually_atTop.mpr ⟨M, fun k hk => ⟨?_, ?_⟩⟩
    · exact Nat.add_pos_left (positive_term a b _ ha hb) _
    · simpa only [sumEq, OrbitSmooth, Function.comp_apply] using hM k hk
  have size : ∀ᶠ k in atTop,
      t k i + t k (i + 1) ≤ Y k ^ 2 ∧ t k j + t k (j + 1) ≤ Y k ^ 2 := by
    filter_upwards [late.eventually_ge_atTop cap] with k big
    have capLe : cap * Y k ≤ Y k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ big
    exact ⟨(upper k i hi).trans capLe, (upper k j hj).trans capLe⟩
  apply eventually_atTop.mp
  apply eventually_align_tagged_of_logBands (band := (band : ℕ)) estimate Kpos Cpos t divisor cut i j Y late
    (fun k => positive k i hi) (fun k => positive k j hj) ((pairSmooth i markI).and (pairSmooth j markJ)) size
  · intro k h hh kept
    exact (split (N + k) h (hh.trans_le (max_le hi hj))).2 kept
  · intro k h _
    simpa only [divisor, t, windowDivisor, windowTerm, orbitSum, Function.comp_apply, Nat.add_assoc] using
      (divisor_and_update a b (start (f k) + (r + 1 + h)) ha hb)
  · intro k
    let H : ℚ := (cap : ℚ) * Y k
    let L : ℚ := (Y k : ℚ) / 1610
    have qp : (0 : ℚ) < Q k := by
      change (0 : ℚ) < (logBandCutoff degree (Real.log (Y k)) ((band : ℕ) + 1) : ℚ)
      exact_mod_cast logBandCutoff_pos degree ((band : ℕ) + 1) (Real.log (Y k))
    have XY : 0 < Y k := (Nat.zero_le _).trans_lt (high (N + k))
    have Yp : (0 : ℚ) < Y k := by exact_mod_cast XY
    have low' (h : ℕ) : L ≤ (t k h : ℚ) + (t k (h + 1) : ℚ) := by
      apply (div_le_iff₀ (by decide : (0 : ℚ) < 1610)).mpr
      rw [mul_comm]
      exact_mod_cast low k h
    refine ⟨H, L, by dsimp [H]; positivity, div_pos Yp (by norm_num), ?_, ?_, low' i, low' j, ?_, ?_⟩
    · dsimp [H, L, C]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ (by norm_num : (1610 : ℚ) ≠ 0)]
    · have anchor_ge : Q k ≤ orbitDivisor a b (start (f k) + r) := by
        by_contra! small
        have upperPow := Nat.pow_le_pow_left small.le (p + 1)
        exact ((anchorLarge (f k)).trans_le upperPow).not_gt (high (N + k))
      have init := (divisor_and_update a b (start (f k) + r) ha hb).2
      have initBound : Q k * t k 1 ≤ cap * Y k := calc
        _ ≤ orbitDivisor a b (start (f k) + r) * t k 1 := Nat.mul_le_mul_right _ anchor_ge
        _ = orbitSum a b (start (f k) + r) := by
          simpa only [t, windowTerm, Function.comp_apply, ← Nat.add_assoc] using init
        _ ≤ _ := sumBound k r (by omega)
      apply (le_div_iff₀ qp).mpr
      rw [mul_comm]
      dsimp only [H]
      exact_mod_cast initBound
    · intro h hh
      dsimp only [H]
      exact_mod_cast upper k h (hh.le.trans (max_le hi hj))
    · intro h hh dropped
      exact (split (N + k) h (hh.trans_le (max_le hi hj))).1 dropped

/-- A subsequent cut at the scale of the largest remaining divergent
divisor preserves the alignment and removes at least one more column. -/
theorem refinement_pass_of_logBands {K : ℝ} {degree : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K)
    (q values : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (old : ℕ → Bool) (mark : ℕ → Prop) (len : ℕ)
    {ε : ℚ} (εpos : 0 < ε) (lower : ∀ j ≤ len, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1))
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h))
    (oldZero : ∀ h, old h = true → d h = 0) (uncut : ∃ h < len, old h = false ∧ d h = 0)
    (smooth : ∀ j ≤ len, mark j → ∃ N, ∀ k ≥ N, Smooth (values k j))
    (previous : AlignedPrefix values q old mark len) :
    ∃ (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧
      (∀ h, old h = true → cut h = true) ∧ (∃ h < len, old h = false ∧ cut h = true) ∧
      (∀ h, cut h = true → d h = 0) ∧ AlignedPrefix (fun k => values (f k)) (fun k => q (f k)) cut mark len := by
  obtain ⟨Y, large, attained, maximum⟩ := remaining_maximum q d old len columns uncut
  obtain ⟨M, oldBound⟩ := old_prefix_bounded q d old len Y columns large maximum
  let oldQ := maskedDivisor q (fun _ => old)
  have fixed (h : ℕ) (nonzero : d h ≠ 0) : ∃ N, ∀ k ≥ N, oldQ k h = d h := by
    have kept : old h = false := by
      cases ho : old h
      · rfl
      · exact (nonzero (oldZero h ho)).elim
    rcases columns h with ⟨zero, _⟩ | ⟨_, N, hN⟩
    · exact (nonzero zero).elim
    · exact ⟨N, fun k hk => by simpa only [oldQ, maskedDivisor, kept, Bool.false_eq_true, if_false] using hN k hk⟩
  obtain ⟨band, g, extra, mono, validExtra, high, bands⟩ := logBand_prefix_plan oldQ Y d len degree 1
    (tendsto_of_escapes large) fixed
  have progress : ∃ h < len, old h = false ∧ extra h = true := by
    obtain ⟨h, hh, ⟨notOld, _⟩, maximumEq⟩ := attained (g 0)
    refine ⟨h, hh, notOld, ?_⟩
    cases he : extra h with
    | true => rfl
    | false =>
      have v : oldQ (g 0) h = Y (g 0) := by
        simpa only [oldQ, maskedDivisor, notOld, Bool.false_eq_true, if_false] using maximumEq.symm
      have low := (bands 0 h hh).2 he
      have hhigh : logBandCutoff degree (Real.log (Y (g 0))) ((band : ℕ) + 1) < Y (g 0) := by
        simpa only [pow_one] using high 0
      have below := (logBandCutoff_monotone degree (Real.log (Y (g 0))) (Nat.le_succ (band : ℕ))).trans_lt hhigh
      exact ((v ▸ low).not_gt below).elim
  let cut (h : ℕ) := old h || extra h
  have valid (h : ℕ) (drop : cut h = true) : d h = 0 := by
    rcases Bool.or_eq_true_iff.mp drop with oldDrop | extraDrop
    · exact oldZero h oldDrop
    · exact validExtra h extraDrop
  obtain ⟨N, newPos⟩ := logBand_word_positive (fun h => (columns h).comp mono) valid εpos lower
  obtain ⟨L, oldLower⟩ := sumCoefficient_eventually_lower_bound q d (fun _ => old) columns
    (fun _ h hc => oldZero h hc) (len + 1) εpos (fun h hh => lower h (by omega))
  let after := max N (max L M)
  let f (k : ℕ) := g (after + k)
  have grows : StrictMono f := fun _ _ order => mono (Nat.add_lt_add_left order after)
  have tail (k : ℕ) : after ≤ f k := (Nat.le_add_right ..).trans (index_le_of_strictMono mono (after + k))
  let divisor (k : ℕ) := oldQ (f k)
  let scale (k : ℕ) := Y (f k)
  have large' : Tendsto scale atTop atTop := by
    exact (tendsto_of_escapes large).comp grows.tendsto_atTop
  have newPos' (k h : ℕ) (hh : h ≤ len) : 0 < sumCoefficient (retainedPrefix (divisor k) extra h) := by
    change 0 < sumCoefficient (retainedPrefix (fun l => if old l then 0 else q (f k) l) extra h)
    rw [retainedPrefix_or]
    exact newPos (after + k) ((le_max_left ..).trans (Nat.le_add_right ..)) h hh
  obtain ⟨h, hh, notOld, newDrop⟩ := progress
  refine ⟨f, cut, grows, fun l hl => by simp [cut, hl],
    ⟨h, hh, notOld, by simp [cut, newDrop]⟩, valid, ?_⟩
  intro i hi j hj mi mj
  obtain ⟨SI, hSI⟩ := smooth i hi mi
  obtain ⟨SJ, hSJ⟩ := smooth j hj mj
  obtain ⟨A, hA⟩ := previous i hi j hj mi mj
  have smooth' : ∀ᶠ k in atTop, Smooth (values (f k) i) ∧ Smooth (values (f k) j) := by
    refine eventually_atTop.mpr ⟨max SI SJ, fun k hk => ?_⟩
    have hf := hk.trans (index_le_of_strictMono grows k)
    exact ⟨hSI _ ((le_max_left ..).trans hf), hSJ _ ((le_max_right ..).trans hf)⟩
  have previous' : ∀ᶠ k in atTop, (values (f k) i : ℚ) / (values (f k) j : ℚ) =
      sumCoefficient (prefixWord (divisor k) i) / sumCoefficient (prefixWord (divisor k) j) := by
    refine eventually_atTop.mpr ⟨A, fun k hk => ?_⟩
    exact hA (f k) (hk.trans (index_le_of_strictMono grows k))
  have oldLow (k l : ℕ) (hl : l ≤ len) : ε / 2 ≤ sumCoefficient (prefixWord (divisor k) l) :=
    oldLower (f k) (((le_max_left ..).trans (le_max_right ..)).trans (tail k)) l (Nat.lt_succ_of_le hl)
  have aligned := preserve_aligned_ratio_of_logBands (band := (band : ℕ)) estimate Kpos divisor extra i j scale
    (fun k => values (f k) i) (fun k => values (f k) j) large' (div_pos εpos (by norm_num))
    (fun k => newPos' k i hi) (fun k => newPos' k j hj) smooth' previous'
    (fun k => ⟨oldLow k i hi, oldLow k j hj⟩)
    (fun k l hl => oldBound (f k) (((le_max_right ..).trans (le_max_right ..)).trans (tail k)) l
      (hl.trans_le (max_le hi hj)))
    (fun k l hl kept => (bands (after + k) l (hl.trans_le (max_le hi hj))).2 kept)
    (fun k l hl drop => (bands (after + k) l (hl.trans_le (max_le hi hj))).1 drop)
  apply eventually_atTop.mp
  filter_upwards [aligned] with k hk
  simpa only [show divisor k = fun l => if old l then 0 else q (f k) l from rfl, retainedPrefix_or] using hk

/-- All divergent columns in a fixed prefix can be omitted in finitely
many separated cuts. -/
theorem exact_alignment_on_prefix_of_logBands {K : ℝ} {degree : ℕ}
    (estimate : GapEquality K degree) (Kpos : 0 < K)
    {a b r : ℕ} {start : ℕ → ℕ} (windows : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b)
    (anchor : PolynomiallyLarge (fun k => orbitDivisor a b (start k + r)) (fun k => height a b (start k)))
    (d : ℕ → ℕ) (columns : ∀ h, DivisorLimit (fun k => windowDivisor a b r start k h) (d h))
    (len : ℕ) {ε : ℚ} (εpos : 0 < ε)
    (lower : ∀ h ≤ len, ε ≤ comparisonTerm d h + comparisonTerm d (h + 1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ExactPrefixAlignment (fun k => windowSum a b r start (f k)) d (Marked a b r start) len := by
  let values := windowSum a b r start
  let divisor := windowDivisor a b r start
  let mark := Marked a b r start
  let Invariant (f : ℕ → ℕ) (cut : ℕ → Bool) :=
    AlignedPrefix (fun k => values (f k)) (fun k => divisor (f k)) cut mark len
  have base : ∃ f cut, StrictMono f ∧ (∀ h, cut h = true → d h = 0) ∧ Invariant f cut :=
    first_alignment_of_logBands estimate Kpos windows ha hb anchor d columns len εpos lower
  have advance (f : ℕ → ℕ) (cut : ℕ → Bool) (hf : StrictMono f)
      (valid : ∀ h, cut h = true → d h = 0) (aligned : Invariant f cut)
      (uncut : ∃ h < len, cut h = false ∧ d h = 0) :
      ∃ g next, StrictMono g ∧ (∀ h, next h = true → d h = 0) ∧
        (∀ h < len, cut h = true → next h = true) ∧
        (∃ h < len, cut h = false ∧ next h = true) ∧ Invariant (f ∘ g) next := by
    have smooth (h : ℕ) (_ : h ≤ len) (hm : mark h) : ∃ N, ∀ k ≥ N, Smooth (values (f k) h) := by
      obtain ⟨N, hN⟩ := Marked.comp hm hf
      exact ⟨N, fun k hk => ⟨Nat.add_pos_left (positive_term a b _ ha hb) _, hN k hk⟩⟩
    obtain ⟨g, next, hg, included, progress, newValid, newAlignment⟩ :=
      refinement_pass_of_logBands estimate Kpos (fun k => divisor (f k)) (fun k => values (f k)) d cut mark len
        εpos lower (fun h => (columns h).comp hf) valid uncut smooth aligned
    exact ⟨g, next, hg, newValid, fun h _ => included h, progress, newAlignment⟩
  obtain ⟨f, cut, hf, exactCuts, aligned⟩ := finish_finite_cut_refinement len d Invariant base advance
  exact ⟨f, hf, final_cut_gives_exact_ratios (fun k => values (f k)) (fun k => divisor (f k))
    d mark len cut (fun h => (columns h).comp hf) exactCuts aligned⟩

end A117339Windows

namespace A117339Conditional

open A117339Windows A117339Separation

/-- The exact target follows from the polynomial logarithm estimate via
separated prefix cuts, finite refinement, and diagonal selection. -/
theorem periodic_of_gap_equality {K : ℝ} {degree : ℕ} (Kpos : 0 < K)
    (estimate : GapEquality K degree) : type_of% @OMA.S_oeis_a117339.main := by
  exact periodic_of_exact_window_alignment
    (exact_alignment_on_diagonal_of_prefix (exact_alignment_on_prefix_of_logBands estimate Kpos))

end A117339Conditional

end

open OMA.S_oeis_a117339 A117339Bounded

theorem OMA.solution : OMA.R_oeis_a117339_R3_H2_R1.H2 := by
  have prefix_bound (f : ℕ → ℕ) (n : ℕ) : ∃ B, ∀ k ≤ n, f k ≤ B := by
    induction n with
    | zero => exact ⟨f 0, fun k h => by have he : k = 0 := Nat.eq_zero_of_le_zero h; simp [he]⟩
    | succ n ih =>
      obtain ⟨B, h⟩ := ih
      refine ⟨max B (f (n + 1)), fun k hk => ?_⟩
      by_cases hl : k ≤ n
      · exact (h _ hl).trans (le_max_left _ _)
      · have he : k = n + 1 := by omega
        simp [he]

  have bounded_terms (a b : ℕ) (h : EventuallyPeriodic a b) :
      ∃ B, ∀ i, term a b i ≤ B := by
    obtain ⟨s, d, hd, hp⟩ := h
    obtain ⟨B, hB⟩ := prefix_bound (term a b) (s + d)
    refine ⟨B, fun i => ?_⟩
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i ≤ s + d
      · exact hB i hi
      · have he : i - d + d = i := by omega
        rw [← he, hp (i - d) (by omega)]
        exact ih (i - d) (by omega)

  intro K degree Kpos estimate a b ha hb _
  have periodic := A117339Conditional.periodic_of_gap_equality Kpos estimate a b ha hb
  obtain ⟨B, hB⟩ := bounded_terms a b periodic
  exact ⟨B + B, fun i _ => Nat.add_le_add (hB i) (hB (i + 1))⟩
