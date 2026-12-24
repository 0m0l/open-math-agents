import OMAStatements.S_integral_abundancy_quotient_consecutive_integers

-- Credit: @a458312

/-!
For shift one the first number must be multiperfect. Write s/d for the
next abundancy in lowest terms. Its numerator divides the first multiplier,
and d divides the next number. The divisor sum of d is strictly smaller
than s: scaling the divisors of d misses at least the divisor one.
Compare Fatehizadeh and Luca, Proposition 3.1 and Conjecture 5.5,
https://arxiv.org/abs/2609.04980.
-/

namespace OMA.R_integral_abundancy_quotient_consecutive_integers_R1
open ArithmeticFunction Finset OMA.S_integral_abundancy_quotient_consecutive_integers
open scoped sigma

/-- Two consecutive integers cannot both be perfect. -/
def H1 : Prop :=
  ∀ v : ℕ, 2 ≤ v → σ 1 v = 2*v → σ 1 (v+1) ≠ 2*(v+1)

/-- Multiperfect numbers of multiplier at least three with small prime support. -/
def H2 : Prop :=
  ∀ v r : ℕ, 2 ≤ v → 3 ≤ r → v.primeFactors.card ≤ 3 →
    σ 1 v = r*v → r = 3 ∧ (v = 120 ∨ v = 672)

/-- Consecutive multiperfect numbers in which the right multiplier divides
the left one. Only the larger prime supports and restricted residues remain. -/
def H3 : Prop :=
  ∀ v r s : ℕ, 2 ≤ v → 3 ≤ r → 4 ≤ v.primeFactors.card →
    σ 1 v = r*v → (3 ∣ v+1 → 3 ∣ r) → (4 ∣ v+1 → 4 ∣ r) →
    (Odd v → 3 ∣ r ∨ 4 ∣ r) → 2 ≤ s → s ∣ r → σ 1 (v+1) ≠ s*(v+1)

/-- Nonintegral right abundancy. After cancellation v+1 = d*m with d,m > 1
and the numerator s exceeds the sum of all divisors of d. -/
def H4 : Prop :=
  ∀ v r s d m : ℕ, 2 ≤ v → 4 ≤ r → 4 ≤ v.primeFactors.card →
    σ 1 v = r*v → (3 ∣ v+1 → 3 ∣ r) → (4 ∣ v+1 → 4 ∣ r) →
    (Odd v → 3 ∣ r ∨ 4 ∣ r) → 2 ≤ d → 2 ≤ m → v+1 = d*m →
    s.Coprime d → s ∣ r → σ 1 d < s → σ 1 (v+1) ≠ s*m

lemma strict_sigma {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have pos : 0 < ∑ i ∈ n.properDivisors, i :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩, by decide⟩
  omega

lemma upper_sigma (n : ℕ) : σ 1 n ≤ n*n := by
  rw [sigma_one_apply]
  calc
    _ ≤ ∑ _ ∈ n.divisors, n := sum_le_sum fun _ h => Nat.divisor_le h
    _ = n.divisors.card * n := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

lemma scaled {m d : ℕ} (hm : 1 < m) (hd : 0 < d) :
    σ 1 d * m < σ 1 (d*m) := by
  let S := d.divisors.image (fun i => i*m)
  have miss : 1 ∉ S := by
    intro h
    obtain ⟨i, _, e⟩ := mem_image.mp h
    exact hm.not_ge (Nat.le_of_dvd (by decide : 0 < 1) ⟨i, by rw [mul_comm]; exact e.symm⟩)
  have sub : insert 1 S ⊆ (d*m).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
    rcases mem_insert.mp hx with rfl|hs
    · exact one_dvd _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hi) dvd_rfl
  have c := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert miss] at c
  have inj : Set.InjOn (fun i : ℕ => i*m) (d.divisors : Set ℕ) :=
    fun _ _ _ _ h => Nat.mul_right_cancel (by omega) h
  unfold S at c
  rw [sum_image inj, ← sum_mul, ← sigma_one_apply, ← sigma_one_apply] at c
  omega

lemma arithmetic {v k : ℕ} (hv : 2 ≤ v) (eq : I v / I (v+1) = (k : ℚ)) :
    σ 1 v * (v+1) = k * v * σ 1 (v+1) := by
  have pv : 0 < v := by omega
  have ps := sigma_pos 1 (v+1) (by omega)
  unfold I at eq
  field_simp at eq
  rw [mul_assoc k, mul_comm k]
  exact_mod_cast eq

lemma normalize {v k : ℕ} (hv : 2 ≤ v) (hk : 0 < k) (eq : I v / I (v+1) = (k : ℚ)) :
    ∃ r s d m : ℕ, 2 ≤ r ∧ σ 1 v = r*v ∧ s ∣ r ∧ s.Coprime d ∧
      0 < d ∧ 2 ≤ m ∧ v+1 = d*m ∧ σ 1 d < s ∧ σ 1 (v+1) = s*m ∧
      r * (v+1) = k * σ 1 (v+1) := by
  have cross := arithmetic hv eq
  have cop : v.Coprime (v+1) := Nat.coprime_self_add_right.mpr (by simp)
  have dv : v ∣ σ 1 v := cop.dvd_of_dvd_mul_right
    (by rw [cross]; exact dvd_mul_of_dvd_left (dvd_mul_left v k) _)
  obtain ⟨r, hr⟩ := dv
  rw [mul_comm] at hr
  have lo : 2 ≤ r := by
    have le := strict_sigma (n := v) (by omega)
    rw [hr] at le
    by_contra! h
    exact le.not_ge (by simpa using Nat.mul_le_mul_right v (show r ≤ 1 by omega))
  have hi : r ≤ v := by
    have z := upper_sigma v
    rw [hr] at z
    exact le_of_mul_le_mul_right z (by omega : 0 < v)
  have rel : r * (v+1) = k * σ 1 (v+1) := by
    apply Nat.mul_left_cancel (show 0 < v by omega)
    rw [hr] at cross
    convert cross using 1 <;> ring
  let g := Nat.gcd r k
  let s := r/g
  let d := k/g
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have eg : s*g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ek : d*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have cd : s.Coprime d := Nat.coprime_div_gcd_div_gcd gpos
  have sd : s ∣ r := ⟨g, eg.symm⟩
  have dp : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at ek; omega
  have sp : 0 < s := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at eg; omega
  have small : s ≤ v := (Nat.le_of_dvd (by omega : 0 < r) sd).trans hi
  have rt : s * (v+1) = d * σ 1 (v+1) := by
    apply Nat.mul_right_cancel gpos
    rw [mul_right_comm _ _ g, eg, mul_right_comm d _ g, ek, rel]
  obtain ⟨m, hm⟩ := cd.symm.dvd_of_dvd_mul_left (show d ∣ s*(v+1) from ⟨_, rt⟩)
  have second : σ 1 (v+1) = s*m := by
    apply Nat.mul_left_cancel dp
    rw [← rt, hm]
    ring
  have m2 : 2 ≤ m := by
    have h := strict_sigma (n := v+1) (by omega)
    rw [second] at h
    by_contra! bad
    have h1 := Nat.mul_le_mul_left s (show m ≤ 1 by omega)
    omega
  have cap := scaled m2 dp
  rw [← hm, second] at cap
  exact ⟨r, s, d, m, lo, hr, sd, cd, dp, m2, hm, lt_of_mul_lt_mul_right cap (Nat.zero_le _),
    second, rel⟩

lemma pair_divisors {n q : ℕ} (hn : 0 < n)
    (test : ∀ a b : ℕ, a*b = n → q ∣ a+b ∧ a ≠ b) : q ∣ σ 1 n := by
  let f (d : ℕ) := if d < n/d then d else 0
  let g (d : ℕ) := if d < n/d then n/d else 0
  have reindex : σ 1 n = (∑ d ∈ n.divisors, f d) + ∑ d ∈ n.divisors, g d := by
    rw [sigma_one_apply, ← Nat.sum_div_divisors n g, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have dv := Nat.dvd_of_mem_divisors hd
    have ne := (test d (n/d) (Nat.mul_div_cancel' dv)).2
    unfold f g
    rw [Nat.div_div_self dv hn.ne']
    split_ifs <;> omega
  rw [reindex, ← sum_add_distrib]
  apply Finset.dvd_sum
  intro d hd
  have dv := Nat.dvd_of_mem_divisors hd
  unfold f g
  split_ifs
  · exact (test _ _ (Nat.mul_div_cancel' dv)).1
  · simp

lemma three {n : ℕ} (hn : 0 < n) (h : 3 ∣ n+1) : 3 ∣ σ 1 n := by
  apply pair_divisors hn
  intro a b eq
  have e : (a%3)*(b%3)%3 = 2 := by rw [← Nat.mul_mod, eq]; omega
  have test : ∀ x y : Fin 3, x.val*y.val%3 = 2 → (x.val+y.val)%3 = 0 ∧ x.val ≠ y.val := by decide
  have w := test ⟨a%3, by omega⟩ ⟨b%3, by omega⟩ e
  change (a%3+b%3)%3 = 0 ∧ a%3 ≠ b%3 at w
  rw [← Nat.add_mod] at w
  omega

lemma four {n : ℕ} (hn : 0 < n) (h : 4 ∣ n+1) : 4 ∣ σ 1 n := by
  apply pair_divisors hn
  intro a b eq
  have e : (a%4)*(b%4)%4 = 3 := by rw [← Nat.mul_mod, eq]; omega
  have test : ∀ x y : Fin 4, x.val*y.val%4 = 3 → (x.val+y.val)%4 = 0 ∧ x.val ≠ y.val := by decide
  have w := test ⟨a%4, by omega⟩ ⟨b%4, by omega⟩ e
  change (a%4+b%4)%4 = 0 ∧ a%4 ≠ b%4 at w
  rw [← Nat.add_mod] at w
  omega

lemma restrictions {v r k : ℕ} (hv : 2 ≤ v) (hv' : σ 1 v = r*v)
    (eq : r * (v+1) = k * σ 1 (v+1)) :
    (3 ∣ v+1 → 3 ∣ r) ∧ (4 ∣ v+1 → 4 ∣ r) ∧ (Odd v → 3 ∣ r ∨ 4 ∣ r) := by
  have cop : (v+1).Coprime v := Nat.coprime_self_add_left.mpr (by simp)
  have f3 : 3 ∣ v+1 → 3 ∣ r := by
    intro h
    exact (cop.of_dvd_left h).dvd_of_dvd_mul_right (hv' ▸ three (by omega) h)
  have f4 : 4 ∣ v+1 → 4 ∣ r := by
    intro h
    exact (cop.of_dvd_left h).dvd_of_dvd_mul_right (hv' ▸ four (by omega) h)
  refine ⟨f3, f4, ?_⟩
  intro odd
  by_cases h : 4 ∣ v+1
  · exact .inr (f4 h)
  left
  obtain ⟨m, hm, e⟩ : ∃ m : ℕ, ¬ 2 ∣ m ∧ v+1 = 2*m := by
    rw [Nat.odd_iff] at odd
    exact ⟨(v+1)/2, by omega, by omega⟩
  have t : 3 ∣ σ 1 (v+1) := by
    rw [e, isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr hm),
      show σ 1 2 = 3 by decide +kernel]
    exact dvd_mul_right _ _
  have u : 3 ∣ r*(v+1) := by rw [eq]; exact dvd_mul_of_dvd_right t _
  exact ((show Nat.Prime 3 by decide).dvd_mul.mp u).elim id f3

lemma two_exceptions {v s : ℕ} (h : v = 120 ∨ v = 672)
    (lo : 2 ≤ s) (hi : s ≤ 3) : σ 1 (v+1) ≠ s*(v+1) := by
  rcases h with rfl | rfl <;> interval_cases s <;> decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_integral_abundancy_quotient_consecutive_integers.main := by
  rintro perfect few integral proper v hv ⟨k, hk, eq⟩
  obtain ⟨r,s,d,m,lo,first,sd,cd,dp,m2,hm,cap,second,rel⟩ := normalize hv hk eq
  have sp : 0 < s := (Nat.zero_le _).trans_lt cap
  have upper : s ≤ r := Nat.le_of_dvd (by omega) sd
  obtain ⟨div3, div4, odd⟩ := restrictions hv first rel
  by_cases den : d = 1
  · subst d
    rw [sigma_one_apply, Nat.divisors_one, sum_singleton] at cap
    rw [one_mul] at hm
    rw [← hm] at second
    by_cases small : r = 2
    · subst r
      exact perfect v hv first ((show s = 2 by omega) ▸ second)
    by_cases count : v.primeFactors.card ≤ 3
    · obtain ⟨rfl,h⟩ := few v r hv (by omega) count first
      exact two_exceptions h cap upper second
    exact integral v r s hv (by omega) (by omega) first div3 div4 odd cap sd second
  · have gt := strict_sigma (n := d) (by omega)
    have many : 4 ≤ v.primeFactors.card := by
      by_contra! h
      have h3 := (few v r hv (by omega) (by omega) first).1
      omega
    exact proper v r s d m hv (by omega) many first div3 div4 odd (by omega) m2 hm cd sd cap second

end OMA.R_integral_abundancy_quotient_consecutive_integers_R1
