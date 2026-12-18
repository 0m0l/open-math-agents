import OMAStatements.S_oeis_a093489

/-!
# Total signature symmetry along powers of two (OEIS A093489)

Credit: @science-prince. Problem by Amarnath Murthy, statement by @Dugongue.
The first reduction by @hafidh561 separates a finite initial segment. Here we
instead derive an exact recurrence valid on an infinite tail for every odd part.

Write n = 2^e d. If d < 5 * 3^(e+1), doubling induces a bijection between the
witnesses at n and the even witnesses at 2n. The key point is that unequal
2-adic orders force both summands to contain large odd prime powers. Their
combined size gives the strict threshold. Only odd offsets increase the count.
-/

namespace OMA.R_oeis_a093489_R2

open OMA.S_oeis_a093489

/-- Positivity and uniform growth on the initial segments of the rays.
For each odd d these require only finitely many exponents. -/
def H1 : Prop :=
  (∀ d e : ℕ, Odd d → (e = 0 ∨ 5 * 3 ^ e ≤ d) → 3 < 2 ^ e * d →
    OMA.S_oeis_a093489.a (2 ^ e * d) ≠ 0) ∧
  ∀ k : ℕ, ∃ D : ℕ, ∀ d e : ℕ, Odd d → D < d → (e = 0 ∨ 5 * 3 ^ e ≤ d) →
    k < OMA.S_oeis_a093489.a (2 ^ e * d)

/-- On each fixed ray, one new odd offset arbitrarily late. No bound on gaps. -/
def H2 : Prop :=
  ∀ d : ℕ, Odd d → ∀ E : ℕ, ∃ e : ℕ, E ≤ e ∧ ∃ r : ℕ, Odd r ∧ r < 2 ^ (e + 1) * d ∧
    OMA.S_oeis_a093489.sig (2 ^ (e + 1) * d - r) = OMA.S_oeis_a093489.sig (2 ^ (e + 1) * d + r)

theorem sig_mul {x y : ℕ} (h : x.Coprime y) : sig (x * y) = sig x + sig y := by
  unfold sig
  rw [h.primeFactors_mul, ← Finset.disjUnion_eq_union _ _ h.disjoint_primeFactors]
  change Multiset.map _ (x.primeFactors.val + y.primeFactors.val) = _
  rw [Multiset.map_add]
  exact congrArg₂ (· + ·)
    (Multiset.map_congr rfl fun _ hp => Nat.factorization_eq_of_coprime_left h
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
    (Multiset.map_congr rfl fun _ hp => Nat.factorization_eq_of_coprime_right h
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))

/-- Matching valuations allow us to cancel or insert a common factor two. -/
theorem double_same_order {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x.factorization 2 = y.factorization 2) :
    sig (2 * x) = sig (2 * y) ↔ sig x = sig y := by
  have split (z : ℕ) (hz : 0 < z) :
      sig z = sig (ordProj[2] z) + sig (ordCompl[2] z) ∧
      sig (2 * z) = sig (2 * ordProj[2] z) + sig (ordCompl[2] z) := by
    have hc := Nat.coprime_ordCompl Nat.prime_two hz.ne'
    have hp := hc.pow_left (z.factorization 2)
    constructor
    · rw [← sig_mul hp, Nat.ordProj_mul_ordCompl_eq_self]
    · rw [← sig_mul (hc.mul_left hp), mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
  have eq : ordProj[2] x = ordProj[2] y := congrArg (fun i : ℕ => 2 ^ i) h
  rw [(split x hx).2, (split y hy).2, (split x hx).1, (split y hy).1, eq,
    add_right_inj, add_right_inj]

/-- The other summand's positive 2-adic order must also occur here, at an odd prime. -/
theorem crossed_bound {x y i k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : sig x = sig y) (hne : x.factorization 2 ≠ y.factorization 2)
    (hi : i ≤ x.factorization 2) (hk : k ≤ y.factorization 2) (hk0 : 0 < k) :
    2 ^ i * 3 ^ k ≤ x := by
  have hmem : y.factorization 2 ∈ sig x := by
    rw [h]
    exact Multiset.mem_map_of_mem _ (show 2 ∈ y.primeFactors.val from
      Nat.prime_two.mem_primeFactors ((Nat.prime_two.dvd_iff_one_le_factorization hy.ne').mpr
        (by omega)) hy.ne')
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hmem
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdiff : 2 ≠ p := by rintro rfl; exact hne he
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have hdiv : 2 ^ i * p ^ k ∣ x :=
    ((Nat.coprime_primes Nat.prime_two hprime).mpr hdiff).pow i k |>.mul_dvd_of_dvd_of_dvd
      ((Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr hi)
      ((hprime.pow_dvd_iff_le_factorization hx.ne').mpr (by omega))
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp3 k)).trans (Nat.le_of_dvd hx hdiv)

/-- The two cross-divisibilities add to the sharp factor five. -/
theorem order_obstruction {x y j d : ℕ} (hx : 0 < x) (hy : 0 < y) (hj : 0 < j)
    (hs : x + y = 2 ^ j * d) (h : sig x = sig y)
    (hlt : x.factorization 2 < y.factorization 2) : 5 * 3 ^ j ≤ d := by
  have hlo : j ≤ x.factorization 2 := by
    by_contra! hbad
    have hd : 2 ^ (x.factorization 2 + 1) ∣ x + y := by
      rw [hs]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hbad) _
    have hdy := (Nat.prime_two.pow_dvd_iff_le_factorization hy.ne').mpr
      (show x.factorization 2 + 1 ≤ y.factorization 2 from hlt)
    exact Nat.pow_succ_factorization_not_dvd hx.ne' Nat.prime_two
      ((Nat.dvd_add_iff_left hdy).mpr hd)
  have hhi : j + 1 ≤ y.factorization 2 := by omega
  have a1 := crossed_bound hx hy h hlt.ne hlo hhi (by omega)
  have a2 := crossed_bound hy hx h.symm hlt.ne' hhi hlo hj
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ j) _ (by positivity)
  rw [← hs]
  calc
    _ = 2 ^ j * 3 ^ (j + 1) + 2 ^ (j + 1) * 3 ^ j := by ring
    _ ≤ _ := Nat.add_le_add a1 a2

theorem same_order {x y j d : ℕ} (hx : 0 < x) (hy : 0 < y) (hj : 0 < j)
    (hs : x + y = 2 ^ j * d) (hd : d < 5 * 3 ^ j) (h : sig x = sig y) :
    x.factorization 2 = y.factorization 2 := by
  exact le_antisymm (le_of_not_gt fun hl =>
    (not_le.mpr hd) (order_obstruction hy hx hj ((add_comm _ _).trans hs) h.symm hl))
    (le_of_not_gt fun hl => (not_le.mpr hd) (order_obstruction hx hy hj hs h hl))

theorem threshold_mono {d i j : ℕ} (h : d < 5 * 3 ^ i) (hle : i ≤ j) : d < 5 * 3 ^ j :=
  h.trans_le (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) hle))

theorem double_iff {x y j d : ℕ} (hx : 0 < x) (hy : 0 < y) (hj : 0 < j)
    (hs : x + y = 2 ^ j * d) (hd : d < 5 * 3 ^ j) :
    sig (2 * x) = sig (2 * y) ↔ sig x = sig y := by
  constructor
  · intro h
    have hs' : 2 * x + 2 * y = 2 ^ (j + 1) * d := by
      rw [← mul_add, hs, pow_succ', mul_assoc]
    have he := same_order (by omega) (by omega) (by omega) hs' (threshold_mono hd j.le_succ) h
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) hx.ne',
      Nat.factorization_mul (by decide : 2 ≠ 0) hy.ne', Finsupp.add_apply, Finsupp.add_apply] at he
    exact (double_same_order hx hy (Nat.add_left_cancel he)).mp h
  · intro h
    exact (double_same_order hx hy (same_order hx hy hj hs hd h)).mpr h

/-- At equality the split into two and three times 6^j is lost under doubling. -/
theorem boundary (j : ℕ) (hj : 0 < j) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 2 ^ j * (5 * 3 ^ j) ∧
      sig x = sig y ∧ sig (2 * x) ≠ sig (2 * y) := by
  have s (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      sig (2 ^ a * 3 ^ b) = ({a} : Multiset ℕ) + {b} := by
    rw [sig_mul ((show Nat.Coprime 2 3 by decide).pow a b)]
    unfold sig
    rw [Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
      Nat.primeFactors_prime_pow hb.ne' (by decide : Nat.Prime 3)]
    simp only [Finset.singleton_val, Multiset.map_singleton, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_pow_self (by decide : Nat.Prime 3)]
  refine ⟨2 ^ (j + 1) * 3 ^ j, 2 ^ j * 3 ^ (j + 1), by positivity, ?_, by ring, ?_, ?_⟩
  · rw [pow_succ 2, pow_succ 3]
    have : 0 < 2 ^ j * 3 ^ j := by positivity
    linarith only [this]
  · rw [s (j+1) j (by omega) hj, s j (j+1) hj (by omega), add_comm]
  · rw [← mul_assoc, ← mul_assoc 2 (2 ^ j), ← pow_succ', ← pow_succ' 2 j,
      s (j+2) j (by omega) hj, s (j+1) (j+1) (by omega) (by omega)]
    intro heq
    have hmem : j ∈ ({j + 1} : Multiset ℕ) + {j + 1} := by rw [← heq]; simp
    simp at hmem

/-- The exact increment is the number of odd offsets, with no error term. -/
theorem recurrence {d e : ℕ} (hd : d < 5 * 3 ^ (e + 1)) :
    a (2 ^ (e + 1) * d) = a (2 ^ e * d) +
    Set.ncard {r : ℕ | Odd r ∧ r < 2 ^ (e + 1) * d ∧
      sig (2 ^ (e + 1) * d - r) = sig (2 ^ (e + 1) * d + r)} := by
  rw [pow_succ' 2 e, mul_assoc]
  let n := 2 ^ e * d
  let W (m : ℕ) := {r : ℕ | 1 ≤ r ∧ r < m ∧ sig (m - r) = sig (m + r)}
  let U := {r : ℕ | Odd r ∧ r < 2 * n ∧ sig (2 * n - r) = sig (2 * n + r)}
  let f (r : ℕ) := 2 * r
  have hinj : Function.Injective f := by intro r s h; unfold f at h; omega
  have hw (m : ℕ) : (W m).Finite := (Set.finite_Iio m).subset fun _ h => h.2.1
  have hu : U.Finite := (Set.finite_Iio (2 * n)).subset fun _ h => h.2.1
  have he (r : ℕ) (hr : r < n) :
      sig (2 * n - 2 * r) = sig (2 * n + 2 * r) ↔ sig (n - r) = sig (n + r) := by
    rw [← Nat.mul_sub, ← Nat.mul_add]
    refine double_iff (x := n - r) (y := n + r) (j := e + 1) (d := d)
      (by omega) (by omega) (by omega) ?_ hd
    rw [pow_succ' 2 e, mul_assoc]
    change n - r + (n + r) = 2 * n
    omega
  have dis : Disjoint (f '' W n) U := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, _, rfl⟩ hr
    have hp : Odd (2 * r) := hr.1
    have := Nat.odd_iff.mp hp
    omega
  have eq : W (2 * n) = (f '' W n) ∪ U := by
    ext r
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases ho : Odd r
      · exact Or.inr ⟨ho, h2, h3⟩
      rw [Nat.odd_iff] at ho
      obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := ⟨r / 2, by omega⟩
      exact Or.inl ⟨s, ⟨by omega, by omega, (he s (by omega)).mp h3⟩, rfl⟩
    · rintro (⟨s, ⟨h1, h2, h3⟩, rfl⟩ | ⟨ho, h2, h3⟩)
      · change 1 ≤ 2 * s ∧ 2 * s < 2 * n ∧ _
        exact ⟨by omega, by omega, (he s h2).mpr h3⟩
      · have := Nat.odd_iff.mp ho
        exact ⟨by omega, h2, h3⟩
  change (W (2 * n)).ncard = (W n).ncard + U.ncard
  rw [eq, Set.ncard_union_eq dis ((hw n).image f) hu, Set.ncard_image_of_injective _ hinj]

theorem jump {d e : ℕ} (hd : d < 5 * 3 ^ (e + 1)) :
    a (2 ^ e * d) < a (2 ^ (e + 1) * d) ↔
      ∃ r : ℕ, Odd r ∧ r < 2 ^ (e + 1) * d ∧
      sig (2 ^ (e + 1) * d - r) = sig (2 ^ (e + 1) * d + r) := by
  rw [recurrence hd, Nat.lt_add_right_iff_pos]
  have hf : {r : ℕ | Odd r ∧ r < 2 ^ (e + 1) * d ∧
      sig (2 ^ (e + 1) * d - r) = sig (2 ^ (e + 1) * d + r)}.Finite :=
    (Set.finite_Iio (2 ^ (e + 1) * d)).subset fun _ hr => hr.2.1
  exact Set.ncard_pos hf

theorem ray_mono {d i j : ℕ} (hd : d < 5 * 3 ^ (i + 1)) (hij : i ≤ j) :
    a (2 ^ i * d) ≤ a (2 ^ j * d) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have h : d < 5 * 3 ^ (j + 1) := threshold_mono hd (by omega)
    rw [recurrence h]
    exact ih.trans (Nat.le_add_right _ _)

/-- Positive base cases at the first doubling past 3. -/
theorem small {n : ℕ} (hn : n = 4 ∨ n = 6) : a n ≠ 0 := by
  have hp {p : ℕ} (h : p.Prime) : sig p = ({1} : Multiset ℕ) := by
    unfold sig
    rw [h.primeFactors, h.factorization]
    simp
  have h1 : (n - 1).Prime := by rcases hn with rfl | rfl <;> decide
  have h2 : (n + 1).Prime := by rcases hn with rfl | rfl <;> decide
  unfold a
  apply Nat.ne_of_gt
  have hf : {r : ℕ | 1 ≤ r ∧ r < n ∧ sig (n - r) = sig (n + r)}.Finite :=
    (Set.finite_Iio n).subset fun _ h => h.2.1
  apply (Set.ncard_pos hf).mpr
  exact ⟨1, le_rfl, by omega, (hp h1).trans (hp h2).symm⟩

theorem positive (h : H1) {d : ℕ} (hd : Odd d) (e : ℕ) (he : 3 < 2 ^ e * d) :
    a (2 ^ e * d) ≠ 0 := by
  induction e with
  | zero => exact h.1 d 0 hd (Or.inl rfl) he
  | succ e ih =>
    by_cases hs : d < 5 * 3 ^ (e + 1)
    · by_cases hl : 3 < 2 ^ e * d
      · exact Nat.ne_of_gt ((Nat.pos_of_ne_zero (ih hl)).trans_le (ray_mono hs e.le_succ))
      · apply small
        rw [pow_succ', mul_assoc] at he ⊢
        omega
    · exact h.1 d (e + 1) hd (Or.inr (by omega)) he

/-- Propagate a uniform entry bound via the recurrence. -/
theorem uniform_entry (h : H1) (k : ℕ) :
    ∃ D : ℕ, ∀ d : ℕ, Odd d → D < d → ∀ e : ℕ, k < a (2 ^ e * d) := by
  obtain ⟨D, hD⟩ := h.2 k
  refine ⟨D, fun d hd hlt e => ?_⟩
  induction e with
  | zero => exact hD d 0 hd hlt (Or.inl rfl)
  | succ e ih =>
    by_cases hs : d < 5 * 3 ^ (e + 1)
    · exact ih.trans_le (ray_mono hs e.le_succ)
    · exact hD d (e + 1) hd hlt (Or.inr (by omega))

theorem ray_growth (h : H2) {d : ℕ} (hd : Odd d) (k : ℕ) :
    ∃ E : ℕ, d < 5 * 3 ^ (E + 1) ∧ k ≤ a (2 ^ E * d) := by
  induction k with
  | zero =>
    have hpow : d < 3 ^ d := Nat.lt_pow_self (by decide)
    exact ⟨d, threshold_mono (show d < 5 * 3 ^ d by omega) (by omega), Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨i, hi, hk⟩ := ih
    obtain ⟨j, hij, hj⟩ := h d hd i
    have hj' : d < 5 * 3 ^ (j + 1) := threshold_mono hi (by omega)
    exact ⟨j + 1, threshold_mono hj' (by omega),
      (hk.trans (ray_mono hi hij)).trans_lt ((jump hj').mpr hj)⟩

/-- Finite fibers on each fixed ray follow from arbitrarily late odd offsets. -/
theorem ray_finite (h : H2) (k d : ℕ) :
    {n : ℕ | Odd d ∧ ∃ e : ℕ, n = 2 ^ e * d ∧ a n = k}.Finite := by
  by_cases hd : Odd d
  · obtain ⟨E, he, hk⟩ := ray_growth h hd (k + 1)
    apply (Set.finite_le_nat (2 ^ E * d)).subset
    rintro n ⟨_, e, rfl, hval⟩
    by_cases hle : e ≤ E
    · exact Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) hle)
    · have := hk.trans (ray_mono he (le_of_not_ge hle))
      omega
  · simp [hd]

/-- Each initial segment is automatically controlled if all fibers are finite. -/
theorem entry_necessary (pos : ∀ n : ℕ, 3 < n → a n ≠ 0)
    (fin : ∀ k : ℕ, {n : ℕ | a n = k}.Finite) : H1 := by
  refine ⟨fun d e _ _ => pos _, fun k => ?_⟩
  have hf : (⋃ i ∈ Set.Iic k, {n : ℕ | a n = i}).Finite :=
    (Set.finite_Iic k).biUnion (fun i _ => fin i)
  obtain ⟨D, hD⟩ := hf.bddAbove
  refine ⟨D, fun d e _ hlt _ => ?_⟩
  by_contra! hk
  have hb : 2 ^ e * d ≤ D := hD (Set.mem_biUnion
    (show a (2 ^ e * d) ∈ Set.Iic k from hk) rfl)
  exact (not_le.mpr hlt) ((Nat.le_mul_of_pos_left d (by positivity)).trans hb)

/-- If an odd part stops gaining odd offsets, the recurrence makes the count
constant on an infinite tail, contradicting the finite-fiber condition. -/
theorem jumps_necessary (fin : ∀ k : ℕ, {n : ℕ | a n = k}.Finite) : H2 := by
  intro d hd E
  have dp : 0 < d := by have := Nat.odd_iff.mp hd; omega
  let i := E + d
  have hpow : d < 3 ^ d := Nat.lt_pow_self (by decide)
  have hi : d < 5 * 3 ^ (i + 1) :=
    threshold_mono (show d < 5 * 3 ^ d by omega) (by unfold i; omega)
  by_contra h
  have const (j : ℕ) (hj : i ≤ j) : a (2 ^ j * d) = a (2 ^ i * d) := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hsize : d < 5 * 3 ^ (j + 1) := threshold_mono hi (by omega)
      have hle : a (2 ^ (j + 1) * d) ≤ a (2 ^ j * d) := by
        by_contra! hlt
        exact h ⟨j, (Nat.le_add_right E d).trans hj, (jump hsize).mp hlt⟩
      exact (le_antisymm hle (ray_mono hsize j.le_succ)).trans ih
  obtain ⟨B, hB⟩ := (fin (a (2 ^ i * d))).bddAbove
  have hu : 2 ^ (i + B) * d ≤ B := hB (const (i + B) (Nat.le_add_right _ _))
  have hl : i + B < 2 ^ (i + B) := Nat.lt_pow_self (by decide)
  have := hl.trans_le ((Nat.le_mul_of_pos_right _ dp).trans hu)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093489.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨e, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    exact positive h1 hd e hn
  · intro k
    obtain ⟨D, hD⟩ := uniform_entry h1 k
    have hf : (⋃ d ∈ Set.Iic D, {n : ℕ | Odd d ∧ ∃ e : ℕ, n = 2 ^ e * d ∧ a n = k}).Finite :=
      (Set.finite_Iic D).biUnion fun d _ => ray_finite h2 k d
    apply (hf.insert 0).subset
    intro n hn
    change a n = k at hn
    by_cases hz : n = 0
    · exact Or.inl hz
    obtain ⟨e, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hz
    have hle : d ≤ D := by
      by_contra! hlt
      have := hD d hd hlt e
      omega
    exact Or.inr (Set.mem_biUnion (show d ∈ Set.Iic D from hle) ⟨hd, e, rfl, hn⟩)

end OMA.R_oeis_a093489_R2
