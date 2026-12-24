import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H2_R1

/-!
## A uniform finite-tail estimate for the smooth-number lcm sequence

For the cutoff A = a(i), split each smooth x as y*z with y ≤ A smooth and
either z = 1 or A*z ≤ B*x, where B bounds the primes. This controls the growth in the
number of terms in terms of the growth in their size. Two different prime
powers then give a quadratic lower bound on the relative growth of the lcm.
-/

open Finset Erdos269

namespace SmoothTail269

variable {P : Finset ℕ}

lemma smoothPow {p : ℕ} (hp : p.Prime) (h : p ∈ P) (n : ℕ) :
    HasPrimeFactorsIn P (p ^ n) := by
  refine ⟨pow_pos hp.pos _, fun r hr hd => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)]

lemma splitAt {A B : ℕ} (ha : 0 < A)
    (bound : ∀ p ∈ P, p ≤ B) (x : ℕ) (hx : HasPrimeFactorsIn P x) (h : A < x) :
    ∃ y z : ℕ, HasPrimeFactorsIn P y ∧ y ≤ A ∧ y * z = x ∧ A * z ≤ B * x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    have e := Nat.div_mul_cancel hpx
    have hd : HasPrimeFactorsIn P (x / p) :=
      ⟨Nat.div_pos (Nat.le_of_dvd hx.1 hpx) hp.pos,
        fun r hr hrx => hx.2 r hr (hrx.trans (Nat.div_dvd_of_dvd hpx))⟩
    by_cases ht : x / p ≤ A
    · refine ⟨x / p, p, hd, ht, e, ?_⟩
      rw [mul_comm B]
      exact Nat.mul_le_mul (by omega) (bound p (hx.2 p hp hpx))
    obtain ⟨y, z, hy, hya, ey, hz⟩ :=
      ih (x / p) (Nat.div_lt_self hx.1 hp.one_lt) hd (by omega)
    refine ⟨y, z * p, hy, hya, ?_, ?_⟩
    · rw [← mul_assoc, ey, e]
    · rw [← mul_assoc]
      exact (Nat.mul_le_mul_right p hz).trans_eq (by rw [mul_assoc, e])

lemma countBound (mono : StrictMono (a P)) (mem : ∀ n, HasPrimeFactorsIn P (a P n))
    {B : ℕ} (hb : 1 < B) (bound : ∀ p ∈ P, p ≤ B)
    (i j T : ℕ) (ht : 0 < T) (hlt : a P j < T * a P i) :
    j + 1 ≤ (i + 1) * (B * T) := by
  classical
  let s := range (i + 1) ×ˢ range (B * T)
  have sub : (range (j + 1)).image (a P) ⊆ s.image (fun v => a P v.1 * v.2) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    have hk' : a P k < T * a P i :=
      (mono.monotone (Nat.le_of_lt_succ (mem_range.mp hk))).trans_lt hlt
    obtain ⟨y, z, hy, hya, ey, hz⟩ :
        ∃ y z, HasPrimeFactorsIn P y ∧ y ≤ a P i ∧ y * z = a P k ∧ z < B * T := by
      by_cases hl : a P k ≤ a P i
      · exact ⟨a P k, 1, mem k, hl, mul_one _, hb.trans_le (Nat.le_mul_of_pos_right _ ht)⟩
      obtain ⟨y, z, hy, hl, ey, hz⟩ := splitAt (mem i).1 bound _ (mem k) (by omega)
      refine ⟨y, z, hy, hl, ey, ?_⟩
      apply Nat.lt_of_mul_lt_mul_left (a := a P i)
      calc
          a P i * z ≤ B * a P k := hz
          _ < B * (T * a P i) := Nat.mul_lt_mul_of_pos_left hk' (by omega)
          _ = a P i * (B * T) := by ring
    have hn : a P (Nat.count (HasPrimeFactorsIn P) y) = y := Nat.nth_count hy
    refine mem_image.mpr ⟨(Nat.count (HasPrimeFactorsIn P) y, z), mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (mono.le_iff_le.mp (hn.trans_le hya))),
       mem_range.mpr hz⟩, ?_⟩
    simp only [hn, ey]
  have hc := (card_le_card sub).trans card_image_le
  simpa only [s, card_image_of_injective _ mono.injective, card_product, card_range] using hc

lemma liftPower (mono : StrictMono (a P)) (mem : ∀ n, HasPrimeFactorsIn P (a P n))
    (i j u : ℕ) (hu : HasPrimeFactorsIn P u) (h : u * a P i ≤ a P j) :
    partialLcm P i * u ∣ partialLcm P (j + 1) := by
  classical
  have incl {x : ℕ} (hx : HasPrimeFactorsIn P x) (le : x ≤ a P j) :
      x ∣ partialLcm P (j + 1) := by
    have hn : a P (Nat.count (HasPrimeFactorsIn P) x) = x := Nat.nth_count hx
    have hk := Nat.lt_succ_of_le (mono.le_iff_le.mp (hn.trans_le le))
    rw [← hn]
    exact dvd_lcm (mem_range.mpr hk)
  have hd := incl hu ((Nat.le_mul_of_pos_right _ (mem i).1).trans h)
  rw [mul_comm, ← Nat.dvd_div_iff_mul_dvd hd]
  refine lcm_dvd fun k hk => (Nat.dvd_div_iff_mul_dvd hd).mpr ?_
  apply incl
  · refine ⟨Nat.mul_pos hu.1 (mem k).1, fun r hr hrx => ?_⟩
    exact (hr.dvd_mul.mp hrx).elim (hu.2 r hr) ((mem k).2 r hr)
  · exact (Nat.mul_le_mul_left _ (mono.monotone (mem_range.mp hk).le)).trans h

lemma primeBound (mono : StrictMono (a P)) (mem : ∀ n, HasPrimeFactorsIn P (a P n))
    {B : ℕ} (hb : 1 < B) (bound : ∀ p ∈ P, p ≤ B)
    {p : ℕ} (hp : p.Prime) (hpm : p ∈ P) (i j : ℕ) (hij : i ≤ j) :
    ∃ e : ℕ, partialLcm P i * p ^ e ∣ partialLcm P (j + 1) ∧
      j + 1 ≤ (i + 1) * (B * (p ^ e * p)) := by
  let r := a P j / a P i
  have hr : 0 < r := Nat.div_pos (mono.monotone hij) (mem i).1
  refine ⟨Nat.log p r, liftPower mono mem i j _ (smoothPow hp hpm _) ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le (mem i).1).mp (Nat.pow_log_le_self _ hr.ne')
  · apply countBound mono mem hb bound i j _ (by have := hp.pos; positivity)
    apply (Nat.div_lt_iff_lt_mul (mem i).1).mp
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hp.one_lt r

lemma growth (pr : ∀ p ∈ P, Nat.Prime p) (hc : 3 ≤ P.card) :
    (∀ i, 0 < partialLcm P i) ∧
    ∃ K : ℕ, ∀ i j : ℕ, i ≤ j →
      partialLcm P i * (j + 1)^2 ≤ K * (i + 1)^2 * partialLcm P (j + 1) := by
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  have inf : (Set.ofPred (HasPrimeFactorsIn P)).Infinite := by
    refine (Set.infinite_range_of_injective (pow_right_strictMono₀ (pr p hp).one_lt).injective).mono ?_
    rintro _ ⟨n, rfl⟩
    exact smoothPow (pr p hp) hp n
  have mono : StrictMono (a P) := Nat.nth_strictMono inf
  have mem : ∀ i, HasPrimeFactorsIn P (a P i) := Nat.nth_mem_of_infinite inf
  have pos : ∀ i, 0 < partialLcm P i := fun i =>
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun k _ => (mem k).1.ne'))
  let B := P.max' ⟨p, hp⟩
  have bd : ∀ r ∈ P, r ≤ B := fun r hr => le_max' P r hr
  have hb := (pr p hp).one_lt.trans_le (bd p hp)
  refine ⟨pos, B^2 * p * q, ?_⟩
  intro i j hij
  obtain ⟨e, de, le⟩ := primeBound mono mem hb bd (pr p hp) hp i j hij
  obtain ⟨f, df, lf⟩ := primeBound mono mem hb bd (pr q hq) hq i j hij
  have dd : partialLcm P i ∣ partialLcm P (j + 1) := (dvd_mul_right _ _).trans de
  have prod : partialLcm P i * (p^e * q^f) ∣ partialLcm P (j + 1) := by
    rw [← Nat.dvd_div_iff_mul_dvd dd]
    exact ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr hne).pow e f
      |>.mul_dvd_of_dvd_of_dvd ((Nat.dvd_div_iff_mul_dvd dd).mpr de)
          ((Nat.dvd_div_iff_mul_dvd dd).mpr df)
  rw [sq (j + 1)]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul le lf)).trans ?_
  calc
    _ = B^2 * p * q * (i + 1)^2 * (partialLcm P i * (p^e * q^f)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (pos _) prod)

lemma tail (D : ℕ → ℕ) (pos : ∀ i, 0 < D i)
    (K : ℕ) (hK : ∀ i j : ℕ, i ≤ j → D i * (j + 1)^2 ≤ K * (i + 1)^2 * D (j + 1))
    (i m : ℕ) (him : i ≤ m) :
    (D i : ℝ) * ((∑ j ∈ range m, 1 / (D j : ℝ)) - ∑ j ∈ range i, 1 / (D j : ℝ)) ≤
      ((2 * K + 1 : ℕ) : ℝ) * ((i : ℝ) + 1) := by
  rcases him.eq_or_lt with rfl | him
  · simp only [sub_self, mul_zero]
    positivity
  let A : ℝ := 2 * K * ((i : ℝ) + 1)^2
  have step (n : ℕ) (hn : i + 1 ≤ n) :
      (D i : ℝ) * (1 / (D n : ℝ)) + A / (n + 1 : ℝ) ≤ A / n := by
    have h : (D i : ℝ) * (n : ℝ)^2 ≤ K * ((i : ℝ) + 1)^2 * D n := by
      have ht := hK i (n - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at ht
      exact_mod_cast ht
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : (0 : ℝ) < n := by linarith
    have hd : (0 : ℝ) < D n := by exact_mod_cast pos n
    have haux : (D i : ℝ) * n * ((n : ℝ) + 1) ≤ A * D n := by
      calc
        _ ≤ (D i : ℝ) * n * (2 * (n : ℝ)) := by gcongr; linarith
        _ = 2 * ((D i : ℝ) * (n : ℝ)^2) := by ring
        _ ≤ 2 * (K * ((i : ℝ) + 1)^2 * D n) := by gcongr
        _ = _ := by unfold A; ring
    rw [← le_sub_iff_add_le, show A / (n : ℝ) - A / (n + 1 : ℝ) =
      A / ((n : ℝ) * (n + 1 : ℝ)) by field_simp; ring, mul_one_div]
    exact (div_le_div_iff₀ hd (by positivity)).mpr (by rw [← mul_assoc]; exact haux)
  have tel : ∀ t : ℕ, i + 1 ≤ t →
      (D i : ℝ) * ((∑ j ∈ range t, 1 / (D j : ℝ)) - ∑ j ∈ range i, 1 / (D j : ℝ)) +
        A / t ≤ 1 + A / ((i : ℝ) + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hd : (D i : ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
      rw [sum_range_succ, add_sub_cancel_left, mul_one_div, div_self hd, Nat.cast_add, Nat.cast_one]
    | succ t ht ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, step t ht]
  have ht := tel m him
  have he : A / ((i : ℝ) + 1) = 2 * (K : ℝ) * ((i : ℝ) + 1) := by
    unfold A
    field_simp
  rw [he] at ht
  push_cast
  linarith only [ht, show 0 ≤ A / (m : ℝ) by unfold A; positivity, Nat.cast_nonneg (α := ℝ) i]

end SmoothTail269

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H2_R1.H1 := by
  intro P hP hc
  obtain ⟨hp, K, hK⟩ := SmoothTail269.growth hP hc
  exact ⟨hp, 2 * K + 1, SmoothTail269.tail (partialLcm P) hp K hK⟩
