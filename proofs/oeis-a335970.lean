import OMAStatements.S_oeis_a335970
import Mathlib

namespace OMA.A335970Proof

open Matrix Finset

/-- Row eigenvector identity for the Wendt circulant. -/
lemma eig_sum {R : Type*} [CommRing R] (k : ℕ) (ω : R) (hω : ω ^ k = 1) (j : Fin k) :
    ∑ i : Fin k, ω ^ (i : ℕ) * ((k.choose ((i - j : Fin k) : ℕ) : ℕ) : R) =
      ((1 + ω) ^ k - 1) * ω ^ (j : ℕ) := by
  have : NeZero k := ⟨by have := j.2; omega⟩
  rw [← Equiv.sum_comp (Equiv.addRight j) (fun i : Fin k =>
    ω ^ (i : ℕ) * ((k.choose ((i - j : Fin k) : ℕ) : ℕ) : R))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have h1 : ∀ m : Fin k, ω ^ ((m + j : Fin k) : ℕ) = ω ^ (m : ℕ) * ω ^ (j : ℕ) := by
    intro m
    rw [Fin.val_add, ← pow_eq_pow_mod _ hω, pow_add]
  simp_rw [h1]
  have h2 : ∑ m : Fin k, ω ^ (m : ℕ) * ω ^ (j : ℕ) * ((k.choose (m : ℕ) : ℕ) : R)
      = (∑ m ∈ range k, ω ^ m * ((k.choose m : ℕ) : R)) * ω ^ (j : ℕ) := by
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun m => ω ^ m * ((k.choose m : ℕ) : R) *
      ω ^ (j : ℕ)) k]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2]
  congr 1
  have h3 := add_pow ω (1 : R) k
  rw [Finset.sum_range_succ] at h3
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at h3
  rw [add_comm (1 : R) ω, h3, hω]
  ring

/-- Divisibility: a common root of `x^k = 1` and `(1+x)^k = 1` mod `q` gives `q ∣ W(k)`. -/
lemma dvd_wendt (q : ℕ) [hq : Fact q.Prime] (k : ℕ) (hk : 0 < k) (ω : ZMod q)
    (h1 : ω ^ k = 1) (h2 : (1 + ω) ^ k = 1) : ((q : ℕ) : ℤ) ∣ OMA.S_oeis_a335970.wendt k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, OMA.S_oeis_a335970.wendt,
    ← eq_intCast (Int.castRingHom (ZMod q)), RingHom.map_det]
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun i : Fin k => ω ^ (i : ℕ), ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hk⟩
    simp at this
  · funext j
    have := eig_sum k ω h1 j
    rw [h2, sub_self, zero_mul] at this
    simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.circulant_apply, eq_intCast, Int.cast_natCast, Pi.zero_apply]
    exact this

/-- Nonvanishing over `ℂ` when `3 ∤ k`. -/
lemma lam_ne_zero (k : ℕ) (hk : 0 < k) (h3 : ¬ 3 ∣ k) (ω : ℂ) (hω : ω ^ k = 1) :
    (1 + ω) ^ k - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  have hn1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω hk.ne'
  have hn2 : ‖1 + ω‖ = 1 := by
    have : ‖1 + ω‖ ^ k = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp this
  have e1 : ω.re * ω.re + ω.im * ω.im = 1 := by
    have := congrArg (· ^ 2) hn1
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    exact this
  have e2 : (1 + ω.re) * (1 + ω.re) + ω.im * ω.im = 1 := by
    have := congrArg (· ^ 2) hn2
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at this
    exact this
  have hq : ω ^ 2 + ω + 1 = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, pow_two, Complex.mul_re]
      linear_combination ω.re * e2 - ω.re * e1 - e1
    · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, pow_two, Complex.mul_im]
      linear_combination ω.im * e2 - ω.im * e1
  have hc : ω ^ 3 = 1 := by linear_combination (ω - 1) * hq
  have hg : Nat.gcd 3 k = 1 := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd
    Nat.prime_three).mpr h3).symm)
  have : ω ^ Nat.gcd 3 k = 1 := pow_gcd_eq_one.mpr ⟨hc, hω⟩
  rw [hg, pow_one] at this
  rw [this] at hn2
  norm_num at hn2

lemma wendt_ne_zero (k : ℕ) (hk : 0 < k) (h3 : ¬ 3 ∣ k) : OMA.S_oeis_a335970.wendt k ≠ 0 := by
  intro h0
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  set C : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.circulant (fun i : Fin k => ((k.choose (i : ℕ) : ℕ) : ℂ)) with hC
  have hCdet : C.det = 0 := by
    have := congrArg (Int.castRingHom ℂ) h0
    rw [OMA.S_oeis_a335970.wendt, RingHom.map_det, map_zero] at this
    rw [← this, hC]
    congr 1
  set V : Matrix (Fin k) (Fin k) ℂ := Matrix.vandermonde (fun s : Fin k => ζ ^ (s : ℕ))
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  have hVC : V * C = Matrix.diagonal (fun s : Fin k => (1 + ζ ^ (s : ℕ)) ^ k - 1) * V := by
    ext s j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    have hs : (ζ ^ (s : ℕ)) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have := eig_sum k (ζ ^ (s : ℕ)) hs j
    simp only [V, hC, Matrix.vandermonde_apply, Matrix.circulant_apply]
    exact this
  have := congrArg Matrix.det hVC
  rw [Matrix.det_mul, Matrix.det_mul, hCdet, mul_zero, Matrix.det_diagonal] at this
  have hp : ∏ s : Fin k, ((1 + ζ ^ (s : ℕ)) ^ k - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s _
    apply lam_ne_zero k hk h3
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  exact (mul_ne_zero hp hV) this.symm

/-- Monochromatic triangle lemma (Ramsey for triangles, difference colouring). -/
def f : ℕ → ℕ
  | 0 => 2
  | m + 1 => (m + 1) * f m + 1

lemma f_pos (m : ℕ) : 1 ≤ f m := by
  cases m with
  | zero => simp [f]
  | succ m => simp [f]

lemma ramsey {α : Type*} [DecidableEq α] (χ : ℕ → α) : ∀ (m : ℕ) (C : Finset α), C.card ≤ m →
    ∀ A : Finset ℕ, f m ≤ A.card → (∀ x ∈ A, ∀ y ∈ A, x < y → χ (y - x) ∈ C) →
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x < y ∧ y < z ∧ χ (y - x) = χ (z - y) ∧ χ (z - x) = χ (z - y) := by
  intro m
  induction m with
  | zero =>
    intro C hC A hA hcol
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    have h2 : 1 < A.card := by simp [f] at hA; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    rcases lt_or_gt_of_ne hab with h | h
    · have := hcol a ha b hb h; simp [hC0] at this
    · have := hcol b hb a ha h; simp [hC0] at this
  | succ m ih =>
    intro C hC A hA hcol
    have hAne : A.Nonempty := by
      rw [← Finset.card_pos]; have := f_pos (m + 1); omega
    set v := A.min' hAne
    set A' := A.erase v
    have hA' : (m + 1) * f m ≤ A'.card := by
      rw [Finset.card_erase_of_mem (A.min'_mem hAne)]; simp only [f] at hA; omega
    have hgt : ∀ w ∈ A', v < w := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact lt_of_le_of_ne (A.min'_le w hw.2) (Ne.symm hw.1)
    have hmap : ∀ w ∈ A', χ (w - v) ∈ C := fun w hw =>
      hcol v (A.min'_mem hAne) w (Finset.mem_of_mem_erase hw) (hgt w hw)
    have hA'ne : A'.Nonempty := by
      rw [← Finset.card_pos]; have := f_pos m
      have : 1 ≤ (m + 1) * f m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hCne : C.Nonempty := by
      obtain ⟨w, hw⟩ := hA'ne; exact ⟨_, hmap w hw⟩
    obtain ⟨c, hc, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmap hCne
      (le_trans (Nat.mul_le_mul_right _ hC) hA')
    set B := A'.filter fun w => χ (w - v) = c
    by_cases hex : ∃ x ∈ B, ∃ y ∈ B, x < y ∧ χ (y - x) = c
    · obtain ⟨x, hx, y, hy, hxy, hc'⟩ := hex
      rw [Finset.mem_filter] at hx hy
      refine ⟨v, A.min'_mem hAne, x, Finset.mem_of_mem_erase hx.1, y,
        Finset.mem_of_mem_erase hy.1, hgt x hx.1, hxy, ?_, ?_⟩
      · rw [hx.2, hc']
      · rw [hy.2, hc']
    · push_neg at hex
      have hBA : B ⊆ A := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      obtain ⟨x, hx, y, hy, z, hz, h⟩ := ih (C.erase c)
        (by rw [Finset.card_erase_of_mem hc]; omega) B hcard (by
          intro x hx y hy hxy
          rw [Finset.mem_erase]
          exact ⟨hex x hx y hy hxy, hcol x (hBA hx) y (hBA hy) hxy⟩)
      exact ⟨x, hBA hx, y, hBA hy, z, hBA hz, h⟩

/-- Schur-type step: for a prime `q = k * p + 1` large enough there is `ω` with
`ω ^ k = 1` and `(1 + ω) ^ k = 1`. -/
lemma schur (p q k : ℕ) (hp : 0 < p) [hq : Fact q.Prime] (hqk : q = k * p + 1) (hN : f p < q) :
    ∃ ω : ZMod q, ω ^ k = 1 ∧ (1 + ω) ^ k = 1 := by
  classical
  have hne : ∀ d : ℕ, 0 < d → d < q → (d : ZMod q) ≠ 0 := by
    intro d hd hdq h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hd h) (by omega)
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, e1, e2⟩ := ramsey (fun d : ℕ => (d : ZMod q) ^ k) p
    (Polynomial.nthRootsFinset p (1 : ZMod q))
    (by
      rw [Polynomial.nthRootsFinset_def]
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots _ _))
    (Finset.range (f p)) (by simp)
    (by
      intro x hx y hy hxy
      rw [Polynomial.mem_nthRootsFinset hp, ← pow_mul]
      have : k * p = q - 1 := by omega
      rw [this]
      apply ZMod.pow_card_sub_one_eq_one
      apply hne _ (by omega)
      simp only [Finset.mem_range] at hy
      omega)
  simp only [Finset.mem_range] at hx hy hz
  set a : ZMod q := ((y - x : ℕ) : ZMod q)
  set b : ZMod q := ((z - y : ℕ) : ZMod q)
  have ha : a ≠ 0 := hne _ (by omega) (by omega)
  have hb : b ≠ 0 := hne _ (by omega) (by omega)
  have hab : ((z - x : ℕ) : ZMod q) = a + b := by
    simp only [a, b]
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [hab] at e2
  have hbk : b ^ k ≠ 0 := pow_ne_zero _ hb
  refine ⟨a * b⁻¹, ?_, ?_⟩
  · rw [mul_pow, inv_pow, e1, mul_inv_cancel₀ hbk]
  · have : 1 + a * b⁻¹ = (a + b) * b⁻¹ := by field_simp; ring
    rw [this, mul_pow, inv_pow, e2, mul_inv_cancel₀ hbk]

end OMA.A335970Proof

open OMA.A335970Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a335970.main := by
  intro p hp
  -- choose k0 ∈ {1, 2} with 3 ∤ 1 + p * k0
  obtain ⟨k0, hk0, hk03⟩ : ∃ k0 : ℕ, (k0 = 1 ∨ k0 = 2) ∧ ¬ 3 ∣ 1 + p * k0 := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    all_goals first
      | exact ⟨1, Or.inl rfl, by omega⟩
      | exact ⟨2, Or.inr rfl, by omega⟩
  have hp2 := hp.two_le
  have : NeZero (9 * p) := ⟨by omega⟩
  have hunit : IsUnit (((1 + p * k0 : ℕ) : ZMod (9 * p))) := by
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.mul_right
    · have : Nat.Coprime (1 + p * k0) 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; exact hk03
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9]; exact Nat.Coprime.pow_right 2 this
    · rw [Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left p
  obtain ⟨q, hqN, hqp, hqmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (f p)
  rw [ZMod.natCast_eq_natCast_iff'] at hqmod
  have hlt : 1 + p * k0 < 9 * p := by rcases hk0 with h | h <;> subst h <;> omega
  rw [Nat.mod_eq_of_lt hlt] at hqmod
  set t := q / (9 * p)
  have hdm := Nat.div_add_mod q (9 * p)
  set k := 9 * t + k0
  have hqk : q = k * p + 1 := by
    simp only [k]; rw [← hdm, hqmod]; ring
  have : Fact q.Prime := ⟨hqp⟩
  have hk : 0 < k := by rcases hk0 with h | h <;> subst h <;> omega
  have hk3 : ¬ 3 ∣ k := by rcases hk0 with h | h <;> subst h <;> omega
  obtain ⟨ω, h1, h2⟩ := schur p q k hp.pos hqk hqN
  refine ⟨k, hk, wendt_ne_zero k hk hk3, hqk ▸ hqp, ?_⟩
  rw [← hqk]
  exact dvd_wendt q k hk ω h1 h2
