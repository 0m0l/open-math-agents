import OMAReductions.R_oeis_a376337_R1_H2_R1
import Mathlib

-- Reduction oeis-a376337.R1.H2.R1.H1.R2 of step oeis-a376337.R1.H2.R1.H1
-- Credit: @para1lel
-- Adapted companion and residue lemmas from @TheBeems in
-- reductions/oeis-a376337.R1.H2.R1.H1.R1.lean. The certificate with twenty
-- primes follows their desk note #1248093. Initial log bound adapted from
-- #268083 and the Euler certificate of @ordinarybob in #141272.
-- Here we have a positive terminal error, bounded separately below.

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R2
open Finset OMA.S_oeis_a376337

/-- The remaining odd exponents are bounded linearly in the base. -/
def H1 : Prop := ∀ p a : ℕ, p.Prime → 4194303 ≤ p → Odd a →
    2^20*(a-1) ≤ 3*(p+1) →
    let m := 2*p^a+1
    let k := m.primeFactors.card
    21 ≤ k → 2^(k+1) ∣ p+1 → a ≤ 1+6*2^(k-20) →
    2*m.totient ≠ (p-1)*p^(a-1)+2

/-- At given base and factor count the only possible even exponent is
computed by a congruence. Its search bound does not involve the base. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 11 ≤ p → (p%32 = 11 ∨ p%32 = 27) → 21 ≤ k →
    let a := ∑ j ∈ (Icc 2 (1+29*2^(k-20))).filter
      (fun j : ℕ => j%2 = 0 ∧ 2^(k+1) ∣ (p-1)*p^(j-1)+2), j
    let m := 2*p^a+1
    2 ≤ a → m.primeFactors.card = k → 2*m.totient ≠ (p-1)*p^(a-1)+2

theorem euler_tangent (p g : ℝ) (hp : 1 < p) (hg : 1 < g) :
    Real.log (p / g) ≤ (p - 1) * Real.log (((p - 1) / p) / ((g - 1) / g)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hg₁ : 0 < g - 1 := sub_pos.mpr hg
  calc
    Real.log (p / g) ≤ p / g - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (p - 1) * (1 - (((p - 1) / p) / ((g - 1) / g))⁻¹) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) hp₁.le

/-- A first crossing below the model ratio with a strictly positive integer gap is impossible. The tangent
inequality would also make the product smaller, contradicting the integer gap. -/
theorem extend_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : a * p + 1 ≤ b * (p-1)) (he : x * g + 1 = y * (g-1)) :
    a * p * (y * (g-1)) ≤ b * (p-1) * (x * g) ∧
    ∀ z : ℕ, p ≤ z → Real.log (((a * p : ℕ) : ℝ) / (x * g : ℕ)) ≤
      (z - 1 : ℝ) * Real.log ((((b * (p-1) : ℕ) : ℝ) / (a * p : ℕ)) /
        (((y * (g-1) : ℕ) : ℝ) / (x * g : ℕ))) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := by omega
  have hY0 : 0 < Y := by omega
  have ratio : A * Y ≤ B * X := by
    by_contra! h
    have hs : X < A := by
      rw [← he] at h
      nlinarith [Nat.mul_le_mul_right X hd]
    have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
      rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
      exact_mod_cast h
    exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by exact_mod_cast hs.le)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))
  refine ⟨ratio, fun z hz => hl.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (show (p : ℝ) ≤ z by exact_mod_cast hz) le_rfl) (Real.log_nonneg ?_))⟩
  · rw [one_le_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast ratio

private theorem initial_tangent_step (x y z : ℕ) (hy : 1 < y) (hxy : y ≤ x) (hxz : x ≤ z) :
    (z : ℝ) * Real.log x - (z - 1 : ℝ) * Real.log (x - 1 : ℕ) ≤
      (z : ℝ) * Real.log y - (z - 1 : ℝ) * Real.log (y - 1 : ℕ) := by
  have hy' : 1 < (y : ℝ) := by exact_mod_cast hy
  have hxy' : (y : ℝ) ≤ x := by exact_mod_cast hxy
  have hx' := hy'.trans_le hxy'
  have hx₀ := zero_lt_one.trans hx'
  have hy₀ := zero_lt_one.trans hy'
  have hx₁ := sub_pos.mpr hx'
  have hy₁ := sub_pos.mpr hy'
  have hnonneg : 0 ≤ Real.log ((((x : ℝ) - 1) / x) / (((y : ℝ) - 1) / y)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity), div_le_div_iff₀ hy₀ hx₀]
    linarith only [hxy']
  have h := (euler_tangent x y hx' hy').trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hxz : (x : ℝ) ≤ z) le_rfl) hnonneg)
  rw [Real.log_div hx₀.ne' hy₀.ne', Real.log_div (by positivity) (by positivity),
    Real.log_div hx₁.ne' hx₀.ne', Real.log_div hy₁.ne' hy₀.ne'] at h
  rw [Nat.cast_sub (hy.le.trans hxy), Nat.cast_sub hy.le, Nat.cast_one]
  linarith only [h]

private theorem initial_tangent_product (z : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, 1 < q) :
    (∑ q ∈ s, ((z : ℝ) * Real.log q - (z - 1 : ℝ) * Real.log (q - 1 : ℕ))) =
      (z : ℝ) * Real.log (∏ q ∈ s, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ s, (q - 1) : ℕ) := by
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod, Real.log_prod]
  · exact fun q hq => Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (hs q hq)).ne'
  · exact fun q hq => Nat.cast_ne_zero.mpr (zero_lt_one.trans (hs q hq)).ne'

private theorem initial_tangent_compare (z L : ℕ) (s u : Finset ℕ) (hl : 0 < L)
    (hs : ∀ q ∈ s, 1 < q ∧ q ≤ z) (hu : ∀ q ∈ u, 1 < q ∧ q ≤ 73)
    (hgap : ∀ q ∈ s, q ∉ u → 73 ≤ q) (hc : s.card = u.card + L) :
    ((z : ℝ) * Real.log (∏ q ∈ s, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ s, (q - 1) : ℕ)) -
      ((z : ℝ) * Real.log (∏ q ∈ u, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ u, (q - 1) : ℕ)) ≤
      L * ((z : ℝ) * Real.log 73 - (z - 1 : ℝ) * Real.log 72) := by
  have hcard : (s \ u).card = (u \ s).card + L := by
    have hs' := card_sdiff_add_card_inter s u
    have hu' := card_sdiff_add_card_inter u s
    rw [inter_comm] at hu'
    omega
  have hz : 73 ≤ z := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (s \ u).card by omega)
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact (hgap q hqs hqu).trans (hs q hqs).2
  let f (q : ℕ) := (z : ℝ) * Real.log q - (z - 1 : ℝ) * Real.log (q - 1 : ℕ)
  have hs' : (∑ q ∈ s \ u, f q) ≤ ∑ _q ∈ s \ u, f 73 := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact initial_tangent_step q 73 z (by decide) (hgap q hqs hqu) (hs q hqs).2
  have hu' : (∑ _q ∈ u \ s, f 73) ≤ ∑ q ∈ u \ s, f q := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := hu q (mem_sdiff.mp hq).1
    exact initial_tangent_step 73 q z hq₁ hq₂ hz
  have ht : (∑ q ∈ s, f q) - (∑ q ∈ u, f q) ≤ L * f 73 := by
    rw [← sum_sdiff_sub_sum_sdiff]
    refine (sub_le_sub hs' hu').trans ?_
    rw [sum_const, sum_const, hcard, add_smul, add_sub_cancel_left, nsmul_eq_mul]
  unfold f at ht
  rw [initial_tangent_product z s (fun q hq => (hs q hq).1),
    initial_tangent_product z u (fun q hq => (hu q hq).1)] at ht
  norm_num only at ht
  exact ht

theorem initial_tangent (p z L : ℕ) (s u : Finset ℕ) (hp : 7 ≤ p) (hl : 0 < L)
    (hs : ∀ q ∈ s, 1 < q ∧ q ≤ z) (hu : ∀ q ∈ u, 1 < q ∧ q ≤ 73)
    (hgap : ∀ q ∈ s, q ∉ u → 73 ≤ q) (hc : s.card = u.card + L)
    (hcert : (∏ q ∈ u, q)*73^L < 4*(∏ q ∈ u, (q-1))*72^L) :
    let a := (p-1)*(∏ q ∈ s, q)
    let b := 4*p*(∏ q ∈ s, (q-1))
    let y := 4*p*(∏ q ∈ u, (q-1))*72^L
    Real.log ((a:ℝ)/(y-1:ℕ)) ≤ (z-1:ℝ)*Real.log (((b:ℝ)/a)/(y/((y-1:ℕ):ℝ))) := by
  intro a b y
  let c := (p - 1) * (∏ q ∈ u, q) * 73^L
  have hp₀ : 0 < p := by omega
  have hp₁ : 0 < p - 1 := by omega
  have hs₀ : 0 < ∏ q ∈ s, q := prod_pos fun q hq => zero_lt_one.trans (hs q hq).1
  have hs₁ : 0 < ∏ q ∈ s, (q - 1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hs q hq).1
  have hu₀ : 0 < ∏ q ∈ u, q := prod_pos fun q hq => zero_lt_one.trans (hu q hq).1
  have hu₁ : 0 < ∏ q ∈ u, (q - 1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hu q hq).1
  have hcy : c ≤ y - 1 := by
    apply Nat.le_sub_one_of_lt
    calc
      c ≤ p * ((∏ q ∈ u, q) * 73^L) := by
        rw [show c = (p - 1) * ((∏ q ∈ u, q) * 73^L) from mul_assoc _ _ _]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < p * (4 * (∏ q ∈ u, (q - 1)) * 72^L) := Nat.mul_lt_mul_of_pos_left hcert hp₀
      _ = y := by unfold y; ring
  have hc₀ : 0 < c := by unfold c; positivity
  have hy₁ := hc₀.trans_le hcy
  have hy₀ : 0 < y := by omega
  have ha₀ : 0 < a := by unfold a; positivity
  have hb₀ : 0 < b := by unfold b; positivity
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hc₀ : 0 < (c : ℝ)) (Nat.cast_le.mpr hcy))
    (Nat.cast_nonneg (α := ℝ) z)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  suffices h : (z : ℝ) * Real.log a - (z - 1 : ℝ) * Real.log b ≤
      (z : ℝ) * Real.log c - (z - 1 : ℝ) * Real.log y by
    linarith only [h, hlog]
  unfold a b c y
  simp (disch := positivity) only [Nat.cast_mul, Nat.cast_pow, Real.log_mul, Real.log_pow]
  norm_num only
  linarith only [initial_tangent_compare z L s u hl hs hu hgap hc]


/-- The last ratio stays above one, but its excess multiplied by the largest
prime is still small. The loss against the comparison product is at most two. -/
theorem terminal_gap (A B X q : ℕ) (ha : 0 < A) (hx : 0 < X) (hq : 1 < q)
    (hab : A < B) (hgap : 2*q*B ≤ 2*q*A + A)
    (h : Real.log ((A:ℝ)/X) ≤ (q-1:ℝ)*Real.log (((B:ℝ)/A)/(((X+1:ℕ):ℝ)/X))) :
    A ≤ 2*X := by
  have hb := ha.trans hab
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hmul : 2*(q:ℝ)*B ≤ 2*q*A + A := by exact_mod_cast hgap
  have hu : Real.log ((A:ℝ)/X) ≤ (q:ℝ)*((B:ℝ)/A-1) := by
    have hlog := Real.log_le_log (by positivity : 0 < ((B:ℝ)/A)/(((X+1:ℕ):ℝ)/X))
      (div_le_self (by positivity) (show 1 ≤ ((X+1:ℕ):ℝ)/X from
        (one_le_div (by positivity)).mpr (by push_cast; linarith)))
    have hba : 1 ≤ (B:ℝ)/A := (one_le_div (by positivity)).mpr (by exact_mod_cast hab.le)
    exact h.trans ((mul_le_mul_of_nonneg_left
      (hlog.trans (Real.log_le_sub_one_of_pos (by positivity))) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hba)))
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (X:ℝ)/A)
  rw [← inv_div, Real.log_inv, inv_div] at hl
  have hh : (1:ℝ) - X/(A:ℝ) ≤ q*((B:ℝ)/A-1) := by linarith
  field_simp at hh
  have : (A:ℝ) ≤ 2*X := by linarith only [hh,hmul]
  exact_mod_cast this

theorem bounded_product (p N Y : ℕ) (hp : 7 ≤ p) (hn : 3 ≤ N) (hy : 1 < Y)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 2 < i) (hk : N < s.card)
    (hinit : ∀ t ⊆ s, t.card = N → ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let a := (p-1) * ∏ i ∈ t, i
      let b := 4*p * ∏ i ∈ t, (i-1)
      Real.log ((a:ℝ)/(Y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((b:ℝ)/a)/(Y/((Y-1:ℕ):ℝ))))
    (hfinal : (p-1) * (∏ i ∈ s, i) < 4*p * (∏ i ∈ s, (i-1)))
    (hexcess : 4*p * (∏ i ∈ s, (i-1)) ≤ (p-1) * (∏ i ∈ s, i) + (3*p+1)) :
    (p-1) * (∏ i ∈ s, i) ≤ 2 * Y ^ (2^(s.card-N)) := by

  have hiter (t : Finset ℕ) (ht : t ⊆ s) (hsize : N ≤ t.card)
      (hgap : (p-1) * (∏ i ∈ t, i) < 4*p * (∏ i ∈ t, (i-1))) :
      ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let a := (p-1) * ∏ i ∈ t, i
      let b := 4*p * ∏ i ∈ t, (i-1)
      let y := Y ^ (2^(t.card-N))
      Real.log ((a:ℝ)/(y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((b:ℝ)/a)/(y/((y-1:ℕ):ℝ))) := by
    induction t using Finset.induction_on_max with
    | empty => simp at hsize; omega
    | insert q t hmax ih =>
      have hnot : q ∉ t := fun h => lt_irrefl q (hmax _ h)
      by_cases heq : (insert q t).card = N
      · simpa only [heq, Nat.sub_self, pow_zero, pow_one] using hinit _ ht heq
      have hcard := card_insert_of_notMem hnot
      have ht' : t ⊆ s := (subset_insert _ _).trans ht
      have hq : 1 < q := lt_trans (by decide : 1 < 2) (hs q (ht (mem_insert_self _ _)))
      rw [prod_insert hnot, prod_insert hnot, mul_comm q, mul_comm (q-1), ← mul_assoc, ← mul_assoc] at hgap
      let a := (p-1) * ∏ i ∈ t, i
      let b := 4*p * ∏ i ∈ t, (i-1)
      let y := Y ^ (2^(t.card-N))
      have hy' : 1 < y := Nat.one_lt_pow (by positivity) hy
      have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun i hi => Nat.zero_lt_of_lt (hs i (ht' hi)))
      have hab : a < b := Nat.lt_of_mul_lt_mul_right
        (hgap.trans_le (Nat.mul_le_mul_left b (Nat.sub_le q 1)))
      have hi := ih ht' (by omega) hab q (fun i h => (hmax i h).le)
      have hc : (insert q t).card - N = t.card - N + 1 := by omega
      have he : (y-1)*(y+1)+1 = y*(y+1-1) := by
        rw [Nat.add_sub_cancel]; nlinarith only [Nat.sub_add_cancel hy'.le]
      have he' := he
      rw [Nat.add_sub_cancel] at he'
      intro z hz
      have hh := (extend_euler a b (y-1) y q (y+1) ha (ha.trans hab) (by omega) (by omega)
        hq (by omega) hi hgap he).2 z (hz q (mem_insert_self _ _))
      have hy2 : Y ^ (2 ^ ((insert q t).card-N)) = y*y := by
        rw [hc, pow_succ 2, pow_mul, sq]
      dsimp only
      rw [prod_insert hnot, prod_insert hnot, mul_comm q, mul_comm (q-1), ← mul_assoc, ← mul_assoc,
        hy2, show y*y-1 = (y-1)*(y+1) by omega]
      rw [Nat.add_sub_cancel] at hh
      exact hh

  have hne : s.Nonempty := card_pos.mp (by omega)
  let q := s.max' hne
  have hq : q ∈ s := max'_mem _ _
  let A := (p-1) * ∏ i ∈ s, i
  let B := 4*p * ∏ i ∈ s, (i-1)
  let y := Y^(2^(s.card-N))
  have hy' : 1 < y := Nat.one_lt_pow (by positivity) hy
  have hi := hiter s (Subset.refl _) hk.le hfinal q (fun i hi => le_max' s i hi)
  have hq' := hs q hq
  have hprod : 27 ≤ ∏ i ∈ s.erase q, i := by
    calc
      27 = 3^3 := by decide
      _ ≤ 3^(s.erase q).card := Nat.pow_le_pow_right (by decide) (by rw [card_erase_of_mem hq]; omega)
      _ = ∏ _i ∈ s.erase q, 3 := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod' fun i h => hs i (mem_of_mem_erase h)
  have hb : 2*q*(3*p+1) ≤ A := by
    have h1 : 2*(3*p+1) ≤ (p-1)*27 := by omega
    dsimp only [A]
    rw [← prod_erase_mul _ (fun i => i) hq, ← mul_assoc, mul_right_comm 2 q]
    exact Nat.mul_le_mul_right q (h1.trans (Nat.mul_le_mul_left _ hprod))
  have hgap : 2*q*B ≤ 2*q*A+A := by
    have h := Nat.mul_le_mul_left (2*q) hexcess
    rw [mul_add] at h
    exact h.trans (Nat.add_le_add_left hb _)
  have ha : 0 < A := Nat.mul_pos (by omega) (prod_pos fun i h => Nat.zero_lt_of_lt (hs i h))
  have hlast := terminal_gap A B (y-1) q ha (by omega) (by omega) hfinal hgap
  rw [Nat.sub_add_cancel hy'.le] at hlast
  exact (hlast hi).trans (Nat.mul_le_mul_left 2 (Nat.sub_le y 1))


/-- The excess in the Euler product is only 3p+1 after multiplication
by m/rad(m). This controls multiplicities without a squarefree assumption. -/
theorem exponent_limit (p a m C : ℕ) (hp : 11 ≤ p) (ha : 0 < a)
    (hm : m = 2*p^a+1) (he : 2*m.totient = (p-1)*p^(a-1)+2)
    (hk : 21 ≤ m.primeFactors.card) (hC : 20535420636635604398899200000 ≤ p^C) :
    a ≤ 1 + (C+1)*2^(m.primeFactors.card-20) := by
  let R := ∏ q ∈ m.primeFactors, q
  let D := m/R
  let A := (p-1)*R
  let B := 4*p * ∏ q ∈ m.primeFactors, (q-1)
  have hR : D*R = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hR; omega
  have heq : D*B = D*A + (3*p+1) := by
    have h1 : D*A = (p-1)*m := by dsimp only [A]; rw [mul_left_comm, hR]
    have h2 : D*B = 4*p*m.totient := by rw [Nat.totient_eq_div_primeFactors_mul]; dsimp only [B,D,R]; ring
    rw [h1,h2]
    conv_rhs => rw [hm, show p^a = p^(a-1)*p by rw [← pow_succ,Nat.sub_add_cancel ha]]
    nlinarith only [congrArg (fun x => 2*p*x) he, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hfinal : A < B := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)
  have hd : D ≤ 3*p+1 := by
    have := Nat.mul_le_mul_left D (show A+1 ≤ B from hfinal)
    rw [mul_add_one] at this; omega
  have hexcess : B ≤ A+(3*p+1) := by
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [mul_add]; have := Nat.mul_le_mul_right (3*p+1) hD; omega
  have hs (i : ℕ) (hi : i ∈ m.primeFactors) : 2 < i := by
    have hpr := (Nat.prime_of_mem_primeFactors hi).two_le
    have hn : i ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hi; omega
    omega
  let u := (range 73).filter fun q => q.Prime ∧ q ≠ 2
  let Y := 4*p*(∏ q ∈ u, (q-1))*72^1
  have hcert : u.card+1=20 ∧ (∏ q ∈ u, q)*73^1 < 4*(∏ q ∈ u, (q-1))*72^1 ∧
      4*(∏ q ∈ u, (q-1))*72^1 = 20535420636635604398899200000 := by
    unfold u; decide +kernel
  have hY : Y = 20535420636635604398899200000*p := by
    rw [← hcert.2.2]; unfold Y; ring
  have hY' : Y ≤ p^(C+1) := by rw [hY,pow_succ]; exact Nat.mul_le_mul_right p hC
  let n := 2^(m.primeFactors.card-20)
  have hr : A ≤ 2*Y^n := by
    refine bounded_product p 20 Y (by omega) (by decide) (by omega) m.primeFactors hs hk ?_ hfinal hexcess
    intro t ht htN z hz
    refine initial_tangent p z 1 t u (by omega) (by decide)
      (fun q hq => ⟨by have := hs q (ht hq); omega, hz q hq⟩) ?_ ?_ (htN.trans hcert.1.symm) hcert.2.1
    · intro q hq
      obtain ⟨hl,hpr,_⟩ := mem_filter.mp hq
      exact ⟨hpr.one_lt,(mem_range.mp hl).le⟩
    · intro q hq ho
      by_contra! h
      exact ho (mem_filter.mpr ⟨mem_range.mpr h, Nat.prime_of_mem_primeFactors (ht hq),
        (hs q (ht hq)).ne'⟩)
  have hpow : p^a ≤ p^(1+(C+1)*n) := by
    apply le_trans (show p^a ≤ m by omega)
    rw [pow_add, pow_one, pow_mul]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    calc
      (p-1)*m = D*A := by dsimp only [A]; rw [mul_left_comm D, hR]
      _ ≤ D*(2*Y^n) := Nat.mul_le_mul_left D hr
      _ = (D*2)*Y^n := (mul_assoc _ _ _).symm
      _ ≤ (p-1)*p*(p^(C+1))^n := Nat.mul_le_mul
        (by nlinarith only [hd,hp,congrArg (fun x => x*p) (Nat.sub_add_cancel (by omega : 1 ≤ p))])
        (Nat.pow_le_pow_left hY' n)
      _ = _ := mul_assoc _ _ _
  exact (Nat.pow_le_pow_iff_right (show 1 < p by omega)).mp hpow

private theorem twenty_cut (m n x y k : ℕ) (hm : Odd m) (hm₀ : 0 < m) (hn : 0 < n)
    (hbound : y * m.totient ≤ x * m) :
    let s := (range n).filter fun q => Nat.Prime q ∧ q ≠ 2
    s.card = k → x * (∏ q ∈ s, q) < y * (∏ q ∈ s, (q - 1)) → k < m.primeFactors.card := by
  intro s hk hcert
  rw [← hk]
  by_contra! hcard
  have hsmall (q : ℕ) (hq : q ∈ s) : 0 < q ∧ q ≤ n := by
    obtain ⟨hqn, hp, _⟩ := mem_filter.mp hq
    exact ⟨hp.pos, (mem_range.mp hqn).le⟩
  have hlarge (q : ℕ) (hq : q ∈ m.primeFactors \ s) : n ≤ q := by
    obtain ⟨hqm, hqs⟩ := mem_sdiff.mp hq
    by_contra! hqn
    apply hqs
    exact mem_filter.mpr ⟨mem_range.mpr hqn, Nat.prime_of_mem_primeFactors hqm,
      fun h => hm.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hqm)⟩
  let w (q : ℕ) := 1 - (q : ℚ)⁻¹
  have hmono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : w a ≤ w b := by
    apply sub_le_sub_left
    simpa only [one_div] using one_div_le_one_div_of_le (Nat.cast_pos.mpr ha : 0 < (a : ℚ))
      (Nat.cast_le.mpr hab)
  have hnonneg {q : ℕ} (hq : 0 < q) : 0 ≤ w q := by
    simpa [w] using hmono (by decide : 0 < 1) hq
  have hbase : (x : ℚ) < y * ∏ q ∈ s, w q := by
    have hprod : (0 : ℚ) < ∏ q ∈ s, (q : ℚ) :=
      prod_pos fun q hq => Nat.cast_pos.mpr (hsmall q hq).1
    have hcross : (∏ q ∈ s, w q) * (∏ q ∈ s, (q : ℚ)) = ∏ q ∈ s, ((q - 1 : ℕ) : ℚ) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun q hq => ?_
      have hq₀ := (hsmall q hq).1
      unfold w
      rw [Nat.cast_sub hq₀, Nat.cast_one, sub_mul, one_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq₀.ne')]
    apply (mul_lt_mul_iff_left₀ hprod).mp
    rw [mul_assoc, hcross]
    simpa only [Nat.cast_mul, Nat.cast_prod] using (Nat.cast_lt (α := ℚ)).mpr hcert
  have hdiff : (m.primeFactors \ s).card ≤ (s \ m.primeFactors).card := by
    have hs := card_sdiff_add_card_inter s m.primeFactors
    have ht := card_sdiff_add_card_inter m.primeFactors s
    rw [inter_comm] at ht
    omega
  have hreplace : (∏ q ∈ s \ m.primeFactors, w q) ≤ ∏ q ∈ m.primeFactors \ s, w q := by
    calc
      _ ≤ ∏ _q ∈ s \ m.primeFactors, w n := by
        refine prod_le_prod (fun q hq => hnonneg (hsmall q (mem_sdiff.mp hq).1).1) ?_
        intro q hq
        obtain ⟨hpos, hle⟩ := hsmall q (mem_sdiff.mp hq).1
        exact hmono hpos hle
      _ = w n ^ (s \ m.primeFactors).card := prod_const _
      _ ≤ w n ^ (m.primeFactors \ s).card :=
        pow_le_pow_of_le_one (hnonneg hn) (sub_le_self _ (by positivity)) hdiff
      _ = ∏ _q ∈ m.primeFactors \ s, w n := (prod_const _).symm
      _ ≤ _ := prod_le_prod (fun _ _ => hnonneg hn) fun q hq => hmono hn (hlarge q hq)
  have hcompare : (∏ q ∈ s, w q) ≤ ∏ q ∈ m.primeFactors, w q := by
    rw [← prod_inter_mul_prod_sdiff s m.primeFactors, ← prod_inter_mul_prod_sdiff m.primeFactors s,
      inter_comm m.primeFactors s]
    exact mul_le_mul_of_nonneg_left hreplace (prod_nonneg fun q hq => hnonneg (hsmall q (mem_inter.mp hq).1).1)
  have hformula := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = m * ∏ q ∈ m.primeFactors, w q at hformula
  have hlt : (x : ℚ) * m < y * m.totient := by
    calc
      _ < (y * ∏ q ∈ m.primeFactors, w q) * (m : ℚ) := mul_lt_mul_of_pos_right
        (hbase.trans_le (mul_le_mul_of_nonneg_left hcompare (Nat.cast_nonneg y))) (Nat.cast_pos.mpr hm₀)
      _ = _ := by rw [hformula]; ring
  exact hbound.not_gt (by exact_mod_cast hlt)

theorem twenty (m : ℕ) (hm : Odd m) (hm7 : 7 ≤ m) (he : 4*m.totient ≤ m+1) :
    21 ≤ m.primeFactors.card := by
  have hm₀ : 0 < m := by omega
  have h₁ := twenty_cut m 42 2 7 12 hm hm₀ (by decide) (by omega) (by decide) (by decide)
  have hm₁ : 128 ≤ m := by
    calc
      128 = 2 ^ 7 := by decide
      _ ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ _q ∈ m.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ q ∈ m.primeFactors, q := prod_le_prod (fun _ _ => Nat.zero_le _)
        fun _ hq => (Nat.prime_of_mem_primeFactors hq).two_le
      _ ≤ m := Nat.le_of_dvd hm₀ (Nat.prod_primeFactors_dvd m)
  exact twenty_cut m 74 129 512 20 hm hm₀ (by decide) (by omega) (by decide) (by decide)

private theorem odd_prime_factor_ne_two {m q : ℕ} (hm : Odd m)
    (hq : q ∈ m.primeFactors) : q ≠ 2 := by
  intro h
  exact hm.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
private theorem two_pow_card_dvd_odd_totient {m : ℕ} (hm : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  let s := m.primeFactors
  let radical := ∏ q ∈ s, q
  let factors := ∏ q ∈ s, (q - 1)
  have hPhi : m.totient = (m / radical) * factors := Nat.totient_eq_div_primeFactors_mul m
  have hPoint (q : ℕ) (hq : q ∈ s) : 2 ∣ q - 1 := by
    have hPrime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨j, hj⟩ := hPrime.odd_of_ne_two (odd_prime_factor_ne_two hm hq)
    exact ⟨j, by omega⟩
  have hProduct : 2 ^ s.card ∣ factors := by
    simpa only [Finset.prod_const, factors] using
      (Finset.prod_dvd_prod_of_dvd (s := s) (fun _ => (2 : ℕ)) (fun q => q - 1) hPoint)
  rw [hPhi]
  exact dvd_mul_of_dvd_right hProduct _

private theorem twice_prime_power_companion_structure {p a : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 0 < a)
    (hTerm : (Nat.totient (2 * p ^ a) : ℚ) / 2 + 1 =
      (Nat.totient (2 * p ^ a + 1) : ℚ)) :
    let m := 2 * p ^ a + 1
    2 * m.totient = (p - 1) * p ^ (a - 1) + 2 ∧
    21 ≤ m.primeFactors.card ∧ 2 ^ m.primeFactors.card ∣ m.totient := by
  let m := 2 * p ^ a + 1
  let P := p ^ (a - 1)
  have hm : Odd m := ⟨p ^ a, rfl⟩
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  have hPowMin : 3 ≤ p ^ a := calc
    _ ≤ p ^ 1 := by simpa only [pow_one] using hp3
    _ ≤ _ := Nat.pow_le_pow_right hp.pos ha
  have hm7 : 7 ≤ m := by dsimp [m]; omega
  have hP : 0 < P := Nat.pow_pos hp.pos
  have hPow : p ^ a = p * P := by
    calc
      p ^ a = p ^ (a - 1 + 1) := congrArg (fun n => p ^ n) (by omega)
      _ = _ := by simp [P, pow_succ, mul_comm]
  have hProd : m = 2 * (p * P) + 1 := by dsimp [m]; rw [hPow]
  have hRational : (Nat.totient (2 * p ^ a) : ℚ) + 2 = 2 * (m.totient : ℚ) := by
    change (Nat.totient (2 * p ^ a) : ℚ) + 2 =
      2 * (Nat.totient (2 * p ^ a + 1) : ℚ)
    linear_combination 2 * hTerm
  have hIntegral : Nat.totient (2 * p ^ a) + 2 = 2 * m.totient := by
    exact_mod_cast hRational
  have hEq : 2 * m.totient = (p - 1) * P + 2 := by
    rw [Nat.totient_two_mul_of_odd (hpOdd.pow (n := a)), Nat.totient_prime_pow hp ha] at hIntegral
    simpa only [P, mul_comm] using hIntegral.symm
  have hExpand : p * P = (p - 1) * P + P := by
    calc
      _ = (p - 1 + 1) * P := by rw [Nat.sub_add_cancel hp.pos]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hGain : 4 * m.totient + 2 * P = m + 3 := by omega
  exact ⟨hEq, twenty m hm hm7 (by omega), two_pow_card_dvd_odd_totient hm⟩

/-- For an odd exponent the full power of two in twice the totient
divides the successor of the base. -/
private theorem twice_prime_odd_exponent_succ_dvd {p a f k : ℕ} (hp : Odd p) (ha : Odd a)
    (hEq : 2 * f = (p - 1) * p ^ (a - 1) + 2)
    (hDvd : 2 ^ k ∣ f) : 2 ^ (k + 1) ∣ p + 1 := by
  let b := a - 1
  have hpPos : 0 < p := by obtain ⟨j, hj⟩ := hp; omega
  have hb : Even b := by
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, by dsimp [b]; omega⟩
  have hNeg : (-1 : ℤ) ^ b = 1 := hb.neg_one_pow
  obtain ⟨c, hc⟩ : (p : ℤ) + 1 ∣ (p : ℤ) ^ b - 1 := by
    simpa only [sub_neg_eq_add, hNeg] using sub_dvd_pow_sub_pow (p : ℤ) (-1) b
  let Q : ℤ := (p : ℤ) ^ b - 2 * c
  have hpZ : Odd (p : ℤ) := by
    obtain ⟨j, hj⟩ := hp
    exact ⟨(j : ℤ), by exact_mod_cast hj⟩
  have hQOdd : Odd Q := by
    obtain ⟨w, hw⟩ := hpZ.pow (n := b)
    exact ⟨w - c, by dsimp [Q]; omega⟩
  have hCoprimeTwo : IsCoprime (2 : ℤ) Q := by
    obtain ⟨w, hw⟩ := hQOdd
    exact ⟨-w, 1, by omega⟩
  have hCoprime : IsCoprime ((2 : ℤ) ^ (k + 1)) Q := hCoprimeTwo.pow_left
  have hEqZ : 2 * (f : ℤ) = ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ b + 2 := by
    exact_mod_cast hEq
  rw [Nat.cast_sub hpPos, Nat.cast_one] at hEqZ
  have hFactor : 2 * (f : ℤ) = ((p : ℤ) + 1) * Q := calc
    _ = ((p : ℤ) - 1) * (p : ℤ) ^ b + 2 := hEqZ
    _ = ((p : ℤ) + 1) * (p : ℤ) ^ b - 2 * ((p : ℤ) ^ b - 1) := by ring
    _ = _ := by rw [hc]; dsimp [Q]; ring
  have hDivTwo : 2 ^ (k + 1) ∣ 2 * f := by
    rw [pow_succ, mul_comm ((2 : ℕ) ^ k) 2]
    exact mul_dvd_mul_left 2 hDvd
  have hDivZ : (2 : ℤ) ^ (k + 1) ∣ 2 * (f : ℤ) := by exact_mod_cast hDivTwo
  rw [hFactor] at hDivZ
  exact_mod_cast hCoprime.dvd_of_dvd_mul_right hDivZ

private theorem residue_table (j : Fin 16) :
    ((j.val * (2 * j.val + 1) ^ 1 + 1) % 16 = 0 → j.val = 13) ∧
    ((j.val * (2 * j.val + 1) ^ 3 + 1) % 16 = 0 → j.val = 5) := by
  fin_cases j <;> decide +kernel

/-- For an even exponent the exact exponent class modulo four fixes
the base modulo thirty-two. -/
private theorem twice_prime_even_exponent_base_class {p a f : ℕ} (hp : Odd p) (ha : 0 < a)
    (hEven : Even a) (hEq : 2 * f = (p - 1) * p ^ (a - 1) + 2)
    (hDvd : 16 ∣ f) :
    (a % 4 = 0 ∧ p % 32 = 11) ∨ (a % 4 = 2 ∧ p % 32 = 27) := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨u, hu⟩ := hEven
  obtain ⟨v, hv⟩ := Nat.even_mul_succ_self j
  have hSq : p ^ 2 = 8 * v + 1 := by
    rw [hj]
    linear_combination 4 * hv
  have hFourth : p ^ 4 ≡ 1 [MOD 16] := by
    have hValue : p ^ 4 = 16 * (4 * v ^ 2 + v) + 1 := by
      rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hSq]
      ring
    change p ^ 4 % 16 = 1
    rw [hValue]
    omega
  have hF : f = j * p ^ (a - 1) + 1 := by
    rw [show p - 1 = 2 * j by omega, Nat.mul_assoc] at hEq
    omega
  have hjMod : j ≡ j % 16 [MOD 16] := by simp [Nat.ModEq]
  have hpMod : p ≡ 2 * (j % 16) + 1 [MOD 16] := by
    rw [hj]
    exact (hjMod.mul_left 2).add_right 1
  have hResidue (t s : ℕ) (hb : a - 1 = 4 * t + s) :
      ((j % 16) * (2 * (j % 16) + 1) ^ s + 1) % 16 = 0 := by
    have hPow : p ^ (a - 1) ≡ p ^ s [MOD 16] := by
      rw [hb, pow_add, pow_mul]
      simpa using (hFourth.pow t).mul_right (p ^ s)
    have hCong : f ≡ j % 16 * (2 * (j % 16) + 1) ^ s + 1 [MOD 16] := by
      rw [hF]
      exact (hjMod.mul (hPow.trans (hpMod.pow s))).add_right 1
    change f % 16 = ((j % 16) * (2 * (j % 16) + 1) ^ s + 1) % 16 at hCong
    exact hCong.symm.trans (Nat.mod_eq_zero_of_dvd hDvd)
  let jj : Fin 16 := ⟨j % 16, Nat.mod_lt _ (by decide)⟩
  rcases (show a % 4 = 0 ∨ a % 4 = 2 by omega) with hz | ht
  · have hJ := (residue_table jj).2 (hResidue (a / 4 - 1) 3 (by omega))
    change j % 16 = 5 at hJ
    exact Or.inl ⟨hz, by omega⟩
  · have hJ := (residue_table jj).1 (hResidue (a / 4) 1 (by omega))
    change j % 16 = 13 at hJ
    exact Or.inr ⟨ht, by omega⟩


theorem even_unique (p k a b : ℕ) (hp : p % 8 = 3) (hk : 21 ≤ k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (oa : Even a) (ob : Even b)
    (ua : a ≤ 2^(k-14)) (ub : b ≤ 2^(k-14))
    (da : 2^(k+1) ∣ (p-1)*p^(a-1)+2)
    (db : 2^(k+1) ∣ (p-1)*p^(b-1)+2) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a hb ha ob oa ub ua db da (by omega)).symm
  by_contra hne
  have hd : 0 < b - a := by omega
  have he : Even (b - a) := (Nat.even_sub hab).mpr (iff_of_true ob oa)
  have hpow : 1 < p ^ (b - a) := Nat.one_lt_pow hd.ne' (by omega)
  have hmod : 1 ≡ p ^ (b - a) [MOD 2^k] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr da).mul_right (p ^ (b - a))
    rw [add_mul, zero_mul, mul_assoc, ← pow_add,
      show a - 1 + (b - a) = b - 1 by omega] at h
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
    rw [mul_one, ← pow_succ']
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
      ((Nat.modEq_zero_iff_dvd.mpr db).trans h.symm)
  have hv : k ≤ padicValNat 2 (p ^ (b - a) - 1) := by
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hpow.le).mp hmod
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      omega
    rw [hq, padicValNat.mul (by positivity) hq0, padicValNat.prime_pow]
    exact Nat.le_add_right _ _
  have hplus : padicValNat 2 (p + 1) < 3 := by
    by_contra! h
    have : 8 ∣ p + 1 := Nat.pow_dvd_of_le_of_pow_dvd h pow_padicValNat_dvd
    omega
  have hminus : padicValNat 2 (p - 1) < 2 := by
    by_contra! h
    have : 4 ∣ p - 1 := Nat.pow_dvd_of_le_of_pow_dvd h pow_padicValNat_dvd
    omega
  have hlte := padicValNat.pow_two_sub_one (x := p) (by omega) (by omega) hd.ne' he
  have hbig : 2^(k-14) ≤ b - a :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k - 14 ≤ padicValNat 2 (b - a) by omega)).trans
      (Nat.le_of_dvd hd pow_padicValNat_dvd)
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1.H1 := by
  intro h1 h2 p a hp hp4 ha ht
  let m := 2*p^a+1
  let k := m.primeFactors.card
  have hpodd := hp.odd_of_ne_two (by omega)
  obtain ⟨he,hk,hd⟩ := twice_prime_power_companion_structure hp hp4 ha ht.2
  change 21 ≤ k at hk
  have hn : 0 < 2^(k-20) := by positivity
  rcases Nat.even_or_odd a with ho | ho
  · have h16 : 16 ∣ m.totient := (Nat.pow_dvd_pow 2 (show 4 ≤ k by omega)).trans hd
    have hr := twice_prime_even_exponent_base_class hpodd ha ho he h16
    have hp11 : 11 ≤ p := by omega
    have hb : a ≤ 1+29*2^(k-20) := exponent_limit p a m 28 hp11 ha rfl he hk
      (le_trans (by decide : 20535420636635604398899200000 ≤ 11^28) (Nat.pow_le_pow_left hp11 28))
    have hdiv : 2^(k+1) ∣ (p-1)*p^(a-1)+2 := by
      rw [← he,pow_succ']; exact Nat.mul_dvd_mul_left 2 hd
    have hb' : 1+29*2^(k-20) ≤ 2^(k-14) := by
      rw [show k-14 = 6+(k-20) by omega, pow_add]; omega
    have ha2 : 2 ≤ a := by rw [Nat.even_iff] at ho; omega
    have hs : (∑ j ∈ (Icc 2 (1+29*2^(k-20))).filter
        (fun j : ℕ => j%2 = 0 ∧ 2^(k+1) ∣ (p-1)*p^(j-1)+2), j) = a := by
      rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha2,hb⟩, Nat.even_iff.mp ho, hdiv⟩)]
      intro i hi hi'
      obtain ⟨hi,hio,hid⟩ := mem_filter.mp hi
      exact (hi' (even_unique p k i a (by omega) hk (mem_Icc.mp hi).1 ha2
        (Nat.even_iff.mpr hio) ho ((mem_Icc.mp hi).2.trans hb') (hb.trans hb') hid hdiv)).elim
    have hh := h2 p k hp hp11 (by omega) hk
    dsimp only at hh
    rw [hs] at hh
    exact hh ha2 rfl he
  · have hsucc : 2^(k+1) ∣ p+1 := twice_prime_odd_exponent_succ_dvd hpodd ho he hd
    have hp2 : 2^(k+1) ≤ p+1 := Nat.le_of_dvd (by omega) hsucc
    have hpbig : 4194303 ≤ p := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 22 ≤ k+1 by omega)
      omega
    have hb : a ≤ 1+6*2^(k-20) := exponent_limit p a m 5 (by omega) ha rfl he hk
      (le_trans (by decide : 20535420636635604398899200000 ≤ 4194303^5) (Nat.pow_le_pow_left hpbig 5))
    have hlin : 2^20*(a-1) ≤ 3*(p+1) := by
      rw [show k+1 = 21+(k-20) by omega, pow_add] at hp2
      omega
    exact h1 p a hp hpbig ho hlin hk hsucc hb he

end OMA.R_oeis_a376337_R1_H2_R1_H1_R2
