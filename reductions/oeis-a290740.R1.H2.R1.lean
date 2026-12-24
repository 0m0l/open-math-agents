import OMAReductions.R_oeis_a290740_R1
import Mathlib

/-!
# Andrews on three triangular numbers, the strict comparison
-- Credit: @Cameron-Lyons with Codex

Write T for the number of ordered triangular representations and D for
A290735. We decompose T−D using the intermediate series in the proof
of the first step by @xor2k. The complete residue classes with m(m+1)<n
are given by a divisor sum over solutions of a quadratic congruence.
The remaining terms are a finite signed count of subsets of odd numbers.

H1 asks for an arithmetic bound on the first part. H2 asks for a
cancellation estimate on the second part. Neither mentions D or any
power series. We check the estimates needed through n=21 directly.
The two proposed bounds for n≥22 were tested externally through ten
million. They remain hypotheses in this file.
-/

namespace OMA.R_oeis_a290740_R1_H2_R1

section
open Finset

/- The signed Gaussian rows. The proof only uses their Pascal recurrence. -/
lemma signed_rows (q : ℂ) :
    ∃ A : ℕ → ℕ → ℂ, (∀ n, A n 0 = 1) ∧ (∀ j, A 0 (j+1) = 0) ∧
    ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j := by
  let A (n : ℕ) : ℕ → ℂ :=
    Nat.rec (motive := fun _ => ℕ → ℂ)
      (fun j => Nat.casesOn j 1 (fun _ => 0))
      (fun _ f j => Nat.casesOn j 1 (fun i => q^(i+1) * f (i+1) - f i)) n
  exact ⟨A, fun n => by cases n <;> rfl, fun _ => rfl, fun _ _ => rfl⟩

section Signed
lemma row_zero {q : ℂ} {A : ℕ → ℕ → ℂ}
  (hb : ∀ j, A 0 (j+1) = 0)
  (hc : ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j)
    : ∀ n j, n < j → A n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact hb j
  | succ n ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => rw [hc, ih (j+1) (by omega), ih j (by omega)]; ring

lemma row_lower {q : ℂ} {A : ℕ → ℕ → ℂ}
  (ha : ∀ n, A n 0 = 1) (hb : ∀ j, A 0 (j+1) = 0)
  (hc : ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j)
    (n j : ℕ) :
    (q^(j+1)-1) * A (n+1) (j+1) = (1-q^(n+1)) * A n j := by
  induction n generalizing j with
  | zero =>
    rw [hc, hb]
    cases j with
    | zero => rw [ha]; ring
    | succ j => rw [hb]; ring
  | succ n ih =>
    rw [hc]
    cases j with
    | zero =>
      have h := ih 0
      rw [ha] at h
      rw [ha]
      linear_combination q * h
    | succ j =>
      have h := hc n j
      linear_combination q^(j+1+1) * ih (j+1) - q * ih j - q*(1-q^(n+1)) * h

lemma row_side {q : ℂ} {A : ℕ → ℕ → ℂ}
  (ha : ∀ n, A n 0 = 1) (hb : ∀ j, A 0 (j+1) = 0)
  (hc : ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j)
    (n j : ℕ) :
    q^j * (q^(j+1)-1) * A n (j+1) = (q^j-q^n) * A n j := by
  cases n with
  | zero =>
    rw [hb]
    cases j with
    | zero => ring
    | succ j => rw [hb]; ring
  | succ n =>
    rw [mul_assoc, row_lower ha hb hc]
    cases j with
    | zero => rw [ha, ha]; ring
    | succ j =>
      linear_combination -row_lower ha hb hc n j - (1-q^(n+1)) * hc n j

lemma row_two {q : ℂ} {A : ℕ → ℕ → ℂ}
  (ha : ∀ n, A n 0 = 1) (hb : ∀ j, A 0 (j+1) = 0)
  (hc : ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j)
    (n : ℕ) :
    (∑ j ∈ range (n+2+1), A (n+2) j) =
      (1-q^(n+1)) * (∑ j ∈ range (n+1), A n j) := by
  rw [sum_range_succ', ha]
  simp_rw [hc (n+1)]
  rw [sum_sub_distrib, sum_range_succ (fun j => q^(j+1) * A (n+1) (j+1)),
    row_zero hb hc (n+1) (n+1+1) (by omega), mul_zero, add_zero, sum_range_succ' (A (n+1)), ha,
    mul_sum]
  have he := sum_congr (s₁ := range (n+1)) rfl (fun j _ => row_lower ha hb hc n j)
  simp only [sub_mul, one_mul, sum_sub_distrib] at he ⊢
  linear_combination he

lemma row_product {q : ℂ} {A : ℕ → ℕ → ℂ}
  (ha : ∀ n, A n 0 = 1) (hb : ∀ j, A 0 (j+1) = 0)
  (hc : ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j)
    (m : ℕ) :
    (∑ j ∈ range (2*m+1), A (2*m) j) = ∏ j ∈ range m, (1-q^(2*j+1)) := by
  induction m with
  | zero => simp [ha]
  | succ m ih =>
    rw [Nat.mul_succ, row_two ha hb hc, ih, prod_range_succ, mul_comm]

lemma final_row {q : ℂ} {A : ℕ → ℕ → ℂ}
  (ha : ∀ n, A n 0 = 1) (hb : ∀ j, A 0 (j+1) = 0)
  (hc : ∀ n j, A (n+1) (j+1) = q^(j+1) * A n (j+1) - A n j)
    (m : ℕ) (hq : IsPrimitiveRoot q (2*m+1)) (j : ℕ)
    (hj : j+1 < 2*m+1) : q^(j+1) * A (2*m) (j+1) = A (2*m) j := by
  have hne : q^(j+1)-1 ≠ 0 := sub_ne_zero.mpr fun e =>
    (Nat.not_le.mpr hj) (Nat.le_of_dvd (by omega) ((hq.pow_eq_one_iff_dvd _).mp e))
  apply mul_left_cancel₀ hne
  have hx := hq.pow_eq_one
  rw [pow_succ] at hx
  linear_combination q * row_side ha hb hc (2*m) j - A (2*m) j * hx

end Signed

/-- The odd Euler product at the inverse square of a primitive root. -/
lemma odd_at_primitive (m : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z (2*m+1)) :
    (∏ j ∈ range m, (1-((z^2)⁻¹)^(2*j+1))) =
      ∑ k ∈ range (2*m+1), z^(k*(k+1)) := by
  let q := (z^2)⁻¹
  have hq : IsPrimitiveRoot q (2*m+1) :=
    (hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr ⟨m, rfl⟩)).inv
  obtain ⟨A,ha,hb,hc⟩ := signed_rows q
  change (∏ j ∈ range m, (1-q^(2*j+1))) = _
  rw [← row_product ha hb hc]
  apply sum_congr rfl
  intro k hk
  replace hk := mem_range.mp hk
  induction k with
  | zero => simp [ha]
  | succ k ih =>
    have h := final_row ha hb hc m hq k hk
    rw [ih (by omega)] at h
    dsimp [q] at h
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero (by omega))))] at h
    rw [h, ← pow_mul, ← pow_add, show 2*(k+1)+k*(k+1)=(k+1)*(k+1+1) by ring]
end

section
open Finset Polynomial

/- The finite roots-of-unity filter, with an optional multiplier on the
frequency. We use 1 for the square counts and 2 for the signed subsets. -/
lemma primitive_average {h : ℕ} (hh : 0 < h) {ω : ℂ}
    (hω : IsPrimitiveRoot ω h) (a b : ℕ) :
    (∑ j ∈ range h, (ω^a * (ω^b)⁻¹)^j) =
      if a % h = b % h then (h : ℂ) else 0 := by
  have hn := hω.ne_zero hh.ne'
  have hn' := pow_ne_zero b hn
  have eq : ω^a * (ω^b)⁻¹ = 1 ↔ a % h = b % h := by
    rw [mul_inv_eq_one₀ hn']
    have reduce (k : ℕ) : ω ^ (k % h) = ω ^ k :=
      pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hω.pow_eq_one
    constructor
    · intro e
      apply hω.pow_inj (Nat.mod_lt _ hh) (Nat.mod_lt _ hh)
      rw [reduce, reduce, e]
    · intro e
      calc ω^a = ω^(a%h) := (reduce a).symm
           _ = ω^b := by rw [e, reduce]
  split
  next he => simp [(eq.mpr he)]
  next he =>
    rw [geom_sum_eq (mt eq.mp he), mul_pow, inv_pow,
      ← pow_mul, Nat.mul_comm a h, pow_mul, hω.pow_eq_one,
      ← pow_mul, Nat.mul_comm b h, pow_mul, hω.pow_eq_one]
    simp

lemma root_filter {h : ℕ} (hh : 0 < h) (c : ℕ) (hc : c.Coprime h) (a b : ℕ) :
    (∑ z ∈ nthRootsFinset h (1 : ℂ), z^(c*a) * (z^(c*b))⁻¹) =
      if a%h = b%h then (h : ℂ) else 0 := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / h)
  have hω : IsPrimitiveRoot ω h := Complex.isPrimitiveRoot_exp h hh.ne'
  have : NeZero h := ⟨hh.ne'⟩
  rw [← primitive_average hh (hω.pow_of_coprime c hc) a b]
  symm
  refine sum_bij (fun i _ => ω^i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_nthRootsFinset hh, ← pow_mul, Nat.mul_comm i h, pow_mul,
      hω.pow_eq_one, one_pow]
  · intro i hi j hj e
    exact hω.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  · intro z hz
    obtain ⟨i,hi,e⟩ := hω.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hh _).mp hz)
    exact ⟨i,mem_range.mpr hi,e⟩
  · intro i _
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul, ← pow_mul, Nat.mul_comm i (c*a), Nat.mul_comm i (c*b), Nat.mul_assoc, Nat.mul_assoc]

lemma root_count {h : ℕ} (hh : 0 < h) (n : ℕ) :
    (∑ z ∈ nthRootsFinset h (1 : ℂ), ∑ k ∈ range h, z^(2*n+1+k*(k+1))) =
      (h : ℂ) * (((range h).filter (fun k => h ∣ 2*n+1+k*(k+1))).card : ℂ) := by
  rw [sum_comm, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k _
  have hf := root_filter hh 1 (Nat.coprime_one_left _) (2*n+1+k*(k+1)) 0
  by_cases he : (2*n+1+k*(k+1)) % h = 0 <;>
    simpa [Nat.dvd_iff_mod_eq_zero, he] using hf

lemma repeat_phase {d h : ℕ} (hd : 0 < d) (hdh : d ∣ h)
    (n : ℕ) {z : ℂ} (hz : z^d = 1) :
    (∑ k ∈ range h, z^(2*n+1+k*(k+1))) =
    (h : ℂ) / d * (∑ k ∈ range d, z^(2*n+1+k*(k+1))) := by
  let w (k : ℕ) := z^(2*n+1+k*(k+1))
  have hp (k j : ℕ) : w (j*d+k) = w k := by
    unfold w
    rw [show 2*n+1+(j*d+k)*(j*d+k+1) =
      2*n+1+k*(k+1) + d*(j*(j*d+2*k+1)) by ring,
      pow_add, pow_mul, hz, one_pow, mul_one]
  have e (j : ℕ) : (∑ k ∈ range (j*d), w k) = j * (∑ k ∈ range d, w k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp_rw [hp]
      push_cast
      ring
  obtain ⟨j,rfl⟩ := hdh
  rw [Nat.mul_comm d j, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)]
  exact e j

lemma roots_by_order {h : ℕ} (f : ℂ → ℂ) :
    (∑ z ∈ nthRootsFinset h (1 : ℂ), f z) =
      ∑ d ∈ h.divisors, ∑ z ∈ primitiveRoots d ℂ, f z := by
  classical
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  exact sum_biUnion (fun _ _ _ _ e => IsPrimitiveRoot.disjoint e)
end

section
open Finset Polynomial

lemma subset_expansion {R : Type} [CommRing R] (m : ℕ) (q : R) :
    q^(3*m+1) * (∏ i ∈ range m, (1-q^(2*i+1))) =
      ∑ B ∈ (range m).powerset,
        (-1 : R)^B.card * q^(3*m+1+∑ i ∈ B, (2*i+1)) := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (q^_)]
  rw [prod_one_add, mul_sum]
  apply sum_congr rfl
  intro B _
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, pow_add]
  ring

lemma subset_filter (m n : ℕ) :
    (∑ z ∈ nthRootsFinset (2*m+1) (1 : ℂ),
      z^(2*n) * (((z^2)⁻¹)^(3*m+1) * ∏ i ∈ range m, (1 - ((z^2)⁻¹)^(2*i+1)))) =
      ((2*m+1 : ℕ) : ℂ) *
        (∑ B ∈ (range m).powerset,
          if n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
          then (-1:ℚ)^B.card else 0 : ℚ) := by
  have hc : Nat.Coprime 2 (2*m+1) := Nat.coprime_two_left.mpr ⟨m,rfl⟩
  simp_rw [subset_expansion, mul_sum]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro B _
  let w := 3*m+1+∑ i ∈ B, (2*i+1)
  change (∑ z ∈ nthRootsFinset (2*m+1) (1 : ℂ),
    z^(2*n) * ((-1:ℂ)^B.card * ((z^2)⁻¹)^w)) = _
  simp_rw [inv_pow, ← pow_mul, mul_left_comm _ ((-1:ℂ)^B.card)]
  rw [← mul_sum, root_filter (by omega) 2 hc]
  dsimp only [w]
  split <;> push_cast <;> ring

lemma primitive_only (m n : ℕ) :
    (∑ z ∈ nthRootsFinset (2*m+1) (1 : ℂ),
      z^(2*n) * (((z^2)⁻¹)^(3*m+1) * ∏ i ∈ range m, (1 - ((z^2)⁻¹)^(2*i+1)))) =
    ∑ z ∈ primitiveRoots (2*m+1) ℂ, ∑ k ∈ range (2*m+1), z^(2*n+1+k*(k+1)) := by
  classical
  rw [roots_by_order, sum_eq_single_of_mem (2*m+1) (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)]
  · refine sum_congr rfl ?_
    intro z hz
    have hp := isPrimitiveRoot_of_mem_primitiveRoots hz
    have one : ((z^2)⁻¹)^(3*m+1) = z := by
      rw [inv_pow, ← pow_mul]
      have hy : z^(2*(3*m+1))*z=1 := by
        rw [← pow_succ, show 2*(3*m+1)+1=(2*m+1)*3 by ring, pow_mul, hp.pow_eq_one, one_pow]
      exact inv_eq_of_mul_eq_one_right hy
    rw [one, ← mul_assoc, ← pow_succ, odd_at_primitive m hp, mul_sum]
    exact sum_congr rfl fun k _ => (pow_add z _ _).symm
  · intro d hd hne
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hle := Nat.le_of_dvd (by omega : 0 < 2*m+1) hdiv
    have ho : Odd (2*m+1) := ⟨m,rfl⟩
    obtain ⟨t,rfl⟩ := ho.of_dvd_nat hdiv
    refine sum_eq_zero fun z hz => ?_
    have hp := isPrimitiveRoot_of_mem_primitiveRoots hz
    have e : (∏ i ∈ range m, (1 - ((z^2)⁻¹)^(2*i+1))) = 0 := by
      refine prod_eq_zero (mem_range.mpr (show t < m by omega)) ?_
      rw [inv_pow, ← pow_mul, Nat.mul_comm 2 (2*t+1), pow_mul,
        hp.pow_eq_one, one_pow, inv_one, sub_self]
    rw [e, mul_zero, mul_zero]

lemma sum_over_divisors (n : ℕ) (f : ℕ → ℚ)
    (hf : ∀ m : ℕ, f (2*m+1) =
      (∑ B ∈ (range m).powerset,
        if n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
        then (-1:ℚ)^B.card else 0)) (h : ℕ) (ho : Odd h) :
    ∑ d ∈ h.divisors, f d =
      (((range h).filter (fun k => h ∣ 2*n+1+k*(k+1))).card : ℚ) := by
  have hh : 0 < h := ho.pos
  apply (Rat.cast_injective (α := ℂ))
  apply mul_left_cancel₀ (show (h:ℂ) ≠ 0 by exact_mod_cast hh.ne')
  push_cast
  rw [← root_count hh n, roots_by_order, mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hdpos := Nat.pos_of_dvd_of_pos hdiv hh
  have prim : (d:ℂ) * f d =
      ∑ z ∈ primitiveRoots d ℂ, ∑ k ∈ range d, z^(2*n+1+k*(k+1)) := by
    obtain ⟨m,rfl⟩ := ho.of_dvd_nat hdiv
    rw [hf, ← subset_filter, primitive_only]
  have fact : (h:ℂ) * f d = (h:ℂ) / d * ((d:ℂ)*f d) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hdpos.ne' : (d:ℂ) ≠ 0)]
  rw [fact, prim, mul_sum]
  refine sum_congr rfl ?_
  intro z hz
  exact (repeat_phase hdpos hdiv n (isPrimitiveRoot_of_mem_primitiveRoots hz).pow_eq_one).symm
end

section
open Finset PowerSeries

lemma weighted_geometric (n s h : ℕ) (hh : 0 < h) :
    coeff n ((X : PowerSeries ℚ)^s * (1-X^h)⁻¹) =
      if s ≤ n ∧ n%h = s%h then (1:ℚ) else 0 := by
  let B : PowerSeries ℚ := X^s * (1-X^h)⁻¹
  have recB : B = X^s + X^h*B := by
    have e : (1-X^h)*B = (X:PowerSeries ℚ)^s := by
      dsimp only [B]
      rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [hh.ne']), mul_one]
    rw [sub_mul, one_mul] at e
    exact sub_eq_iff_eq_add.mp e
  change coeff n B = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [recB, map_add, coeff_X_pow, coeff_X_pow_mul']
    by_cases hn : h ≤ n
    · have he : (n-h) % h = n % h := by
        calc
          _ = (n-h+h)%h := (Nat.add_mod_right (n-h) h).symm
          _ = _ := by rw [Nat.sub_add_cancel hn]
      rw [if_pos hn, ih (n-h) (by omega), he]
      by_cases hcong : n%h = s%h
      · have hc : s ≡ n [MOD h] := hcong.symm
        have hm := hc.add_le_of_lt
        split_ifs <;> first | ring1 | omega
      · have hne : n ≠ s := by rintro rfl; exact hcong rfl
        simp [hcong, hne]
    · rw [if_neg hn, add_zero]
      have eq : s ≤ n ∧ n%h = s%h ↔ n = s := by
        constructor
        · rintro ⟨hs,e⟩
          rw [Nat.mod_eq_of_lt (by omega : n < h), Nat.mod_eq_of_lt (by omega : s < h)] at e
          exact e
        · rintro rfl; exact ⟨le_rfl,rfl⟩
      exact if_congr eq.symm rfl rfl

lemma signed_coefficient (n m : ℕ) :
    coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹) =
    ∑ B ∈ (range m).powerset,
      if 3*m+1+(∑ i ∈ B, (2*i+1)) ≤ n ∧
        n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
      then (-1:ℚ)^B.card else 0 := by
  rw [subset_expansion, sum_mul, map_sum]
  apply sum_congr rfl
  intro B _
  rw [mul_assoc]
  have scale (k : ℕ) (Y : PowerSeries ℚ) :
      coeff n ((-1:PowerSeries ℚ)^k * Y) = (-1:ℚ)^k * coeff n Y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, neg_one_mul, map_neg, ih, pow_succ', mul_assoc, neg_one_mul]
  rw [scale, weighted_geometric _ _ _ (by omega)]
  split <;> simp

lemma profile_bound (m : ℕ) (B : Finset ℕ) (hb : B ⊆ range m) :
    (∑ i ∈ B, (2*i+1)) ≤ m*m := by
  have all (j : ℕ) : (∑ i ∈ range j, (2*i+1)) = j*j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih]; ring
  exact le_trans (sum_le_sum_of_subset hb) (all m).le

lemma stable_weight (n m : ℕ) (hm : m*(m+1) < n) :
    coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹) =
    ∑ B ∈ (range m).powerset,
      if n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
      then (-1:ℚ)^B.card else 0 := by
  rw [signed_coefficient]
  refine sum_congr rfl ?_
  intro B hb
  have bs := profile_bound m B (mem_powerset.mp hb)
  have ht : 3*m+1+(∑ i ∈ B, (2*i+1)) < n + (2*m+1) := by
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  refine if_congr (and_iff_right_of_imp fun he => ?_) rfl rfl
  exact Nat.ModEq.le_of_lt_add (Eq.symm he) ht
end

section
open Finset PowerSeries

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma check_twenty_one : ∀ v : Fin 22,
    let n := v.val
    let r := range (min 7 (n+1))
    let tr := fun i : ℕ => i*(i+1)/2
    2 ≤ n →
    (2:ℤ) * (∑ m ∈ r, ∑ B ∈ (range m).powerset,
        if 3*m+1+(∑ i ∈ B, (2*i+1)) ≤ n ∧
          n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
        then (-1:ℤ)^B.card else 0) <
      (((r ×ˢ (r ×ˢ r)).filter
        (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card : ℤ) := by
  decide +kernel
end

section
open Finset PowerSeries

/-- A quadratic representation estimate. The divisor sums determine the odd
entries of f uniquely. There are no partition functions in this assertion. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 ≤ n →
    let tr := fun j : ℕ => j*(j+1)/2
    let r := range (n+1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
    ∀ f : ℕ → ℚ,
      (∀ h : ℕ, Odd h →
        (∑ d ∈ h.divisors, f d) =
          (((range h).filter (fun k => h ∣ 2*n+1+k*(k+1))).card : ℚ)) →
      7 * (∑ m ∈ r.filter (fun m => m*(m+1) < n), f (2*m+1)) ≤ 2 * (T : ℚ)

/-- A signed count of subsets of the odd numbers up to 2m−1. Only incomplete
residue classes contribute here, beyond the stable arithmetic range. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 ≤ n →
    let tr := fun j : ℕ => j*(j+1)/2
    let r := range (n+1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
    14 * (∑ m ∈ r.filter (fun m => n ≤ m*(m+1) ∧ 3*m+1 ≤ n),
      ∑ B ∈ (range m).powerset,
        if 3*m+1+(∑ i ∈ B, (2*i+1)) ≤ n ∧
          n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
        then (-1:ℚ)^B.card else 0) < 3 * (T : ℚ)

lemma zero_weight (n m : ℕ) (hm : n < 3*m+1) :
    coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹) = 0 := by
  rw [mul_assoc, coeff_X_pow_mul', if_neg hm.not_ge]

lemma initial_estimate (n : ℕ) (hl : 2 ≤ n) (hn : n < 22) :
    let tr := fun j : ℕ => j*(j+1)/2
    let r := range (n+1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
    2 * (∑ m ∈ r, coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹)) < (T : ℚ) := by
  intro tr r T
  let s := range (min 7 (n+1))
  let U := ((s ×ˢ (s ×ˢ s)).filter
      (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
  have sub : s ⊆ r := range_mono (min_le_right _ _)
  have hU : U ≤ T := card_le_card (filter_subset_filter _ (product_subset_product sub
      (product_subset_product sub sub)))
  let W (m : ℕ) := coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹)
  have trunc : ∑ m ∈ r, W m = ∑ m ∈ s, W m := by
    symm
    refine sum_subset sub ?_
    intro m hm hms
    dsimp only [s, r] at hm hms
    simp only [mem_range] at hm hms
    exact zero_weight n m (by omega)
  have bound :
      (2:ℤ) * (∑ m ∈ s, ∑ B ∈ (range m).powerset,
        if 3*m+1+(∑ i ∈ B, (2*i+1)) ≤ n ∧
          n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1)
        then (-1:ℤ)^B.card else 0) < (U:ℤ) := check_twenty_one ⟨n,hn⟩ hl
  have e := (Int.cast_lt (R := ℚ)).mpr bound
  push_cast at e
  change 2 * (∑ m ∈ r, W m) < (T : ℚ)
  rw [trunc]
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr hU)
  dsimp only [W]
  simp_rw [signed_coefficient]
  exact e

lemma partition_estimate (he : H1) (hl : H2) (n : ℕ) (hn : 2 ≤ n) :
    let tr := fun j : ℕ => j*(j+1)/2
    let r := range (n+1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
    2 * (∑ m ∈ r, coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹)) < (T : ℚ) := by
  by_cases h : n < 22
  · exact initial_estimate n hn h
  intro tr r T
  let W (m : ℕ) := coeff n ((X : PowerSeries ℚ)^(3*m+1) *
      (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹)
  let f (d : ℕ) := ∑ B ∈ (range (d/2)).powerset,
    if n%d = (3*(d/2)+1+∑ i ∈ B, (2*i+1))%d then (-1:ℚ)^B.card else 0
  have hf (m : ℕ) : f (2*m+1) = ∑ B ∈ (range m).powerset,
      if n%(2*m+1) = (3*m+1+∑ i ∈ B, (2*i+1))%(2*m+1) then (-1:ℚ)^B.card else 0 := by
    dsimp only [f]
    rw [show (2*m+1)/2=m by omega]
  let a := r.filter (fun m => m*(m+1) < n)
  let b := r.filter (fun m => ¬m*(m+1) < n)
  let c := r.filter (fun m => n ≤ m*(m+1) ∧ 3*m+1 ≤ n)
  have early : 7 * (∑ m ∈ a, W m) ≤ 2 * (T:ℚ) := by
    have heq : ∑ m ∈ a, W m = ∑ m ∈ a, f (2*m+1) := by
      refine sum_congr rfl ?_
      intro m hm
      rw [hf]
      exact stable_weight n m (mem_filter.mp hm).2
    rw [heq]
    exact he n (le_of_not_gt h) f (sum_over_divisors n f hf)
  have late : 14 * (∑ m ∈ b, W m) < 3 * (T:ℚ) := by
    have sub : c ⊆ b := by
      intro m hm
      obtain ⟨hr,hm',_⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hr,not_lt.mpr hm'⟩
    have heq : ∑ m ∈ c, W m = ∑ m ∈ b, W m := by
      refine sum_subset sub ?_
      intro m hm hc
      obtain ⟨hr,hb⟩ := mem_filter.mp hm
      exact zero_weight n m (lt_of_not_ge fun hle =>
          hc (mem_filter.mpr ⟨hr,not_lt.mp hb,hle⟩))
    rw [← heq]
    dsimp only [W]
    simp_rw [signed_coefficient]
    exact hl n (le_of_not_gt h)
  have split : (∑ m ∈ a, W m) + (∑ m ∈ b, W m) = ∑ m ∈ r, W m :=
    sum_filter_add_sum_filter_not _ _ _
  change 2 * (∑ m ∈ r, W m) < (T:ℚ)
  linarith only [early, late, split]
end

section
open OMA.S_oeis_a290740 PowerSeries Finset
open scoped BigOperators

-- Credit: @xor2k for the parent identity, with the finite q-binomial argument
-- of oeis-a355870 and the truncation method of oeis-a264595.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/oeis-a290740.R1.H1.lean (via LTS Wiki)
-- We use the intermediate expression before expanding the false theta series.
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma analytic_bridge :
    ∀ n : ℕ, A290735 n +
      PowerSeries.coeff n (∑ m ∈ range (n+1),
        (X : PowerSeries ℚ)^(3*m+1) *
          (∏ j ∈ range m, (1 - X^(2*j+1))) * (1-X^(2*m+1))⁻¹) =
      (((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter
        (fun p => p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2 = n)).card : ℚ) := by
  classical
  let gb (q : (PowerSeries ℚ)) (n : ℕ) : ℕ → (PowerSeries ℚ) :=
    Nat.rec (motive := fun _ => ℕ → (PowerSeries ℚ))
      (fun j => Nat.casesOn j 1 (fun _ => 0))
      (fun _ f j => Nat.casesOn j 1 (fun i => f i + q ^ (i+1) * f (i+1))) n
  have gb_zero (q : (PowerSeries ℚ)) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

  have gb_succ (q : (PowerSeries ℚ)) (N j : ℕ) :
      gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

  have gb_eq_zero (q : (PowerSeries ℚ)) : ∀ N j : ℕ, N < j → gb q N j = 0 := by
    intro N
    induction N with
    | zero => intro j h; cases j <;> first | omega | rfl
    | succ N ih =>
      intro j h
      cases j with
      | zero => omega
      | succ j =>
        rw [gb_succ, ih j (by omega), ih (j+1) (by omega)]
        simp
  have tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
    rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

  have tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

  /- The q-binomial theorem. -/
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/oeis-a290740.R1.H1.lean#L46-L79 (via LTS Wiki)
  have qbinom (q : (PowerSeries ℚ)) : ∀ (N : ℕ) (a t : (PowerSeries ℚ)),
      ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
    intro N
    induction N with
    | zero => intro a t; simp [gb_zero]
    | succ N ih =>
      intro a t
      have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
        (-1 : (PowerSeries ℚ)) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
      have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
        (-1 : (PowerSeries ℚ)) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
      rw [h1] at h2
      simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
        zero_add] at h2
      have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
      rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
      simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
      have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          (-1 : (PowerSeries ℚ)) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
              (a - t * q ^ (0 + 1)) -
            (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
              a ^ p.1 * t ^ (p.2 + 1) =
          (-1 : (PowerSeries ℚ)) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
            (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
              a ^ p.1 * (t * q) ^ (p.2 + 1) := by
        intro p _
        rw [gb_succ, tri_succ]
        ring
      have key2 := Finset.sum_congr rfl key
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
      simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
      linear_combination key2 + h2

  /- The finite product `(q;q)_k`. -/
  let P {R : Type} [CommRing R] (q : R) (k : ℕ) : R := ∏ j ∈ Finset.range k, (1 - q ^ (j+1))
  have P_succ (q : (PowerSeries ℚ)) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
    Finset.prod_range_succ _ _

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/oeis-a355870.lean#L95-L114 (via LTS Wiki)
  have gb_prod (q : (PowerSeries ℚ)) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N := by
    intro N
    induction N with
    | zero =>
      intro j r h
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
      simp [gb_zero, P]
    | succ N ih =>
      intro j r h
      cases j with
      | zero =>
        obtain rfl : r = N + 1 := by omega
        simp [gb_zero, P]
      | succ j =>
        cases r with
        | zero =>
          have hn : N = j := by omega
          subst N
          change gb q (j+1) (j+1) * P q (j+1) * P q 0 = P q (j+1)
          have h1 := ih j 0 (by omega)
          rw [gb_succ q j j, gb_eq_zero q j (j+1) (by omega), P_succ q j]
          linear_combination (1 - q ^ (j + 1)) * h1
        | succ r =>
          obtain rfl : N = j + r + 1 := by omega
          have h1 := ih j (r+1) (by omega)
          have h2 := ih (j+1) r (by omega)
          rw [P_succ q r] at h1
          rw [P_succ q j] at h2
          change gb q (j+r+1+1) (j+1) * P q (j+1) * P q (r+1) = P q (j+r+1+1)
          rw [gb_succ q (j+r+1) j, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
          linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2

  let oddProd {R : Type} [CommRing R] (q : R) (n : ℕ) : R :=
    ∏ j ∈ range n, (1 - q ^ (2*j+1))

  let evenProd {R : Type} [CommRing R] (q : R) (n : ℕ) : R := P (q^2) n

  have odd_succ {R : Type} [CommRing R] (q : R) (n : ℕ) :
      oddProd q (n+1) = oddProd q n * (1-q^(2*n+1)) :=
    prod_range_succ _ _

  have even_eq {R : Type} [CommRing R] (q : R) (n : ℕ) :
      evenProd q n = ∏ j ∈ range n, (1 - q ^ (2*(j+1))) := by simp [evenProd, P, pow_mul]

  have cc_gap {k : ℕ} (hk : k ≠ 0) : constantCoeff (1-(X : PowerSeries ℚ)^k) = 1 := by simp [hk]
  have cc_gap_odd (k : ℕ) : constantCoeff (1-(X : PowerSeries ℚ)^(2*k+1)) = 1 := cc_gap (by omega)
  have cc_odd (k : ℕ) : constantCoeff (oddProd (X : PowerSeries ℚ) k) = 1 := by simp [oddProd]
  have cc_even (k : ℕ) : constantCoeff (evenProd (X : PowerSeries ℚ) k) = 1 := by simp [even_eq]
  have cc_P (k : ℕ) : constantCoeff (P (X : PowerSeries ℚ) k) = 1 := by simp [P]

  have mul_inv_cc {s : (PowerSeries ℚ)} (h : constantCoeff s = 1) : s * s⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [h]; exact one_ne_zero)

  have inv_mul_cc {s : (PowerSeries ℚ)} (h : constantCoeff s = 1) : s⁻¹ * s = 1 := by
    rw [mul_comm, mul_inv_cc h]

  -- Truncation by powers of X, as in oeis-a264595.
  let π (n : ℕ) : (PowerSeries ℚ) →+* (PowerSeries ℚ) ⧸ Ideal.span {(X : PowerSeries ℚ)^(n+1)} :=
    Ideal.Quotient.mk _

  have coeff_of_trunc {n : ℕ} {a b : (PowerSeries ℚ)} (h : π n a = π n b) :
      coeff n a = coeff n b := by
    unfold π at h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
    have hh := h n (Nat.lt_succ_self _)
    simpa only [map_sub, sub_eq_zero] using hh

  have trunc_pow_zero {n e : ℕ} (h : n < e) : π n ((X : PowerSeries ℚ)^e) = 0 := by
    unfold π
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (by omega)

  have trunc_gap {n e : ℕ} (h : n < e) : π n (1-(X : PowerSeries ℚ)^e) = 1 := by
    rw [map_sub, map_one, trunc_pow_zero h, sub_zero]

  have trunc_prod_stable (n : ℕ) (d : ℕ → ℕ) {a b : ℕ} (h : a ≤ b)
      (hd : ∀ j, a ≤ j → n < d j) :
      π n (∏ j ∈ range b, (1-(X : PowerSeries ℚ)^(d j))) = π n (∏ j ∈ range a, (1-(X : PowerSeries ℚ)^(d j))) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [prod_range_add, map_mul, map_prod (π n)]
    have he : ∏ j ∈ range k, π n (1-(X : PowerSeries ℚ)^(d (a+j))) = 1 :=
      prod_eq_one fun j _ => trunc_gap (hd _ (by omega))
    rw [map_prod, he, mul_one]

  have trunc_odd {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) :
      π n (oddProd (X : PowerSeries ℚ) a) = π n (oddProd (X : PowerSeries ℚ) b) := by
    unfold oddProd
    rw [trunc_prod_stable n _ ha (fun _ _ => by omega),
      trunc_prod_stable n _ hb (fun _ _ => by omega)]

  have trunc_even {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) :
      π n (evenProd (X : PowerSeries ℚ) a) = π n (evenProd (X : PowerSeries ℚ) b) := by
    rw [even_eq, even_eq, trunc_prod_stable n _ ha (fun _ _ => by omega),
      trunc_prod_stable n _ hb (fun _ _ => by omega)]

  have trunc_P {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) : π n (P (X : PowerSeries ℚ) a) = π n (P (X : PowerSeries ℚ) b) := by
    unfold P
    rw [trunc_prod_stable n _ ha (fun _ _ => by omega),
      trunc_prod_stable n _ hb (fun _ _ => by omega)]

  have trunc_inv {n : ℕ} {a b : (PowerSeries ℚ)} (ha : constantCoeff a = 1)
      (hb : constantCoeff b = 1) (h : π n a = π n b) : π n a⁻¹ = π n b⁻¹ := by
    have h₁ := congrArg (π n) (inv_mul_cc ha)
    have h₂ := congrArg (π n) (mul_inv_cc hb)
    simp only [map_mul, map_one, h] at h₁ h₂
    calc
      π n a⁻¹ = π n a⁻¹ * (π n b * π n b⁻¹) := by rw [h₂, mul_one]
      _ = π n b⁻¹ := by rw [← mul_assoc, h₁, one_mul]

  have truncate_sum (n a b : ℕ) (f : ℕ → (PowerSeries ℚ)) (h : a ≤ b)
      (hf : ∀ j, a ≤ j → π n (f j) = 0) :
      π n (∑ j ∈ range b, f j) = π n (∑ j ∈ range a, f j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add, map_add, map_sum (π n)]
    simp [hf]

  let tri (j : ℕ) : ℕ := j*(j+1)/2

  have le_tri (j : ℕ) : j ≤ tri j := by
    unfold tri
    have ht := tri_two j
    nlinarith [Nat.le_mul_self j]

  let psi (N : ℕ) : (PowerSeries ℚ) := ∑ j ∈ range N, (X : PowerSeries ℚ)^(tri j)

  have triple_coeff (n : ℕ) :
      coeff n (psi (n+1)^3) =
        (((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter
             (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card : ℚ) := by
    classical
    unfold psi
    rw [show (3 : ℕ) = 1+(1+1) by decide, pow_add, pow_add, pow_one]
    simp only [sum_mul, mul_sum, ← pow_add, map_sum, coeff_X_pow]
    rw [card_filter]
    push_cast
    simp only [sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    have he : n = tri k + (tri j + tri i) ↔ tri i + tri j + tri k = n := by omega
    exact if_congr he rfl rfl

  let tailTerm (j : ℕ) : (PowerSeries ℚ) := (X : PowerSeries ℚ)^(3*j+1) * oddProd (X : PowerSeries ℚ) j * (1-(X : PowerSeries ℚ)^(2*j+1))⁻¹


  let gapProd (q : (FractionRing (PowerSeries ℚ))) (g n : ℕ) : (FractionRing (PowerSeries ℚ)) :=
    ∏ j ∈ range n, (1-q^(g+2*j))

  have gap_odd (q : (FractionRing (PowerSeries ℚ))) (n : ℕ) : gapProd q 1 n = oddProd q n := by
    simp [gapProd, oddProd, add_comm]

  have gap_even (q : (FractionRing (PowerSeries ℚ))) (n : ℕ) : gapProd q 2 n = evenProd q n := by
    simp_rw [gapProd, even_eq, show ∀ j : ℕ, 2+2*j=2*(j+1) by intro j; ring]

  have gap_odd_tail (q : (FractionRing (PowerSeries ℚ))) (l N : ℕ) :
      oddProd q (l+N) = oddProd q l * gapProd q (2*l+1) N := by
    unfold oddProd gapProd
    rw [prod_range_add]
    congr 1
    apply prod_congr rfl
    intro j _
    congr 2
    omega

  have pow_product_sub_left (q : (FractionRing (PowerSeries ℚ))) (A c g m : ℕ)
      (h : ∀ j < m, A = 2*j+c+(g+2*(m-1-j))) :
      (∏ j ∈ range m, (q^A-q^(2*j+c))) =
        (-1)^m * q^(m*(m-1)+c*m) * gapProd q g m := by
    have hh (j : ℕ) (hj : j ∈ range m) :
        q^A-q^(2*j+c) = (-1)*q^(2*j+c)*(1-q^(g+2*(m-1-j))) := by
      rw [h j (mem_range.mp hj), pow_add]
      ring
    rw [prod_congr rfl hh, prod_mul_distrib, prod_mul_distrib, prod_const,
      card_range, prod_pow_eq_pow_sum, prod_range_reflect (fun j => 1-q^(g+2*j))]
    have hs : ∑ j ∈ range m, (2*j+c) = m*(m-1)+c*m := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_comm 2,
        sum_range_id_mul_two]
      simp [mul_comm]
    rw [hs]

  have pow_product_sub_right (q : (FractionRing (PowerSeries ℚ))) (A g m : ℕ) :
      (∏ j ∈ range m, (q^A-q^(A+(g+2*j)))) = q^(A*m)*gapProd q g m := by
    have hh (j : ℕ) : q^A-q^(A+(g+2*j)) = q^A*(1-q^(g+2*j)) := by
      rw [pow_add, mul_sub, mul_one]
    simp_rw [hh, gapProd]
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul]

  have gap_nonzero (q : (FractionRing (PowerSeries ℚ))) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) {k : ℕ} (hk : k ≠ 0) :
      1-q^k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq k hk))

  have powers_distinct (q : (FractionRing (PowerSeries ℚ))) (hq0 : q ≠ 0) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) :
      Function.Injective (fun i : ℕ => q^i) := by
    intro i j h
    wlog hij : i ≤ j generalizing i j
    · exact (this h.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    change q^i = q^(i+k) at h
    rw [pow_add, ← mul_one (q^i)] at h
    have h' : (1 : (FractionRing (PowerSeries ℚ))) = q^k := by
      apply mul_left_cancel₀ (pow_ne_zero i hq0)
      simpa only [mul_one] using h
    by_contra hn
    exact hq _ (by omega) h'.symm

  have odd_nonzero (q : (FractionRing (PowerSeries ℚ))) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (n : ℕ) :
      oddProd q n ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun _ _ => gap_nonzero q hq (by omega)

  have prod_erase_range_split (M i : ℕ) (hi : i ≤ M) (f : ℕ → (FractionRing (PowerSeries ℚ))) :
      (∏ j ∈ (range (M+1)).erase i, f j) =
        (∏ j ∈ range i, f j) * ∏ j ∈ range (M-i), f (i+1+j) := by
    have hh : (range (M+1)).erase i = range i ∪ Ico (i+1) (M+1) := by
      ext j
      simp only [mem_erase, mem_range, mem_union, mem_Ico]
      omega
    rw [hh, prod_union, prod_Ico_eq_prod_range, show M+1-(i+1)=M-i by omega]
    exact disjoint_left.mpr fun j hj hj' => by
      have := mem_range.mp hj
      have := (mem_Ico.mp hj').1
      omega

  have node_den (q : (FractionRing (PowerSeries ℚ))) (N i : ℕ) (hi : i ≤ 2*N) :
      (∏ j ∈ (range (2*N+1)).erase i, (q^(2*i)-q^(2*j))) =
        (-1)^i * q^(i*(i-1)+2*i*(2*N-i)) * (evenProd q i * evenProd q (2*N-i)) := by
    have hl := pow_product_sub_left q (2*i) 0 2 i (fun j hj => by omega)
    simp only [add_zero, zero_mul] at hl
    rw [prod_erase_range_split _ _ hi, hl, gap_even]
    have hr (j : ℕ) : 2*(i+1+j) = 2*i+(2+2*j) := by omega
    simp_rw [hr, pow_product_sub_right, gap_even, pow_add]
    ring

  have node_num_low (q : (FractionRing (PowerSeries ℚ))) (N i : ℕ) (hi : i ≤ N) :
      (∏ j ∈ range N, (q^(2*i)-q^(2*j+1))) =
        (-1)^i * q^(i^2+2*i*(N-i)) * (oddProd q i * oddProd q (N-i)) := by
    conv_lhs => rw [show N = i+(N-i) by omega, prod_range_add]
    rw [pow_product_sub_left q (2*i) 1 1 i (fun j hj => by omega), gap_odd]
    have hr (j : ℕ) : 2*(i+j)+1 = 2*i+(1+2*j) := by omega
    simp_rw [hr, pow_product_sub_right, gap_odd, one_mul]
    have he : i*(i-1)+i = i^2 := by cases i <;> (simp <;> ring)
    rw [he, pow_add]
    ring

  have node_num_high (q : (FractionRing (PowerSeries ℚ))) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (N l : ℕ) :
      (∏ j ∈ range N, (q^(2*(N+l))-q^(2*j+1))) =
        (-1)^N * q^(N^2) * (oddProd q (N+l) / oddProd q l) := by
    rw [pow_product_sub_left q (2*(N+l)) 1 (2*l+1) N (fun j hj => by omega), one_mul]
    have he : N*(N-1)+N = N^2 := by cases N <;> (simp <;> ring)
    rw [he, add_comm N l, gap_odd_tail]
    field_simp [odd_nonzero q hq l]

  have eval_den (q : (FractionRing (PowerSeries ℚ))) (N : ℕ) :
      (∏ j ∈ range (2*N+1), (q^(2*N+1)-q^(2*j))) =
        (-1)^(N+1) * q^(3*N^2+2*N) * (oddProd q (N+1) * oddProd q N) := by
    have hl := pow_product_sub_left q (2*N+1) 0 1 (N+1) (fun j hj => by omega)
    simp only [add_zero, zero_mul] at hl
    conv_lhs => rw [show 2*N+1 = (N+1)+N by omega, prod_range_add]
    rw [show (N+1)+N = 2*N+1 by omega, hl, gap_odd]
    -- The product above the evaluation point has positive differences.
    have hr (j : ℕ) : 2*(N+1+j) = 2*N+1+(1+2*j) := by omega
    simp_rw [hr, pow_product_sub_right, gap_odd]
    have he : 3*N^2+2*N = (N+1)*((N+1)-1)+(2*N+1)*N := by
      rw [Nat.add_sub_cancel]
      ring
    rw [he, pow_add]
    ring

  have eval_num (q : (FractionRing (PowerSeries ℚ))) (N : ℕ) :
      (∏ j ∈ range N, (q^(2*N+1)-q^(2*j+1))) =
        (-1)^N * q^(N^2) * evenProd q N := by
    rw [pow_product_sub_left q (2*N+1) 1 2 N (fun j hj => by omega), gap_even, one_mul]
    congr 2
    cases N <;> (simp <;> ring)

  have partial_fraction {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → (FractionRing (PowerSeries ℚ)))
      (hv : Set.InjOn v s) (y : (FractionRing (PowerSeries ℚ))) (hy : ∀ i ∈ s, y ≠ v i)
      (p : Polynomial (FractionRing (PowerSeries ℚ))) (hp : p.degree < s.card) :
      p.eval y / (∏ j ∈ s, (y-v j)) =
        ∑ i ∈ s, p.eval (v i) / ((∏ j ∈ s.erase i, (v i-v j))*(y-v i)) := by
    have h := Lagrange.eval_interpolate_not_at_node (fun i => p.eval (v i)) hy
    rw [← Lagrange.eq_interpolate hv hp, Lagrange.eval_nodal] at h
    have hne : (∏ j ∈ s, (y-v j)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy j hj)
    apply (div_eq_iff hne).mpr
    rw [h, mul_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_inv]
    ring



  let lowTerm {R : Type} [CommRing R] [Inv R] (q : R) (N k : ℕ) : R :=
    q^(3*k+1) * oddProd q k * oddProd q (N-k) *
      ((1-q^(2*k+1))*evenProd q (N-k)*evenProd q (N+k))⁻¹

  let highTerm {R : Type} [CommRing R] [Inv R] (q : R) (N m : ℕ) : R :=
    (-1)^m * q^(m*(m+1)) * oddProd q (N+(m+1)) *
      (oddProd q (m+1)*(1-q^(2*m+1))*evenProd q (N-(m+1))*evenProd q (N+(m+1)))⁻¹


  have scaled_fraction (q : (FractionRing (PowerSeries ℚ))) (hq0 : q ≠ 0) {a b c d : ℕ} (he : a+c = d+b)
      (sa sd so u v : (FractionRing (PowerSeries ℚ))) (hd : sd ≠ 0) (hs : -sa = sd*so) :
      (-q^a) * ((sa*q^c*u)/(sd*q^d*v)) = so*q^b*(u/v) := by
    rw [← mul_div_assoc]
    have hnum : -q^a * (sa*q^c*u) = (sd*q^d)*(so*q^b*u) := by
      calc
        _ = (-sa)*q^(a+c)*u := by rw [pow_add]; ring
        _ = _ := by rw [he, hs, pow_add]; ring
    rw [hnum, mul_div_mul_left _ _ (mul_ne_zero hd (pow_ne_zero _ hq0)), mul_div_assoc]

  have scaled_eval (q : (FractionRing (PowerSeries ℚ))) (hq0 : q ≠ 0) (N : ℕ) (hN : 0 < N) :
      -q^(3*N+1) *
        ((q^(2*N+1))^(N-1)*(∏ j ∈ range N, (q^(2*N+1)-q^(2*j+1))) /
          (∏ j ∈ range (2*N+1), (q^(2*N+1)-q^(2*j)))) =
        evenProd q N * (oddProd q (N+1)*oddProd q N)⁻¹ := by
    rw [eval_num, eval_den]
    rw [show (q^(2*N+1))^(N-1)*((-1)^N*q^(N^2)*evenProd q N) =
        (-1)^N*q^((2*N+1)*(N-1)+N^2)*evenProd q N by rw [pow_add, pow_mul]; ring]
    rw [scaled_fraction q hq0 (b := 0) (by
      obtain ⟨k, hk⟩ : ∃ k, N=k+1 := ⟨N-1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      ring) _ _ 1 _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by rw [pow_succ]; ring)]
    simp [div_eq_mul_inv]

  have scaled_node_low (q : (FractionRing (PowerSeries ℚ))) (hq0 : q ≠ 0) (N i : ℕ) (hi : i ≤ N) :
      -q^(3*N+1) *
        ((q^(2*i))^(N-1)*(∏ j ∈ range N, (q^(2*i)-q^(2*j+1))) /
          ((∏ j ∈ (range (2*N+1)).erase i, (q^(2*i)-q^(2*j))) *
            (q^(2*N+1)-q^(2*i)))) =
        lowTerm q N (N-i) := by
    let k := N-i
    have hN : N=i+k := by dsimp [k]; omega
    have hni : N-k=i := by dsimp [k]; omega
    have h2ni : 2*N-i=N+k := by dsimp [k]; omega
    have hgap : q^(2*N+1)-q^(2*i) = -q^(2*i)*(1-q^(2*k+1)) := by
      rw [show 2*N+1 = 2*i+(2*k+1) by omega, pow_add]; ring
    rw [node_num_low q N i hi, node_den q N i (by omega), hgap]
    change _ = lowTerm q N k
    rw [show (q^(2*i))^(N-1) *
          ((-1)^i*q^(i^2+2*i*k)*(oddProd q i*oddProd q k)) =
        (-1)^i * q^(2*i*(N-1)+i^2+2*i*k)*(oddProd q k*oddProd q i) by
          rw [pow_add q (2*i*(N-1)+i^2), pow_add q (2*i*(N-1)), pow_mul q (2*i)]
          ring]
    rw [show ((-1)^i*q^(i*(i-1)+2*i*(2*N-i)) *
          (evenProd q i*evenProd q (2*N-i)))*(-q^(2*i)*(1-q^(2*k+1))) =
        (-((-1)^i))*q^(i*(i-1)+2*i*(2*N-i)+2*i) *
          ((1-q^(2*k+1))*evenProd q i*evenProd q (N+k)) by
          rw [h2ni, pow_add q (i*(i-1)+2*i*(N+k))]
          ring]
    have he : 3*N+1+(2*i*(N-1)+i^2+2*i*k) =
        (i*(i-1)+2*i*(2*N-i)+2*i)+(3*k+1) := by
      rw [h2ni]
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · simp_all
      · have hNp : 1 ≤ N := by omega
        have hip' : 1 ≤ i := hip
        zify [hNp, hip'] at hN ⊢
        linear_combination 3 * hN
    rw [scaled_fraction q hq0 he _ _ 1 _ _ (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      (by rw [mul_one])]
    unfold lowTerm
    rw [hni, div_eq_mul_inv]
    ring

  have scaled_node_high (q : (FractionRing (PowerSeries ℚ))) (hq0 : q ≠ 0)
      (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (N m : ℕ) (hm : m < N) :
      -q^(3*N+1) *
        ((q^(2*(N+(m+1))))^(N-1)*(∏ j ∈ range N, (q^(2*(N+(m+1)))-q^(2*j+1))) /
          ((∏ j ∈ (range (2*N+1)).erase (N+(m+1)), (q^(2*(N+(m+1)))-q^(2*j))) *
            (q^(2*N+1)-q^(2*(N+(m+1)))))) =
        highTerm q N m := by
    let l := m+1
    let i := N+l
    have hi : i ≤ 2*N := by dsimp [i,l]; omega
    have hni : 2*N-i=N-l := by dsimp [i]; omega
    have hgap : q^(2*N+1)-q^(2*i) = q^(2*N+1)*(1-q^(2*m+1)) := by
      have hh : 2*i = (2*N+1)+(2*m+1) := by dsimp [i,l]; omega
      rw [hh, pow_add q (2*N+1), mul_sub, mul_one]
    change -q^(3*N+1) * ((q^(2*i))^(N-1)*(∏ j ∈ range N, (q^(2*(N+l))-q^(2*j+1))) /
      ((∏ j ∈ (range (2*N+1)).erase i, (q^(2*i)-q^(2*j))) *
        (q^(2*N+1)-q^(2*i)))) = _
    rw [node_num_high q hq N l, node_den q N i hi, hgap]
    change -q^(3*N+1) * (((q^(2*i))^(N-1)*
      ((-1)^N*q^(N^2)*(oddProd q i / oddProd q l))) / _) = _
    rw [show (q^(2*i))^(N-1)*((-1)^N*q^(N^2)*(oddProd q i/oddProd q l)) =
        (-1)^N*q^(2*i*(N-1)+N^2)*(oddProd q i/oddProd q l) by
      rw [pow_add q (2*i*(N-1)), pow_mul q (2*i)]
      ring]
    rw [show ((-1)^i*q^(i*(i-1)+2*i*(2*N-i)) *
          (evenProd q i*evenProd q (2*N-i)))*(q^(2*N+1)*(1-q^(2*m+1))) =
        (-1)^i*q^(i*(i-1)+2*i*(2*N-i)+(2*N+1)) *
          ((1-q^(2*m+1))*evenProd q (N-l)*evenProd q i) by
        rw [hni, pow_add q (i*(i-1)+2*i*(N-l))]
        ring]
    have he : 3*N+1+(2*i*(N-1)+N^2) =
        (i*(i-1)+2*i*(2*N-i)+(2*N+1))+m*(m+1) := by
      rw [hni]
      have hN₁ : 1 ≤ N := by omega
      have hi₁ : 1 ≤ i := by dsimp [i]; omega
      have hl : l ≤ N := by dsimp [l]; omega
      have hh : i=N+(m+1) := rfl
      have hl' : l=m+1 := rfl
      zify [hN₁, hi₁, hl] at hh hl' ⊢
      rw [hh, hl']
      ring
    have hs : -((-1 : (FractionRing (PowerSeries ℚ)))^N) = (-1)^i*(-1)^m := by
      change -((-1 : (FractionRing (PowerSeries ℚ)))^N) = (-1)^(N+(m+1))*(-1)^m
      rw [← pow_add, show N+(m+1)+m=N+1+2*m by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one, pow_succ]
      ring
    rw [scaled_fraction q hq0 he _ _ _ _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs]
    unfold highTerm
    dsimp only [i,l]
    simp only [div_eq_mul_inv, mul_inv]
    ring

  /- Partial fractions of the polynomial with odd-power roots and the factor
  `Y^(N-1)`, divided by the polynomial with even-power roots. -/
  have finite_identity (q : (FractionRing (PowerSeries ℚ))) (hq0 : q ≠ 0)
      (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (N : ℕ) (hN : 0 < N) :
      evenProd q N * (oddProd q (N+1)*oddProd q N)⁻¹ =
        (∑ k ∈ range (N+1), lowTerm q N k) + ∑ m ∈ range N, highTerm q N m := by
    let v (i : ℕ) : (FractionRing (PowerSeries ℚ)) := q^(2*i)
    let y : (FractionRing (PowerSeries ℚ)) := q^(2*N+1)
    let p : Polynomial (FractionRing (PowerSeries ℚ)) :=
      Polynomial.X^(N-1) * ∏ j ∈ range N, (Polynomial.X-Polynomial.C (q^(2*j+1)))
    have hpow := powers_distinct q hq0 hq
    have hv : Set.InjOn v (range (2*N+1)) := by
      intro i _ j _ he
      have hh := hpow he
      omega
    have hy : ∀ i ∈ range (2*N+1), y ≠ v i := by
      intro i _ he
      have hh := hpow he
      omega
    have hp : p.degree < (range (2*N+1)).card := by
      have hdeg := Polynomial.degree_mul_le (Polynomial.X^(N-1))
        (∏ j ∈ range N, (Polynomial.X-Polynomial.C (q^(2*j+1))))
      simp only [Polynomial.degree_X_pow, Polynomial.degree_prod, Polynomial.degree_X_sub_C,
        sum_const, card_range, nsmul_one] at hdeg
      apply lt_of_le_of_lt hdeg
      rw [← Nat.cast_add, card_range]
      exact WithBot.coe_lt_coe.mpr (show N-1+N < 2*N+1 by omega)
    have he := congrArg (fun z => -q^(3*N+1)*z) (partial_fraction _ v hv y hy p hp)
    simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, v, y, mul_sum] at he
    rw [scaled_eval q hq0 N hN] at he
    rw [he]
    -- Indices at or below N are reflected, and those above N are shifted.
    conv_lhs => rw [show 2*N+1 = N+1+N by omega, sum_range_add]
    rw [show N+1+N = 2*N+1 by omega]
    congr 1
    · rw [← sum_range_reflect (lowTerm q N) (N+1)]
      apply sum_congr rfl
      intro i hi
      simpa using scaled_node_low q hq0 N i (Nat.le_of_lt_succ (mem_range.mp hi))
    · apply sum_congr rfl
      intro m hm
      simpa only [add_assoc, add_comm 1 m] using scaled_node_high q hq0 hq N m (mem_range.mp hm)


  have inv_mul_parts {a b : (PowerSeries ℚ)} (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
      (a*b)⁻¹ = a⁻¹*b⁻¹ := by
    symm
    apply (eq_inv_iff_mul_eq_one (by rw [map_mul, ha, hb, mul_one]; exact one_ne_zero)).mpr
    rw [mul_mul_mul_comm, inv_mul_cc ha, inv_mul_cc hb, one_mul]

  let Frac := FractionRing (PowerSeries ℚ)
  let ι : (PowerSeries ℚ) →+* Frac := algebraMap (PowerSeries ℚ) Frac

  have inc_inj : Function.Injective ι := IsFractionRing.injective _ _
  have inc_x_ne : ι (X : PowerSeries ℚ) ≠ 0 :=
    fun h => X_ne_zero (inc_inj (h.trans (map_zero ι).symm))

  have inc_pow_ne_one (k : ℕ) (hk : k ≠ 0) : (ι (X : PowerSeries ℚ))^k ≠ 1 := by
    intro h
    have he : (X : PowerSeries ℚ)^k = 1 := inc_inj (by simpa only [map_pow, map_one] using h)
    simpa [hk] using congrArg constantCoeff he

  have inc_inv {a : (PowerSeries ℚ)} (ha : constantCoeff a = 1) : ι a⁻¹ = (ι a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cc ha, map_one]

  have inc_odd (n : ℕ) : ι (oddProd (X : PowerSeries ℚ) n) = oddProd (ι (X : PowerSeries ℚ)) n := by simp [oddProd]
  have inc_even (n : ℕ) : ι (evenProd (X : PowerSeries ℚ) n) = evenProd (ι (X : PowerSeries ℚ)) n := by simp [evenProd, P]

  have finite_identity_series (N : ℕ) (hN : 0 < N) :
      evenProd (X : PowerSeries ℚ) N * (oddProd (X : PowerSeries ℚ) (N+1)*oddProd (X : PowerSeries ℚ) N)⁻¹ =
        (∑ k ∈ range (N+1), lowTerm (X : PowerSeries ℚ) N k) + ∑ m ∈ range N, highTerm (X : PowerSeries ℚ) N m := by
    apply inc_inj
    simp (disch := simp [cc_odd, cc_even, cc_gap_odd]) only
      [map_add, map_sum, lowTerm, highTerm, inc_inv, map_mul, map_pow, map_neg,
        map_one, map_sub, inc_odd, inc_even]
    exact finite_identity (ι (X : PowerSeries ℚ)) inc_x_ne inc_pow_ne_one N hN

  let normalizer (N : ℕ) : (PowerSeries ℚ) := evenProd (X : PowerSeries ℚ) N ^ 2 * (oddProd (X : PowerSeries ℚ) N)⁻¹
  let ratio (N : ℕ) : (PowerSeries ℚ) := evenProd (X : PowerSeries ℚ) N * (oddProd (X : PowerSeries ℚ) N)⁻¹

  have low_factor (N k : ℕ) :
      lowTerm (X : PowerSeries ℚ) N k = tailTerm k *
        (oddProd (X : PowerSeries ℚ) (N-k) * (evenProd (X : PowerSeries ℚ) (N-k)*evenProd (X : PowerSeries ℚ) (N+k))⁻¹) := by
    unfold lowTerm tailTerm
    have hg := cc_gap (k := 2*k+1) (by omega)
    rw [inv_mul_parts (by rw [map_mul, hg, cc_even, one_mul]) (cc_even _),
      inv_mul_parts hg (cc_even _), inv_mul_parts (cc_even _) (cc_even _)]
    ring

  have high_factor (N m : ℕ) :
      highTerm (X : PowerSeries ℚ) N m = t1 m *
        (oddProd (X : PowerSeries ℚ) (N+(m+1)) * (evenProd (X : PowerSeries ℚ) (N-(m+1))*evenProd (X : PowerSeries ℚ) (N+(m+1)))⁻¹) := by
    unfold highTerm t1
    change _ = (-1)^m*(X : PowerSeries ℚ)^(m*(m+1))*(oddProd (X : PowerSeries ℚ) (m+1)*(1-(X : PowerSeries ℚ)^(2*m+1)))⁻¹ * _
    have hg := cc_gap (k := 2*m+1) (by omega)
    have hc : constantCoeff (oddProd (X : PowerSeries ℚ) (m+1)*(1-(X : PowerSeries ℚ)^(2*m+1))) = 1 := by
      rw [map_mul, cc_odd, hg, mul_one]
    rw [inv_mul_parts (by rw [map_mul, hc, cc_even, one_mul]) (cc_even _),
      inv_mul_parts hc (cc_even _), inv_mul_parts (cc_even _) (cc_even _)]
    ring

  have stable_normalizer (n N a b c : ℕ) (hN : n ≤ N)
      (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) :
      π n (normalizer N * (oddProd (X : PowerSeries ℚ) a * (evenProd (X : PowerSeries ℚ) b * evenProd (X : PowerSeries ℚ) c)⁻¹)) = 1 := by
    have hinv := trunc_inv (n := n) (a := evenProd (X : PowerSeries ℚ) b * evenProd (X : PowerSeries ℚ) c)
      (b := evenProd (X : PowerSeries ℚ) N * evenProd (X : PowerSeries ℚ) N) (by simp [cc_even]) (by simp [cc_even]) (by
        simp only [map_mul, trunc_even hb hN, trunc_even hc hN])
    rw [map_mul, map_mul _ (oddProd (X : PowerSeries ℚ) a), trunc_odd ha hN, hinv, ← map_mul, ← map_mul]
    have h : normalizer N * (oddProd (X : PowerSeries ℚ) N * (evenProd (X : PowerSeries ℚ) N*evenProd (X : PowerSeries ℚ) N)⁻¹) = 1 := by
      unfold normalizer
      rw [show (evenProd (X : PowerSeries ℚ) N ^ 2 * (oddProd (X : PowerSeries ℚ) N)⁻¹) *
          (oddProd (X : PowerSeries ℚ) N * (evenProd (X : PowerSeries ℚ) N*evenProd (X : PowerSeries ℚ) N)⁻¹) =
          ((oddProd (X : PowerSeries ℚ) N)⁻¹ * oddProd (X : PowerSeries ℚ) N) *
            ((evenProd (X : PowerSeries ℚ) N * evenProd (X : PowerSeries ℚ) N)*(evenProd (X : PowerSeries ℚ) N*evenProd (X : PowerSeries ℚ) N)⁻¹) by ring,
        inv_mul_cc (cc_odd _), mul_inv_cc (by simp [cc_even]), one_mul]
    rw [h, map_one]

  have normalized_eval (n N : ℕ) (hN : n ≤ N) :
      π n (normalizer N * (evenProd (X : PowerSeries ℚ) N * (oddProd (X : PowerSeries ℚ) (N+1)*oddProd (X : PowerSeries ℚ) N)⁻¹)) =
        π n (ratio N ^ 3) := by
    rw [inv_mul_parts (cc_odd _) (cc_odd _)]
    simp only [normalizer, ratio, map_mul, map_pow,
      trunc_inv (cc_odd (N+1)) (cc_odd N) (trunc_odd (by omega : n ≤ N+1) hN)]
    ring

  have trunc_tail_zero {n k : ℕ} (h : n < k) : π n (tailTerm k) = 0 := by
    unfold tailTerm
    rw [map_mul, map_mul, trunc_pow_zero (by omega : n < 3*k+1), zero_mul, zero_mul]

  have trunc_t1_zero {n m : ℕ} (h : n < m) : π n (t1 m) = 0 := by
    have hm : n < m*(m+1) := lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (by omega))
    rw [t1, map_mul, map_mul, trunc_pow_zero hm, mul_zero, zero_mul]

  /- In degrees up to `n`, the products attached to both kinds of residues
  cancel against the normalizing factor. -/
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/oeis-a290740.R1.H1.lean#L805-L832 (via LTS Wiki)
  have normalized_finite (n : ℕ) :
      π n (ratio (2*n+2) ^ 3) =
        π n ((∑ k ∈ range (n+1), tailTerm k) + ∑ m ∈ range (n+1), t1 m) := by
    let N := 2*n+2
    change π n (ratio N ^ 3) = _
    have hN : 0 < N := by dsimp [N]; omega
    have hn : n ≤ N := by dsimp [N]; omega
    rw [← normalized_eval n N hn, finite_identity_series N hN, mul_add, mul_sum, mul_sum,
      map_add, map_add]
    congr 1
    · rw [truncate_sum n (n+1) (N+1) _ (by omega)]
      · simp only [map_sum]
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        rw [low_factor, mul_left_comm, map_mul, stable_normalizer n N _ _ _ hn
          (by dsimp [N]; omega) (by dsimp [N]; omega) (by omega), mul_one]
      · intro k hk
        rw [low_factor, map_mul, map_mul _ (tailTerm k), trunc_tail_zero (by omega : n < k), zero_mul, mul_zero]
    · rw [truncate_sum n (n+1) N _ (by dsimp [N]; omega)]
      · simp only [map_sum]
        apply sum_congr rfl
        intro m hm
        have hm' := mem_range.mp hm
        rw [high_factor, mul_left_comm, map_mul, stable_normalizer n N _ _ _ hn
          (by omega) (by dsimp [N]; omega) (by omega), mul_one]
      · intro m hm
        rw [high_factor, map_mul, map_mul _ (t1 m), trunc_t1_zero (by omega : n < m), zero_mul, mul_zero]


  let plusFac (N : ℕ) : (PowerSeries ℚ) := ∏ j ∈ range N, (1+(X : PowerSeries ℚ)^(j+1))

  have prod_X_pow_succ (N : ℕ) : (∏ j ∈ range N, (X : PowerSeries ℚ)^(j+1)) = (X : PowerSeries ℚ)^(tri N) := by
    induction N with
    | zero => simp [tri]
    | succ N ih =>
      rw [prod_range_succ, ih, ← pow_add]
      exact congrArg ((X : PowerSeries ℚ)^·) (tri_succ N).symm

  have gauss_product_factor (N : ℕ) :
      (∏ j ∈ range (2*N+1), ((X : PowerSeries ℚ)^(N+1)+(X : PowerSeries ℚ)^(j+1))) =
        (X : PowerSeries ℚ)^(tri N+(N+1)^2) * (2 * plusFac N ^ 2) := by
    let f (j : ℕ) : (PowerSeries ℚ) := (X : PowerSeries ℚ)^(N+1)+(X : PowerSeries ℚ)^(j+1)
    have hlo : (∏ j ∈ range N, f j) = (X : PowerSeries ℚ)^(tri N)*plusFac N := by
      have hh (j : ℕ) (hj : j ∈ range N) : f j = (X : PowerSeries ℚ)^(j+1)*(1+(X : PowerSeries ℚ)^(N-j)) := by
        have hh' : N+1 = (j+1)+(N-j) := by have := mem_range.mp hj; omega
        change (X : PowerSeries ℚ)^(N+1)+(X : PowerSeries ℚ)^(j+1)=_
        rw [hh', pow_add]
        ring
      rw [prod_congr rfl hh, prod_mul_distrib, prod_X_pow_succ]
      unfold plusFac
      congr 1
      rw [← prod_range_reflect (fun j => 1+(X : PowerSeries ℚ)^(j+1)) N]
      apply prod_congr rfl
      intro j hj
      have := mem_range.mp hj
      congr 2
      omega
    have hhi : (∏ j ∈ range N, f (N+1+j)) = (X : PowerSeries ℚ)^((N+1)*N)*plusFac N := by
      have hh (j : ℕ) : f (N+1+j) = (X : PowerSeries ℚ)^(N+1)*(1+(X : PowerSeries ℚ)^(j+1)) := by
        change (X : PowerSeries ℚ)^(N+1)+(X : PowerSeries ℚ)^(N+1+j+1)=_
        rw [show N+1+j+1=(N+1)+(j+1) by omega, pow_add (X : PowerSeries ℚ) (N+1) (j+1)]
        ring
      simp_rw [hh, prod_mul_distrib, prod_const, card_range, ← pow_mul, plusFac]
    change (∏ j ∈ range (2*N+1), f j) = _
    rw [show 2*N+1=N+1+N by omega, prod_range_add, prod_range_succ, hlo, hhi]
    have hm : f N = (X : PowerSeries ℚ)^(N+1)*2 := by dsimp [f]; ring
    rw [hm, show (N+1)^2=(N+1)+(N+1)*N by ring, pow_add (X : PowerSeries ℚ) (tri N),
      pow_add (X : PowerSeries ℚ) (N+1)]
    ring

  have centered_exponents (N j : ℕ) (hj : j ≤ N) :
      tri (N-j)+(N+1)*(N+1+j) = tri N+(N+1)^2+tri j ∧
      tri (N+1+j)+(N+1)*(N-j) = tri N+(N+1)^2+tri j := by
    have ht (k : ℕ) : 2*tri k = k*(k+1) := tri_two k
    constructor <;> apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) <;>
      simp only [mul_add, ht] <;> zify [hj] <;> ring

  have sum_center {A : Type} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
      (∑ i ∈ range (2*N+2), f i) =
        ∑ j ∈ range (N+1), (f (N-j)+f (N+1+j)) := by
    rw [show 2*N+2=(N+1)+(N+1) by omega, sum_range_add, sum_add_distrib,
      ← sum_range_reflect f (N+1), Nat.add_sub_cancel]

  /- The centered finite q-binomial theorem paired about the two central terms. -/
  have gauss_finite (N : ℕ) :
      2 * plusFac N ^ 2 =
        ∑ j ∈ range (N+1), ((X : PowerSeries ℚ)^(tri j) *
          (gb (X : PowerSeries ℚ) (2*N+1) (N+1+j) + gb (X : PowerSeries ℚ) (2*N+1) (N-j))) := by
    have h := qbinom (X : PowerSeries ℚ) (2*N+1) ((X : PowerSeries ℚ)^(N+1)) (-1)
    simp only [neg_one_mul, sub_neg_eq_add] at h
    rw [gauss_product_factor, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    let f (i : ℕ) : (PowerSeries ℚ) :=
      (X : PowerSeries ℚ)^(tri (2*N+1-i)+(N+1)*i) * gb (X : PowerSeries ℚ) (2*N+1) (2*N+1-i)
    have heq : (X : PowerSeries ℚ)^(tri N+(N+1)^2) * (2 * plusFac N ^ 2) =
        ∑ i ∈ range (2*N+2), f i := by
      rw [h]
      apply sum_congr rfl
      intro i _
      change (-1 : (PowerSeries ℚ))^(2*N+1-i)*(X : PowerSeries ℚ)^(tri (2*N+1-i))*gb (X : PowerSeries ℚ) (2*N+1) (2*N+1-i)*
        ((X : PowerSeries ℚ)^(N+1))^i*(-1)^(2*N+1-i) = _
      have hs (r : ℕ) : (-1 : (PowerSeries ℚ))^r*(-1)^r = 1 := by rw [← mul_pow]; simp
      dsimp only [f]
      rw [show (-1 : (PowerSeries ℚ))^(2*N+1-i)*(X : PowerSeries ℚ)^(tri (2*N+1-i))*gb (X : PowerSeries ℚ) (2*N+1) (2*N+1-i)*
          ((X : PowerSeries ℚ)^(N+1))^i*(-1)^(2*N+1-i) =
          ((-1 : (PowerSeries ℚ))^(2*N+1-i)*(-1)^(2*N+1-i))*
            ((X : PowerSeries ℚ)^(tri (2*N+1-i))*((X : PowerSeries ℚ)^(N+1))^i*gb (X : PowerSeries ℚ) (2*N+1) (2*N+1-i)) by ring,
        hs, one_mul, ← pow_mul (X : PowerSeries ℚ) (N+1) i, ← pow_add (X : PowerSeries ℚ) (tri (2*N+1-i)) ((N+1)*i)]
    apply mul_left_cancel₀ (pow_ne_zero _ X_ne_zero)
    rw [heq, sum_center, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
    have hh₁ : 2*N+1-(N-j)=N+1+j := by omega
    have hh₂ : 2*N+1-(N+1+j)=N-j := by omega
    simp only [f, hh₁, hh₂, (centered_exponents N j hj').1, (centered_exponents N j hj').2,
      pow_add (X : PowerSeries ℚ) (tri N+(N+1)^2)]
    ring

  have plus_P (N : ℕ) : plusFac N * P (X : PowerSeries ℚ) N = evenProd (X : PowerSeries ℚ) N := by
    unfold plusFac P
    rw [← prod_mul_distrib, even_eq]
    apply prod_congr rfl
    intro j _
    rw [pow_mul]
    ring

  have P_split (N : ℕ) : P (X : PowerSeries ℚ) (2*N) = oddProd (X : PowerSeries ℚ) N * evenProd (X : PowerSeries ℚ) N := by
    induction N with
    | zero => simp [P, oddProd, evenProd]
    | succ N ih =>
      have hs : evenProd (X : PowerSeries ℚ) (N+1) =
          evenProd (X : PowerSeries ℚ) N * (1-((X : PowerSeries ℚ)^2)^(N+1)) := P_succ ((X : PowerSeries ℚ)^2) N
      rw [show 2*(N+1)=2*N+1+1 by omega, P_succ, P_succ, ih, odd_succ, hs,
        ← pow_mul, show 2*N+1+1=2*(N+1) by omega]
      ring

  have gb_stable {n L r s : ℕ} (hL : n ≤ L) (hr : n ≤ r) (hs : n ≤ s)
      (hrs : r+s=2*L+1) : π n (gb (X : PowerSeries ℚ) (2*L+1) r * P (X : PowerSeries ℚ) L) = 1 := by
    have hg := congrArg (π n) (gb_prod (X : PowerSeries ℚ) (2*L+1) r s hrs)
    simp only [map_mul, trunc_P hr hL, trunc_P hs hL, trunc_P (by omega : n ≤ 2*L+1) hL] at hg
    have hu : IsUnit (π n (P (X : PowerSeries ℚ) L)) :=
      ((PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [cc_P]; exact isUnit_one)
        : IsUnit (P (X : PowerSeries ℚ) L))).map (π n)
    apply hu.mul_right_cancel
    rw [one_mul, map_mul]
    exact hg

  have gauss_truncated (n N : ℕ) (hN : 2*n+1 ≤ N) :
      π n (psi (n+1)) = π n (ratio N) := by
    let f (j : ℕ) : (PowerSeries ℚ) := (X : PowerSeries ℚ)^(tri j) *
      (gb (X : PowerSeries ℚ) (2*N+1) (N+1+j) + gb (X : PowerSeries ℚ) (2*N+1) (N-j))
    have hf : π n ((∑ j ∈ range (N+1), f j)*P (X : PowerSeries ℚ) N) = π n (2*psi (n+1)) := by
      rw [sum_mul, truncate_sum _ (n+1) _ _ (by omega)]
      · unfold psi
        rw [mul_sum, map_sum, map_sum]
        apply sum_congr rfl
        intro j hj
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        have hh₁ := gb_stable (n := n) (L := N) (r := N+1+j) (s := N-j)
          (by omega) (by omega) (by omega) (by omega)
        have hh₂ := gb_stable (n := n) (L := N) (r := N-j) (s := N+1+j)
          (by omega) (by omega) (by omega) (by omega)
        dsimp only [f]
        rw [mul_assoc, add_mul, map_mul, map_add, hh₁, hh₂, map_mul]
        rw [show (2 : (PowerSeries ℚ))=1+1 by ring, map_add, map_one, mul_comm]
      · intro j hj
        dsimp only [f]
        rw [map_mul, map_mul, trunc_pow_zero (lt_of_lt_of_le (by omega) (le_tri j)),
          zero_mul, zero_mul]
    have hnorm : π n (plusFac N^2 * P (X : PowerSeries ℚ) N) = π n (psi (n+1)) := by
      have hu : IsUnit (π n (2 : (PowerSeries ℚ))) := by
        apply IsUnit.map
        apply PowerSeries.isUnit_iff_constantCoeff.mpr
        apply isUnit_iff_ne_zero.mpr
        rw [show (2 : (PowerSeries ℚ)) = 1+1 by ring, map_add, map_one]
        norm_num
      apply hu.mul_left_cancel
      rw [← map_mul, ← map_mul, ← mul_assoc, gauss_finite]
      exact hf
    have hplus : π n (plusFac N) = π n ((oddProd (X : PowerSeries ℚ) N)⁻¹) := by
      have hu : IsUnit (π n (P (X : PowerSeries ℚ) N)) :=
        ((PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [cc_P]; exact isUnit_one)
          : IsUnit (P (X : PowerSeries ℚ) N))).map (π n)
      apply hu.mul_right_cancel
      rw [← map_mul, ← map_mul, plus_P, map_mul _ ((oddProd (X : PowerSeries ℚ) N)⁻¹),
        trunc_P (by omega : n ≤ N) (by omega : n ≤ 2*N), P_split, ← map_mul]
      rw [← mul_assoc, inv_mul_cc (cc_odd _), one_mul]
    rw [← hnorm, pow_two, mul_assoc, plus_P, map_mul, hplus]
    unfold ratio
    rw [map_mul, mul_comm]

  intro n
  change A290735 n + coeff n (∑ m ∈ range (n+1), tailTerm m) =
    (((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter
      (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card : ℚ)
  rw [A290735, ← map_add, ← triple_coeff]
  apply coeff_of_trunc
  rw [add_comm (∑ m ∈ range (n+1), t1 m), ← normalized_finite n]
  simp only [map_pow, gauss_truncated n (2*n+2) (by omega)]
end

section
open OMA.S_oeis_a290740 PowerSeries Finset

theorem main : H1 → H2 → OMA.R_oeis_a290740_R1.H2 := by
  intro he hl n hn
  let tr := fun j : ℕ => j*(j+1)/2
  let r := range (n+1)
  let T := ((r ×ˢ (r ×ˢ r)).filter
    (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
  let E := ∑ m ∈ r, coeff n ((X : PowerSeries ℚ)^(3*m+1) *
    (∏ i ∈ range m, (1-X^(2*i+1))) * (1-X^(2*m+1))⁻¹)
  have err : 2 * E < (T : ℚ) := partition_estimate he hl n hn
  have e : A290735 n + E = (T : ℚ) := by
    have h := analytic_bridge n
    rw [map_sum] at h
    exact h
  change (T : ℚ) < 2 * A290735 n
  linarith only [err, e]
end

end OMA.R_oeis_a290740_R1_H2_R1
