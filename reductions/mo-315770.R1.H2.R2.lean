import OMAReductions.R_mo_315770_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R2 of step mo-315770.R1.H2
-- Credit: @i-qedaudit

/-!
# Sun's shifted divisor sum and its last prime-power layer

Write S(n) = ∑ 1/(d+1) and A(n) = ∑ 1/d over the divisors of n.
If n = m*p^(k+1) with p prime, p coprime to m > 1, set q = p^(k+1).
An integer value z determines q exactly from data on proper divisors:

* For v = S(n/p) and δ = z-v, we prove δ > 0 and q = ⌊A(m)/δ⌋.
  Each new summand is 1/(dq+1), between 1/(d(q+1)) and 1/(dq).
* Write v = a/b in lowest terms. Clearing the denominators of the new
  summands modulo q gives q ∣ b*(z-τ(m))-a.
* With B(m) = ∑ 1/d², the weighted comparison also proves
  B(m)/(q+1) < A(m)-q*δ < B(m)/q. All three tests apply to every
  full prime-power block of the same n and the same integer z.

H1 concerns a prime occurring to exponent one. For fixed m there are only
finitely many possible integers S(m) < z < S(m)+A(m)/2, each giving one
candidate p by the floor identity. H2 is confined to powerful numbers,
where every prime divisor occurs to exponent at least two. On either step
only candidates surviving all blocks remain. Each residual target is a
cleared integer polynomial over the divisors of the smaller cofactor m.
-/

namespace OMA.R_mo_315770_R1_H2_R2
open Finset

/-- A prime occurs to exponent one. -/
def H1 : Prop :=
  ∀ (m p : ℕ) (z : ℤ), 1 < m → p.Prime → m.Coprime p →
    (∀ (t r j : ℕ), 1 < t → r.Prime → t.Coprime r → m*p = t*r^(j+1) →
      let w := (∑ d ∈ (t*r^j).divisors, (1:ℚ) / ((d:ℚ)+1))
      let δ := (z:ℚ) - w
      let A := ∑ d ∈ t.divisors, (1:ℚ)/(d:ℚ)
      let B := ∑ d ∈ t.divisors, (1:ℚ)/(d:ℚ)^2
      let q := r^(j+1)
      0 < δ ∧ ⌊A / δ⌋ = (q:ℤ) ∧ ((q:ℤ) ∣ (w.den:ℤ)*(z-(t.divisors.card:ℤ))-w.num) ∧
        (B / ((q:ℚ)+1) < A-(q:ℚ)*δ ∧ A-(q:ℚ)*δ < B/(q:ℚ))) →
    let v := (∑ d ∈ (m).divisors, (1:ℚ) / ((d:ℚ)+1))
    ((v.den:ℤ)*z-v.num) * (∏ d ∈ m.divisors, ((d:ℤ)*p+1)) ≠
      (v.den:ℤ) * ∑ d ∈ m.divisors, ∏ e ∈ m.divisors.erase d, ((e:ℤ)*p+1)

/-- The remaining integers are powerful and have at least two prime factors. -/
def H2 : Prop :=
  ∀ (m p k : ℕ) (z : ℤ), 1 < m → p.Prime → m.Coprime p →
    (∀ r : ℕ, r.Prime → r ∣ m*p^(k+2) → r^2 ∣ m*p^(k+2)) →
    (∀ (t r j : ℕ), 1 < t → r.Prime → t.Coprime r → m*p^(k+2) = t*r^(j+1) →
      let w := (∑ d ∈ (t*r^j).divisors, (1:ℚ) / ((d:ℚ)+1))
      let δ := (z:ℚ) - w
      let A := ∑ d ∈ t.divisors, (1:ℚ)/(d:ℚ)
      let B := ∑ d ∈ t.divisors, (1:ℚ)/(d:ℚ)^2
      let q := r^(j+1)
      0 < δ ∧ ⌊A / δ⌋ = (q:ℤ) ∧ ((q:ℤ) ∣ (w.den:ℤ)*(z-(t.divisors.card:ℤ))-w.num) ∧
        (B / ((q:ℚ)+1) < A-(q:ℚ)*δ ∧ A-(q:ℚ)*δ < B/(q:ℚ))) →
    let q := p^(k+2)
    let v := (∑ d ∈ (m*p^(k+1)).divisors, (1:ℚ) / ((d:ℚ)+1))
    ((v.den:ℤ)*z-v.num) * (∏ d ∈ m.divisors, ((d:ℤ)*q+1)) ≠
      (v.den:ℤ) * ∑ d ∈ m.divisors, ∏ e ∈ m.divisors.erase d, ((e:ℤ)*q+1)

private theorem sum_divisors_product {m t : ℕ} (h : m.Coprime t) (f : ℕ → ℚ) :
    ∑ d ∈ (m*t).divisors, f d = ∑ e ∈ t.divisors, ∑ d ∈ m.divisors, f (d*e) := by
  rw [h.divisors_mul, sum_map]
  change (∑ b ∈ (m.divisors ×ˢ t.divisors).attach, (fun z : ℕ × ℕ => f (z.1*z.2)) b.1) = _
  rw [sum_attach (m.divisors ×ˢ t.divisors) (fun z : ℕ × ℕ => f (z.1*z.2)), sum_product, sum_comm]

private theorem prime_layers {m p : ℕ} (hp : p.Prime) (h : m.Coprime p) (k : ℕ) :
    (∑ d ∈ (m*p^k).divisors, (1:ℚ) / ((d:ℚ)+1)) = ∑ j ∈ range (k+1), ∑ d ∈ m.divisors,
      1 / (((d * p^j : ℕ) : ℚ) + 1) := by
  rw [sum_divisors_product (h.pow_right k), Nat.sum_divisors_prime_pow hp]

theorem last_layer {m p : ℕ} (hp : p.Prime) (h : m.Coprime p) (k : ℕ) :
    (∑ d ∈ (m*p^(k+1)).divisors, (1:ℚ) / ((d:ℚ)+1)) = (∑ d ∈ (m*p^k).divisors, (1:ℚ) / ((d:ℚ)+1)) +
      ∑ d ∈ m.divisors, 1 / (((d * p^(k+1) : ℕ) : ℚ) + 1) := by
  rw [prime_layers hp h (k+1), prime_layers hp h k, sum_range_succ]

/-- A common denominator and numerator can be chosen congruent to 1 and the
number of summands, respectively, modulo q. -/
private theorem layer_num_den (s : Finset ℕ) (q : ℕ) :
    ∃ A B : ℤ, 0 < 1 + (q : ℤ)*B ∧
      (∑ d ∈ s, 1/(((d*q : ℕ) : ℚ) + 1)) * (1 + (q : ℚ)*B) =
        (s.card : ℚ) + (q : ℚ)*A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | @insert d s hd ih =>
    obtain ⟨A,B,hB,eq⟩ := ih
    refine ⟨A + s.card*d + (q : ℤ)*d*A + B, B+d+(q : ℤ)*d*B, ?_, ?_⟩
    · have hden : (0 : ℤ) < 1 + (q : ℤ)*d := by positivity
      nlinarith [mul_pos hB hden]
    rw [sum_insert hd, card_insert_of_notMem hd]
    push_cast
    have hden : (0:ℚ) < (d:ℚ)*q+1 := by positivity
    have fact : 1 + (q:ℚ) * (B + d + q*d*B) = ((d:ℚ)*q+1)*(1+q*B) := by ring
    rw [fact, add_mul, ← mul_assoc, one_div_mul_cancel hden.ne']
    push_cast at eq
    linear_combination ((d:ℚ)*q+1)*eq

private theorem last_residue (m q : ℕ) (v : ℚ) (z : ℤ)
    (hsum : (∑ d ∈ m.divisors, 1/(((d*q : ℕ) : ℚ)+1)) = (z:ℚ)-v) :
    (q:ℤ) ∣ (v.den:ℤ)*(z-(m.divisors.card:ℤ))-v.num := by
  obtain ⟨A,B,_,eq⟩ := layer_num_den m.divisors q
  rw [hsum] at eq
  have hv : v * (v.den : ℚ) = v.num := by exact Rat.mul_den_eq_num v
  change (q : ℤ) ∣ (v.den : ℤ)*(z-(m.divisors.card : ℤ))-v.num
  refine ⟨v.den*A-(v.den*z-v.num)*B, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination (v.den:ℚ)*eq + (1+(q:ℚ)*B)*hv

theorem weighted_layer_bounds {m q : ℕ} (hm : 1 < m) (hq : 0 < q) (w : ℕ → ℚ)
    (hw : ∀ d ∈ m.divisors, 0 < w d) :
    (∑ d ∈ m.divisors, w d / (d:ℚ)) / ((q:ℚ)+1) <
        ∑ d ∈ m.divisors, w d / ((d:ℚ)*q+1) ∧
    (∑ d ∈ m.divisors, w d / ((d:ℚ)*q+1)) <
        (∑ d ∈ m.divisors, w d / (d:ℚ)) / (q:ℚ) := by
  have hmem := Nat.mem_divisors_self m (by omega : m ≠ 0)
  rw [sum_div, sum_div]
  constructor
  · apply sum_lt_sum
    · intro d hd
      have hpos := Nat.pos_of_mem_divisors hd
      have hone : (1:ℚ) ≤ d := by exact_mod_cast hpos
      rw [div_div]
      apply div_le_div_of_nonneg_left (hw d hd).le (by positivity)
      nlinarith
    · refine ⟨m, hmem, ?_⟩
      have hone : (1:ℚ) < m := by exact_mod_cast hm
      rw [div_div]
      apply div_lt_div_of_pos_left (hw m hmem) (by positivity)
      nlinarith
  · apply sum_lt_sum_of_nonempty ⟨m,hmem⟩
    intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    rw [div_div]
    apply div_lt_div_of_pos_left (hw d hd) (by positivity)
    linarith

theorem second_moment {m q : ℕ} (hm : 1 < m) (hq : 0 < q) (δ : ℚ)
    (heq : (∑ d ∈ m.divisors, 1/(((d*q : ℕ) : ℚ)+1)) = δ) :
    let A := ∑ d ∈ m.divisors, 1/(d:ℚ)
    let B := ∑ d ∈ m.divisors, 1/(d:ℚ)^2
    B / ((q:ℚ)+1) < A - (q:ℚ)*δ ∧ A - (q:ℚ)*δ < B/(q:ℚ) := by
  dsimp only
  have hw : ∀ d ∈ m.divisors, 0 < (1:ℚ)/(d:ℚ) := by
    intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    positivity
  have bounds := weighted_layer_bounds hm hq (fun d => (1:ℚ)/d) hw
  have shift : (∑ d ∈ m.divisors, (1:ℚ)/d) - q*δ =
      ∑ d ∈ m.divisors, ((1:ℚ)/d) / ((d:ℚ)*q+1) := by
    rw [← heq, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_mul]
    field_simp
    ring
  rw [shift]
  simpa only [div_div, ← sq] using bounds

private theorem layer_bounds {m q : ℕ} (hm : 1 < m) (hq : 0 < q) :
    (∑ d ∈ m.divisors, (1:ℚ)/(d:ℚ)) / ((q:ℚ)+1) <
        ∑ d ∈ m.divisors, 1/(((d*q:ℕ):ℚ)+1) ∧
    (∑ d ∈ m.divisors, 1/(((d*q:ℕ):ℚ)+1)) <
        (∑ d ∈ m.divisors, (1:ℚ)/(d:ℚ)) / (q:ℚ) := by
  simpa only [Nat.cast_mul] using weighted_layer_bounds hm hq (fun _ => 1) (fun _ _ => by norm_num)

private theorem layer_floor (m q : ℕ) (hm : 1 < m) (hq : 0 < q) (δ : ℚ)
    (diff : (∑ d ∈ m.divisors, 1/(((d*q : ℕ) : ℚ)+1)) = δ) :
    0 < δ ∧ ⌊(∑ d ∈ (m).divisors, (1:ℚ) / (d:ℚ)) / δ⌋ = (q:ℤ) := by
  have bounds := layer_bounds hm hq
  rw [diff] at bounds
  have hqrat : (0:ℚ) < q := by exact_mod_cast hq
  have hdelta : 0 < δ := by
    have hA : 0 ≤ (∑ d ∈ (m).divisors, (1:ℚ) / (d:ℚ)) := Finset.sum_nonneg (fun _ _ => by positivity)
    exact (div_nonneg hA (by positivity)).trans_lt bounds.1
  refine ⟨hdelta, ?_⟩
  change ⌊_⌋ = (q:ℤ)
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · apply (le_div_iff₀ hdelta).mpr
    have hh := (lt_div_iff₀ hqrat).mp bounds.2
    linarith
  · apply (div_lt_iff₀ hdelta).mpr
    have hh := (div_lt_iff₀ (by positivity : 0 < (q:ℚ)+1)).mp bounds.1
    linarith

theorem cleared_layer (s : Finset ℕ) (q : ℕ) (v : ℚ) (z : ℤ)
    (h : (∑ d ∈ s, 1/(((d*q : ℕ) : ℚ)+1)) = (z:ℚ)-v) :
    ((v.den:ℤ)*z-v.num) * (∏ d ∈ s, ((d:ℤ)*q+1)) =
    (v.den:ℤ) * ∑ d ∈ s, ∏ e ∈ s.erase d, ((e:ℤ)*q+1) := by
  let f (d : ℕ) : ℚ := (d:ℚ)*q+1
  have id : ((z:ℚ)-v) * (∏ d ∈ s, f d) = ∑ d ∈ s, ∏ e ∈ s.erase d, f e := by
    rw [← h, sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [← mul_prod_erase s f hd]
    rw [Nat.cast_mul]
    change (1 / ((d:ℚ)*q+1))*(((d:ℚ)*q+1)*_) = _
    rw [← mul_assoc, one_div_mul_cancel (by positivity : ((d:ℚ)*q+1) ≠ 0), one_mul]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  dsimp only [f] at id
  have hv := Rat.mul_den_eq_num v
  linear_combination (v.den:ℚ)*id + (∏ d ∈ s, ((d:ℚ)*q+1))*hv

private theorem prime_block {n p : ℕ} (hn : 0 < n)
    (hnp : ∀ r k : ℕ, r.Prime → n ≠ r^k) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ m k : ℕ, 1 < m ∧ m.Coprime p ∧ n = m*p^(k+1) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn.ne' hpn).ne'
  let m := n / p^(n.factorization p)
  have hm := Nat.ordCompl_pos p hn.ne'
  change 0 < m at hm
  have hcop : m.Coprime p := (Nat.coprime_ordCompl hp hn.ne').symm
  have prod := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^(n.factorization p)*m = n at prod
  rw [hk] at prod
  have decomp : n = m*p^(k+1) := by simpa [Nat.mul_comm] using prod.symm
  refine ⟨m,k,?_,hcop,decomp⟩
  by_contra! hsmall
  have heq : m = 1 := by omega
  exact hnp p (k+1) hp (by simpa [heq] using decomp)

theorem main : H1 → H2 → OMA.R_mo_315770_R1.H2 := by
  intro hsimple hpower n hn hnp z hz
  have diff : ∀ (m p k : ℕ), p.Prime → m.Coprime p → n = m*p^(k+1) →
      (∑ d ∈ m.divisors, 1/(((d*p^(k+1) : ℕ) : ℚ)+1)) = (z:ℚ)-(∑ d ∈ (m*p^k).divisors, (1:ℚ) / ((d:ℚ)+1)) := by
    intro m p k hp hcop heq
    rw [heq, last_layer hp hcop k] at hz
    linarith
  have compatible : ∀ (t r j : ℕ), 1 < t → r.Prime → t.Coprime r → n = t*r^(j+1) →
      let w := (∑ d ∈ (t*r^j).divisors, (1:ℚ) / ((d:ℚ)+1))
      let δ := (z:ℚ) - w
      let A := ∑ d ∈ t.divisors, (1:ℚ)/(d:ℚ)
      let B := ∑ d ∈ t.divisors, (1:ℚ)/(d:ℚ)^2
      let q := r^(j+1)
      0 < δ ∧ ⌊A / δ⌋ = (q:ℤ) ∧ ((q:ℤ) ∣ (w.den:ℤ)*(z-(t.divisors.card:ℤ))-w.num) ∧
        (B / ((q:ℚ)+1) < A-(q:ℚ)*δ ∧ A-(q:ℚ)*δ < B/(q:ℚ)) := by
    intro t r j ht hr hcop heq
    have h := diff t r j hr hcop heq
    obtain ⟨hpos,hfloor⟩ := layer_floor t (r^(j+1)) ht (pow_pos hr.pos _) _ h
    exact ⟨hpos, hfloor, last_residue t (r^(j+1)) _ _ h,
      second_moment ht (pow_pos hr.pos _) _ h⟩
  by_cases simple : ∃ m p : ℕ, 1 < m ∧ p.Prime ∧ m.Coprime p ∧ n = m*p
  · obtain ⟨m,p,hm,hp,hcop,heq⟩ := simple
    have hd := diff m p 0 hp hcop (by simpa using heq)
    simp only [zero_add, pow_one, pow_zero, mul_one] at hd
    exact hsimple m p z hm hp hcop (heq ▸ compatible) (cleared_layer m.divisors p _ _ hd)
  · have powerful : ∀ r : ℕ, r.Prime → r ∣ n → r^2 ∣ n := by
      intro r hr hdvd
      obtain ⟨m,k,hm,hcop,heq⟩ := prime_block hn hnp hr hdvd
      cases k with
      | zero => exact (simple ⟨m,r,hm,hr,hcop,by simpa using heq⟩).elim
      | succ j =>
        rw [heq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _
    have hn1 : n ≠ 1 := by simpa using hnp 2 0 Nat.prime_two
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    obtain ⟨m,k,hm,hcop,heq⟩ := prime_block hn hnp hp (Nat.minFac_dvd n)
    cases k with
    | zero => exact simple ⟨m,p,hm,hp,hcop,by simpa using heq⟩
    | succ j =>
      have hd := diff m p (j+1) hp hcop heq
      exact hpower m p j z hm hp hcop (heq ▸ powerful) (heq ▸ compatible)
        (cleared_layer m.divisors (p^(j+2)) _ _ hd)

end OMA.R_mo_315770_R1_H2_R2
