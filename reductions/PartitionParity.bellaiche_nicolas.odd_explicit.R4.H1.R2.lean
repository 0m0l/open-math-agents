import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4
import Mathlib
open PowerSeries Finset
namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R2
-- Credit: @bravehon8690

/-- Jacobi's odd-square support identity in characteristic two. -/
def H1 : Prop := ∀ n : ℕ,
    coeff n (X * pentagonalSeries (ZMod 2) ^ 24) ≠ 0 ↔ ∃ u : ℕ, Odd u ∧ u^2 = n

/-- Bennett, Martin, O'Bryant and Rechnitzer, Explicit bounds for primes
in arithmetic progressions, Corollary 1.6 with q=8 and a=5.
https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf -/
def H2 : Prop := ∀ y : ℝ, 3200 ≤ y →
    y / (4 * Real.log y) <
      (((range (⌊y⌋₊ + 1)).filter fun p => Nat.Prime p ∧ p % 8 = 5).card : ℝ)

theorem residues (u : ℕ) :
    (u^2 % 8 = 1 ∧ u % 2 = 1) ∨ (u^2 % 8 = 4 ∧ u % 4 = 2) ∨ u^2 % 8 = 0 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt u (by decide : 0 < 8)
  generalize e : u % 8 = r at *
  interval_cases r <;> norm_num <;> omega

theorem represent {p : ℕ} (hp : p.Prime) (hm : p % 8 = 5) :
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ u^2 + 4*v^2 = p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have h : (a%2 = 1 ∧ b%4 = 2) ∨ (b%2 = 1 ∧ a%4 = 2) := by
    have := residues a
    have := residues b
    omega
  rcases h with h|h
  · refine ⟨a,b/2,⟨a/2,by omega⟩,⟨b/4,by omega⟩,?_⟩
    have z : 2*(b/2) = b := by omega
    rw [show 4*(b/2)^2 = b^2 by rw [← show (2:ℕ)^2 = 4 by decide, ← mul_pow, z]]
    exact e
  · refine ⟨b,a/2,⟨b/2,by omega⟩,⟨a/4,by omega⟩,?_⟩
    have z : 2*(a/2) = a := by omega
    rw [show 4*(a/2)^2 = a^2 by rw [← show (2:ℕ)^2 = 4 by decide, ← mul_pow, z]]
    exact (add_comm _ _).trans e

/-- In the weighted representation the two cross-products have sum at most
p/2. Thus their squares being equal mod p forces equality over the naturals. -/
theorem unique_sq {p x y u v : ℕ} (hp : p.Prime)
    (hx : Odd x) (hv : Odd v)
    (e : x^2+4*y^2=p) (f : u^2+4*v^2=p) : x^2=u^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have sumlt : x*v+u*y < p := by
    have h1 : 4*(x*v) ≤ x^2+4*v^2 := by nlinarith [sq_nonneg ((x:ℤ)-2*v)]
    have h2 : 4*(u*y) ≤ u^2+4*y^2 := by nlinarith [sq_nonneg ((u:ℤ)-2*y)]
    have := hp.pos
    omega
  have h : ((↑(x*v) : ZMod p))^2 = (↑(u*y) : ZMod p)^2 := by
    have a : (x:ZMod p)^2 + 4*y^2 = 0 := by
      have z := congrArg (Nat.cast : ℕ → ZMod p) e
      push_cast at z
      simpa using z
    have b : (u:ZMod p)^2 + 4*v^2 = 0 := by
      have z := congrArg (Nat.cast : ℕ → ZMod p) f
      push_cast at z
      simpa using z
    push_cast
    linear_combination (v:ZMod p)^2 * a - (y:ZMod p)^2 * b
  have same : x*v = u*y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
    · have zero : (↑(x*v+u*y) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hv
      exact (Nat.not_dvd_of_pos_of_lt (by positivity) sumlt dv).elim
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  calc
    x^2*p = x^2*(u^2+4*v^2) := by rw [f]
    _ = x^2*u^2+4*(x*v)^2 := by ring
    _ = u^2*(x^2+4*y^2) := by rw [same]; ring
    _ = u^2*p := by rw [e]

theorem support (jacobi : H1) {p : ℕ} (hp : p.Prime) (hm : p % 8 = 5) :
    coeff p ((X * pentagonalSeries (ZMod 2)^24)^5) ≠ 0 := by
  let F := X * pentagonalSeries (ZMod 2)^24
  obtain ⟨u,v,hu,hv,e⟩ := represent hp hm
  have pow : F^4 = PowerSeries.expand 4 (by decide) F :=
    OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.PartitionTransfer.char_two_expand F 2
  change coeff p (F^5) ≠ 0
  rw [show F^5 = F * F^4 by ring, pow, coeff_mul]
  have mem : (u^2,4*v^2) ∈ HasAntidiagonal.antidiagonal p :=
    HasAntidiagonal.mem_antidiagonal.mpr e
  rw [sum_eq_single_of_mem _ mem]
  · change coeff (u^2) F * coeff (4*v^2) (PowerSeries.expand 4 (by decide) F) ≠ 0
    rw [coeff_expand, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide)]
    exact mul_ne_zero ((jacobi _).mpr ⟨u,hu,rfl⟩) ((jacobi _).mpr ⟨v,hv,rfl⟩)
  · rintro ⟨i,j⟩ hij ne
    have sum : i+j=p := HasAntidiagonal.mem_antidiagonal.mp hij
    change coeff i F * coeff j (PowerSeries.expand 4 (by decide) F) = 0
    rw [coeff_expand]
    by_cases div : 4 ∣ j
    · rw [if_pos div]
      by_contra h
      obtain ⟨x,hx,ex⟩ := (jacobi i).mp (left_ne_zero_of_mul h)
      obtain ⟨y,_,ey⟩ := (jacobi (j/4)).mp (right_ne_zero_of_mul h)
      have el : x^2+4*y^2=p := by rw [ex,ey,Nat.mul_div_cancel' div,sum]
      have eq := unique_sq hp hx hv el e
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    · simp [div]


theorem window {y : ℝ} (a b k c : ℕ) (lo : (a:ℝ) ≤ y) (hi : y < (b:ℝ))
    (pow : 2^k ≤ a) (arith : 3*b ≤ 10*k*c)
    (count : c ≤ ((range (a/8+1)).filter fun i =>
      8*i+5 ≤ a ∧ (8*i+5).minFac = 8*i+5).card) :
    y / (5 * Real.log y) ≤
      (((range (⌊y⌋₊ + 1)).filter fun p => Nat.Prime p ∧ p % 8 = 5).card : ℝ) := by
  have h1 : (2:ℝ)^k ≤ y := le_trans (by exact_mod_cast pow) lo
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : (k:ℝ)*2/3 ≤ Real.log y := by
    nlinarith [Real.log_two_gt_d9,show (0:ℝ) ≤ k by positivity]
  have h4 : 3*(b:ℝ) ≤ 10*k*c := by exact_mod_cast arith
  have ypos : 0 < y := lt_of_lt_of_le (by positivity) h1
  have logpos : 0 < Real.log y := by
    have pos : 0 < (k:ℝ)*c := by nlinarith
    nlinarith [show (0:ℝ) ≤ c by positivity]
  apply le_trans (b:=(c:ℝ))
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0:ℝ) ≤ c by positivity]
  · norm_cast
    refine count.trans (card_le_card_of_injOn (fun i => 8*i+5) ?_ ?_)
    · intro i h
      obtain ⟨_,le,pr⟩ := mem_filter.mp h
      have z := Nat.le_floor lo
      change (8*i+5) ∈ (range (⌊y⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ p % 8 = 5)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_def_minFac.mpr ⟨by omega,pr⟩,by omega⟩
    · intro i _ j _ e
      dsimp at e
      omega

theorem prime_count (tail : H2) (y : ℝ) (hy : 32 ≤ y) :
    y / (5 * Real.log y) ≤
      (((range (⌊y⌋₊ + 1)).filter fun p => Nat.Prime p ∧ p % 8 = 5).card : ℝ) := by
  have lo : ((32:ℕ):ℝ) ≤ y := by simpa using hy
  rcases lt_or_ge y ((50:ℕ):ℝ) with hi|lo
  · exact window 32 50 5 3 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((66:ℕ):ℝ) with hi|lo
  · exact window 50 66 5 4 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((120:ℕ):ℝ) with hi|lo
  · exact window 66 120 6 6 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((160:ℕ):ℝ) with hi|lo
  · exact window 120 160 6 8 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((233:ℕ):ℝ) with hi|lo
  · exact window 160 233 7 10 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((326:ℕ):ℝ) with hi|lo
  · exact window 233 326 7 14 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((480:ℕ):ℝ) with hi|lo
  · exact window 326 480 8 18 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((640:ℕ):ℝ) with hi|lo
  · exact window 480 640 8 24 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((840:ℕ):ℝ) with hi|lo
  · exact window 640 840 9 28 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((1170:ℕ):ℝ) with hi|lo
  · exact window 840 1170 9 39 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((1666:ℕ):ℝ) with hi|lo
  · exact window 1170 1666 10 50 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((2200:ℕ):ℝ) with hi|lo
  · exact window 1666 2200 10 66 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((3043:ℕ):ℝ) with hi|lo
  · exact window 2200 3043 11 83 lo hi (by decide) (by decide) (by decide +kernel)
  rcases lt_or_ge y ((3200:ℕ):ℝ) with hi|lo
  · exact window 3043 3200 11 111 lo hi (by decide) (by decide) (by decide +kernel)
  have lp := Real.log_pos (by linarith : 1 < y)
  exact (div_le_div_of_nonneg_left (by linarith) (by positivity)
    (by linarith : 4*Real.log y ≤ 5*Real.log y)).trans (tail y (by simpa using lo)).le

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.H1 := by
  intro jacobi primes y hy
  refine (prime_count primes y hy).trans ?_
  norm_cast
  apply card_le_card
  intro p hp
  obtain ⟨mem,pr,md⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem,support jacobi pr md⟩

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R2

