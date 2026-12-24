import OMAReductions.R_oeis_a333820_R1
import Mathlib

-- Reduction oeis-a333820.R1.H2.R2 of step oeis-a333820.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a333820_R1_H2_R2

open OMA.S_oeis_a333820

/-- Closure of representable indices under doubling. Proved below by lift_count. -/
def H1 : Prop := ∀ n : ℕ, 0 < a n → 0 < a (2*n)

/-- The remaining indices are odd and admit no representation by a prime-power
totient plus a power of two times a prime-power totient. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n →
  (¬ ∃ u v i j d : ℕ, u.Prime ∧ v.Prime ∧
    u ^ i * (u - 1) + 2 ^ d * (v ^ j * (v - 1)) = 2 * n) →
  ∃ p k r : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < r ∧ 4 ∣ r.totient ∧
    p ^ k * (p - 1) + r.totient = 2 * n

/-- Every prime factor of x is at most b+1, since p-1 divides φ(x). -/
lemma bound_arg {x b : ℕ} (hx : 0 < x) (hb : x.totient ≤ b) :
    x ≤ b * ∏ i ∈ Finset.Icc 1 (b+1), i := by
  have hsub : x.primeFactors ⊆ Finset.Icc 1 (b+1) := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hx) (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime h] at hle
    exact Finset.mem_Icc.mpr ⟨h.pos, by omega⟩
  have hpos : 0 < ∏ p ∈ x.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  refine (Nat.le_mul_of_pos_right x hpos).trans ?_
  rw [← Nat.totient_mul_prod_primeFactors]
  exact Nat.mul_le_mul hb (Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun _ _ => Nat.zero_le _) (fun _ hi _ => (Finset.mem_Icc.mp hi).1))

lemma count_iff (n : ℕ) : 0 < a n ↔
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q.totient + r.totient = 2 * n := by
  let B := (2*n) * ∏ i ∈ Finset.Icc 1 (2*n+1), i
  have hf : {x : ℕ × ℕ | 0 < x.1 ∧ x.1 ≤ x.2 ∧
      x.1.totient + x.2.totient = 2 * n}.Finite := by
    apply ((Set.finite_Iic B).prod (Set.finite_Iic B)).subset
    rintro ⟨q,r⟩ ⟨hq, hqr, he⟩
    change q.totient + r.totient = 2 * n at he
    exact ⟨bound_arg hq (by dsimp; omega), bound_arg (hq.trans_le hqr) (by dsimp; omega)⟩
  unfold a
  rw [Set.ncard_pos hf]
  constructor
  · rintro ⟨⟨q,r⟩, hq, hqr, he⟩
    exact ⟨q, r, hq, hq.trans_le hqr, he⟩
  · rintro ⟨q, r, hq, hr, he⟩
    rcases le_total q r with h|h
    · exact ⟨(q,r), hq, h, he⟩
    · exact ⟨(r,q), hr, h, (Nat.add_comm _ _).trans he⟩

lemma double_phi (q : ℕ) (hq : 0 < q) : ∃ r : ℕ, 0 < r ∧ r.totient = 2 * q.totient := by
  rcases Nat.even_or_odd q with h|h
  · exact ⟨2*q, by omega, Nat.totient_two_mul_of_even h⟩
  · refine ⟨2*(2*q), by omega, ?_⟩
    rw [Nat.totient_two_mul_of_even (show Even (2*q) from ⟨q, by omega⟩),
      Nat.totient_two_mul_of_odd h]

lemma lift_count (n : ℕ) (h : 0 < a n) : 0 < a (2*n) := by
  obtain ⟨q,r,hq,hr,he⟩ := (count_iff n).mp h
  obtain ⟨s,hs,h1⟩ := double_phi q hq
  obtain ⟨t,ht,h2⟩ := double_phi r hr
  exact (count_iff _).mpr ⟨s,t,hs,ht,by omega⟩


/-- An odd argument with two distinct prime factors would contribute two
even factors to the totient. Strip one prime at a time. -/
lemma odd_pp (x : ℕ) (ho : Odd x) (hx : 1 < x) (h4 : ¬ 4 ∣ x.totient) :
    ∃ p k : ℕ, p.Prime ∧ x = p ^ (k+1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    obtain ⟨p,hp,y,rfl⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    obtain ⟨hop,hoy⟩ := Nat.odd_mul.mp ho
    have hp2 := hp.two_le
    have hy : 0 < y := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
    have hlt : y < p*y := by nlinarith
    by_cases hpy : p ∣ y
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpy] at h4
      have hy1 : 1 < y := by
        have := Nat.le_of_dvd hy hpy
        omega
      obtain ⟨q,k,hq,eq⟩ := ih y hlt hoy hy1 (fun hd => h4 (dvd_mul_of_dvd_right hd p))
      rw [eq] at hpy
      have epq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpy)
      exact ⟨q,k+1,hq,by rw [eq, epq, pow_succ' q (k+1)]⟩
    · by_cases e : y = 1
      · exact ⟨p,0,hp,by simp [e]⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpy] at h4
      rw [Nat.odd_iff] at hop hoy
      have hpd : 2 ∣ p-1 := by omega
      have hyd := even_iff_two_dvd.mp (Nat.totient_even (show 2 < y by omega))
      exact False.elim (h4 (Nat.mul_dvd_mul hpd hyd))

lemma odd_shape_aux (x : ℕ) (ho : Odd x) (h : x.totient % 4 = 2) :
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ x.totient = p ^ k * (p - 1) := by
  have hx := Nat.totient_le x
  obtain ⟨p,k,hp,rfl⟩ := odd_pp x ho (by omega) (by omega)
  rw [Nat.totient_prime_pow_succ hp] at h ⊢
  have hpo : Odd p := (Nat.odd_mul.mp (by rwa [← pow_succ' p k] : Odd (p * p ^ k))).1
  refine ⟨p,k,hp,?_,rfl⟩
  rw [Nat.odd_iff] at hpo
  by_contra e
  have hd : 4 ∣ p ^ k * (p-1) := dvd_mul_of_dvd_right (by omega) _
  omega

lemma odd_shape (q : ℕ) (h : q.totient % 4 = 2) :
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ q.totient = p ^ k * (p - 1) := by
  rcases Nat.even_or_odd q with hq|hq
  · obtain ⟨s,rfl⟩ := even_iff_two_dvd.mp hq
    rcases Nat.even_or_odd s with hs|hs
    · rw [Nat.totient_two_mul_of_even hs] at h ⊢
      have ht : s.totient = 1 := by
        by_cases e : 2 < s
        · have := Nat.even_iff.mp (Nat.totient_even e)
          omega
        have := Nat.totient_le s
        omega
      exact ⟨3,0,by decide,by decide,by rw [ht]; decide⟩
    · rw [Nat.totient_two_mul_of_odd hs] at h ⊢
      exact odd_shape_aux s hs h
  · exact odd_shape_aux q hq h


/-- For odd indices above one, this search for a prime power and a
complementary totient is necessary as well as sufficient. -/
lemma odd_iff (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    0 < a n ↔ ∃ p k r : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < r ∧ 4 ∣ r.totient ∧
      p ^ k * (p - 1) + r.totient = 2 * n := by
  rw [count_iff]
  constructor
  · rintro ⟨q,r,hq,hr,he⟩
    have hq1 := @Nat.odd_totient_iff_eq_one q
    have hr1 := @Nat.odd_totient_iff_eq_one r
    rw [Nat.odd_iff] at ho hq1 hr1
    have hor : q.totient % 4 = 2 ∨ r.totient % 4 = 2 := by omega
    rcases hor with h|h
    · obtain ⟨p,k,hp,hm,hv⟩ := odd_shape q h
      exact ⟨p,k,r,hp,hm,hr,by omega,by omega⟩
    · obtain ⟨p,k,hp,hm,hv⟩ := odd_shape r h
      exact ⟨p,k,q,hp,hm,hq,by omega,by omega⟩
  · rintro ⟨p,k,r,hp,_,hr,_,he⟩
    exact ⟨p^(k+1),r,pow_pos hp.pos _,hr,by rwa [Nat.totient_prime_pow_succ hp]⟩

lemma goldbach_case (n : ℕ)
    (h : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u + v = 2 * n + 2) : 0 < a n := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine (count_iff n).mpr ⟨u,v,hu.pos,hv.pos,?_⟩
  rw [Nat.totient_prime hu, Nat.totient_prime hv]
  have := hu.two_le
  have := hv.two_le
  omega

lemma scale_phi (v d : ℕ) (hv : 0 < v) :
    ∃ r : ℕ, 0 < r ∧ r.totient = 2^d * v.totient := by
  induction d with
  | zero => exact ⟨v,hv,by simp⟩
  | succ d ih =>
    obtain ⟨t,ht,he⟩ := ih
    obtain ⟨r,hr,h⟩ := double_phi t ht
    exact ⟨r,hr,by rw [h, he, pow_succ', mul_assoc]⟩

/-- Taking i = j = d = 0 covers every Goldbach pair for 2n+2. -/
lemma scaled_case (n : ℕ) (h : ∃ u v i j d : ℕ, u.Prime ∧ v.Prime ∧
    u ^ i * (u - 1) + 2 ^ d * (v ^ j * (v - 1)) = 2 * n) : 0 < a n := by
  obtain ⟨u,v,i,j,d,hu,hv,he⟩ := h
  obtain ⟨r,hr,hrv⟩ := scale_phi (v^(j+1)) d (pow_pos hv.pos _)
  refine (count_iff n).mpr ⟨u^(i+1),r,pow_pos hu.pos _,hr,?_⟩
  rwa [hrv, Nat.totient_prime_pow_succ hu, Nat.totient_prime_pow_succ hv]

/-- Conversely the finite range and the tail together imply the residual search.
The finite range is the separate step oeis-a333820.R1.H1 (PR 235607). -/
lemma necessary (base : ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → 0 < a n)
    (tail : ∀ n : ℕ, 10000 < n → 0 < a n) : H1 ∧ H2 := by
  refine ⟨lift_count, ?_⟩
  intro n hn ho _
  apply (odd_iff n hn ho).mp
  rcases le_or_gt n 10000 with h|h
  · exact base n (by omega) h
  · exact tail n h

lemma all_indices (lift : H1) (residual : H2) (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hone : n = 1
    · subst n
      exact goldbach_case 1 ⟨2,2,Nat.prime_two,Nat.prime_two,rfl⟩
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      exact lift m (ih m (by omega) (by omega))
    by_cases h : ∃ u v i j d : ℕ, u.Prime ∧ v.Prime ∧
        u ^ i * (u - 1) + 2 ^ d * (v ^ j * (v - 1)) = 2 * n
    · exact scaled_case n h
    exact (odd_iff n (by omega) ho).mpr (residual n (by omega) ho h)

theorem main : H1 → H2 → OMA.R_oeis_a333820_R1.H2 := by
  intro lift residual n hn
  exact all_indices lift residual n (by omega)

end OMA.R_oeis_a333820_R1_H2_R2
