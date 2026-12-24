import OMAReductions.R_oeis_a002620_R1

-- Reduction oeis-a002620.R1.H1.R2 of step oeis-a002620.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_oeis_a002620_R1_H1_R2


/-- Powers of two use the first four powers of two, then the multiples of 9. -/
lemma dyadic_bound (r : ℕ) :
    let c := if r < 4 then 2^r else 9*(r-3)
    0 < c ∧ c^3 ≤ 2^(2*r+3) := by
  dsimp only
  split
  · interval_cases r <;> norm_num
  · have aux (s : ℕ) : (9*s)^3 ≤ 2^(2*(s+3)+3) := by
      induction s with
      | zero => norm_num
      | succ s ih =>
        by_cases small : s < 2
        · interval_cases s <;> norm_num
        have ratio : (9*(s+1))^3 ≤ 4*(9*s)^3 := by
          obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ s)
          rw [ha]
          nlinarith [Nat.zero_le (a^3),Nat.zero_le (a^2)]
        rw [show 2*(s.succ+3)+3 = 2+(2*(s+3)+3) by omega, pow_add]
        exact ratio.trans (Nat.mul_le_mul_left 4 ih)
    have bound := aux (r-3)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ r)] at bound
    exact ⟨by omega,bound⟩

lemma dyadic_inj : Function.Injective (fun r : ℕ => if r < 4 then 2^r else 9*(r-3)) := by
  have mono : StrictMono (fun r : ℕ => if r < 4 then 2^r else 9*(r-3)) := by
    apply strictMono_nat_of_lt_succ
    intro r
    by_cases h : r < 4
    · interval_cases r <;> norm_num
    · split_ifs <;> omega
  exact mono.injective

lemma separated {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (r s : ℕ) :
    (if r < 4 then 2^r else 9*(r-3)) ≠ 2^s*p := by
  intro eq
  split at eq
  · have dv : p ∣ 2^r := by rw [eq]; exact dvd_mul_left _ _
    have := Nat.le_of_dvd (by norm_num : 0 < 2) (hp.dvd_of_dvd_pow dv)
    have := hp.two_le
    omega
  · have dv : 9 ∣ 2^s*p := by rw [← eq]; exact dvd_mul_right _ _
    have cp : Nat.Coprime 9 (2^s) := Nat.Coprime.pow_right s (by decide)
    rcases hp.eq_one_or_self_of_dvd 9 (cp.dvd_of_dvd_mul_left dv) with bad|bad
    · omega
    · rw [← bad] at hp; norm_num at hp

lemma odd_code_inj {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ 2) (eq : 2^r*p = 2^s*q) : p = q ∧ r = s := by
  have dv : p ∣ 2^s*q := by rw [← eq]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp dv with h|h
  · have := Nat.le_of_dvd (by norm_num : 0 < 2) (hp.dvd_of_dvd_pow h)
    have := hp.two_le
    omega
  · have e := (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
    subst q
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 2)
      (Nat.eq_of_mul_eq_mul_right hp.pos eq)⟩

lemma odd_bound {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (r : ℕ) :
    0 < 2^r*p ∧ (2^r*p)^3 ≤ p^(2*r+3) := by
  have lo : 3 ≤ p := by have := hp.two_le; omega
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, pow_add, pow_mul, ← pow_mul, mul_comm r 3, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith : 2^3 ≤ p^2) _)

lemma index_eq {m x : ℕ} (lo : m*m < x) (hi : x < m*m+m) : x.sqrt = m := by
  have low := Nat.lt_succ_sqrt x
  have high := Nat.sqrt_le x
  rcases lt_trichotomy x.sqrt m with h|h|h
  · have := Nat.mul_le_mul (show x.sqrt.succ ≤ m from h) (show x.sqrt.succ ≤ m from h)
    omega
  · exact h
  · have := Nat.mul_le_mul (show m+1 ≤ x.sqrt from h) (show m+1 ≤ x.sqrt from h)
    nlinarith

/-- The number of indices up to M whose open interval contains any
proper prime power is at most the cube root of M² + M. -/
lemma sparse (S : Finset ℕ) (M : ℕ)
    (h : ∀ m ∈ S, m ≤ M ∧ ∃ p r : ℕ, p.Prime ∧
      m*m < p^(2*r+3) ∧ p^(2*r+3) < m*m+m) :
    S.card ^ 3 ≤ M*M+M := by
  classical
  choose! p r prime lo hi using fun m hm => (h m hm).2
  let c (m : ℕ) := if p m = 2 then
    (if r m < 4 then 2^(r m) else 9*(r m-3)) else 2^(r m)*p m
  have bounds (m : ℕ) (hm : m ∈ S) : 0 < c m ∧ c m ^ 3 ≤ M*M+M := by
    have b : 0 < c m ∧ c m ^ 3 ≤ p m ^ (2*r m+3) := by
      unfold c
      split
      · rename_i e
        rw [e]
        exact dyadic_bound _
      · exact odd_bound (prime m hm) (by assumption) _
    have le := (h m hm).1
    exact ⟨b.1, b.2.trans ((hi m hm).le.trans (Nat.add_le_add (Nat.mul_le_mul le le) le))⟩
  have inj : Set.InjOn c ↑S := by
    intro i hii j hjj eq
    have ii : i ∈ S := hii
    have jj : j ∈ S := hjj
    have same : p i = p j ∧ r i = r j := by
      unfold c at eq
      by_cases a : p i = 2 <;> by_cases b : p j = 2
      · rw [if_pos a, if_pos b] at eq
        exact ⟨a.trans b.symm, dyadic_inj eq⟩
      · rw [if_pos a, if_neg b] at eq
        exact (separated (prime j jj) b _ _ eq).elim
      · rw [if_neg a, if_pos b] at eq
        exact (separated (prime i ii) a _ _ eq.symm).elim
      · rw [if_neg a, if_neg b] at eq
        exact odd_code_inj (prime i ii) (prime j jj) a eq
    have ei := index_eq (lo i ii) (hi i ii)
    rw [same.1, same.2] at ei
    exact ei.symm.trans (index_eq (lo j jj) (hi j jj))
  by_cases ne : S.Nonempty
  · obtain ⟨u,hu,top⟩ := S.exists_max_image c ne
    have card := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc 1 (c u)) c
      (fun m hm => Finset.mem_Icc.mpr ⟨(bounds m hm).1, top m hm⟩) inj
    rw [Nat.card_Icc, Nat.add_sub_cancel] at card
    exact (Nat.pow_le_pow_left card 3).trans (bounds u hu).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

lemma interval_power {m n : ℕ} (low : m*m < n) (high : n < m*m+m)
    (pp : IsPrimePow n) :
    n.Prime ∨ ∃ p r : ℕ, p.Prime ∧ p^(2*r+3) = n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp pp
  rcases Nat.even_or_odd k with ⟨a,ha⟩|⟨a,ha⟩
  · rw [ha,pow_add] at low high
    by_cases h : p^a ≤ m
    · exact (not_lt_of_ge (Nat.mul_le_mul h h) low).elim
    · have le : m+1 ≤ p^a := by omega
      nlinarith [Nat.mul_le_mul le le]
  · by_cases h : k = 1
    · left; simpa [h] using hp
    · exact Or.inr ⟨p,a-1,hp,by rw [show 2*(a-1)+3 = k by omega]⟩

/-- A positive von Mangoldt sum only requests a prime power. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m →
    0 < ∑ x ∈ Finset.Ioo (m*m) (m*m+m), ArithmeticFunction.vonMangoldt x

/-- Check the prime conclusion only at the sparse indices arising from
odd powers of primes of exponent at least three. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime →
    let x := p^(2*r+3)
    let m := x.sqrt
    2 ≤ m → m*m < x → x < m*m+m →
      ∃ q : ℕ, q.Prime ∧ m*m < q ∧ q < m*m+m

theorem main : H1 → H2 → OMA.R_oeis_a002620_R1.H1 := by
  intro cover extra m hm
  obtain ⟨x,hx,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (cover m hm).ne'
  obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hx
  rcases interval_power lo hi (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ne) with
    prime | ⟨p,r,hp,rfl⟩
  · exact ⟨x,prime,lo,hi⟩
  · have repair := extra p r hp
    dsimp only at repair
    rw [index_eq lo hi] at repair
    exact repair hm lo hi

end OMA.R_oeis_a002620_R1_H1_R2
