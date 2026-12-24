import OMAStatements.S_oeis_a334339

/-!
Reduce to powers of one fixed exceptional modulus. The large-prime
argument uses the four-prime case of Maynard, Dense clusters of primes
in subsets, Theorem 3.4. Use forms f(i)*c(i)^3*(n+2)-1 with distinct
slopes. Among four recurring indices keep two fixed and vary the third.
-/

namespace OMA.R_oeis_a334339_R2

open ArithmeticFunction

/-- Two products sharing the same factor A modulo cubes yield a ratio
of two prescribed classes, even after excluding any fixed primes. -/
def H1 : Prop :=
  (∀ f : ℕ → ℕ, (∀ i, 0 < f i) → ∃ i j A : ℕ, i < j ∧
    ∀ R a : ℕ, (a = f i ∨ a = f j) →
      ∃ p q r t : ℕ, R < p ∧ p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        (p+1)*(q+1)*(r+1) = a*A*t^3) →
  ∀ f : ℕ → ℕ, (∀ i, 0 < f i) → ∃ i j : ℕ, i < j ∧
    ∀ R : ℕ, 0 < R → ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧
      sigma 1 x = f i * f j ^ 2 * t ^ 3

/-- A finite exceptional modulus suffices for reproducing divisor sums
up to a cube factor with arbitrary support exclusions. -/
def H2 : Prop :=
  (∀ f : ℕ → ℕ, (∀ i, 0 < f i) → ∃ i j : ℕ, i < j ∧
    ∀ R : ℕ, 0 < R → ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧
      sigma 1 x = f i * f j ^ 2 * t ^ 3) →
  ∃ b : ℕ, (fun b : ℕ => 0 < b ∧
      ∀ n : ℕ, 0 < n → b.Coprime n → ∀ R : ℕ, 0 < R →
        ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧ sigma 1 x = sigma 1 n * t ^ 3) b

/-- Prime-cluster input. Here A absorbs the two common slopes. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ, (∀ i, 0 < f i) → ∃ i j A : ℕ, i < j ∧
    ∀ R a : ℕ, (a = f i ∨ a = f j) →
      ∃ p q r t : ℕ, R < p ∧ p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        (p+1)*(q+1)*(r+1) = a*A*t^3

/-- Remaining problem at powers of the least exceptional modulus.
One may prescribe finitely many primes outside the modulus to avoid. -/
def H4 : Prop :=
  let good := fun b : ℕ => 0 < b ∧
      ∀ n : ℕ, 0 < n → b.Coprime n → ∀ R : ℕ, 0 < R →
        ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧ sigma 1 x = sigma 1 n * t ^ 3
  ∀ b : ℕ, good b → (∀ c : ℕ, good c → b ≤ c) →
    ∀ k D : ℕ, 0 < D → b.Coprime D →
      ∃ y u : ℕ, 0 < y ∧ D.Coprime y ∧ b^k ∣ y ∧ sigma 1 y = u^3

private theorem splitOff (b n : ℕ) (hn : 0 < n) :
    ∃ k D : ℕ, 0 < D ∧ b.Coprime D ∧ n ∣ b^k*D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : b.Coprime n
    · exact ⟨0,n,hn,h,by simp⟩
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show b.gcd n ≠ 1 from h)
    have pb := dvd_trans hg (Nat.gcd_dvd_left b n)
    obtain ⟨v,hv⟩ := dvd_trans hg (Nat.gcd_dvd_right b n)
    subst n
    have vp : 0 < v := Nat.pos_of_mul_pos_left hn
    obtain ⟨k,D,hD,co,dv⟩ := ih v (by nlinarith [hp.one_lt]) vp
    exact ⟨k+1,D,hD,co,by rw [pow_succ',mul_assoc]; exact mul_dvd_mul pb dv⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a334339.main := by
  classical
  intro mix finite primes small n hn
  let good := fun b : ℕ => 0 < b ∧
      ∀ n : ℕ, 0 < n → b.Coprime n → ∀ R : ℕ, 0 < R →
        ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧ sigma 1 x = sigma 1 n * t ^ 3
  have ex : ∃ b, good b := finite (mix primes)
  let b := Nat.find ex
  have hb : good b := Nat.find_spec ex
  obtain ⟨k,D,hD,co,dv⟩ := splitOff b n hn
  obtain ⟨y,u,hy,cy,dy,sy⟩ := small b hb (fun _ hc => Nat.find_min' ex hc) k D hD co
  obtain ⟨v,r,hv,cv,sv⟩ := hb.2 D hD co (D*y) (by positivity)
  obtain ⟨w,s,hw,cw,sw⟩ := hb.2 D hD co (D*y*v) (by positivity)
  have dn : n ∣ D*y*v*w := by
    have dl : n ∣ D*y := by
      rw [mul_comm]
      exact dvd_trans dv (mul_dvd_mul dy (dvd_refl _))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dl _) _
  obtain ⟨m,hm⟩ := dn
  have pm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < n*m by rw [← hm]; positivity)
  refine ⟨m,pm,sigma 1 D*u*r*s,?_⟩
  rw [mul_comm m, ← hm,isMultiplicative_sigma.map_mul_of_coprime cw,
    isMultiplicative_sigma.map_mul_of_coprime cv,isMultiplicative_sigma.map_mul_of_coprime cy,
    sy,sv,sw]
  ring

end OMA.R_oeis_a334339_R2
