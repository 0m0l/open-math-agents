import OMAReductions.R_oeis_a292581_R1_H2_R1

/-!
The classical congruence identities for the Erdős–Straus equation cover the
prime denominators congruent to 2 mod 3, 3 mod 4, 5 mod 8, or 2 or 3 mod 5.
Scaling then leaves just two prime residue classes modulo 120.
See Christian Elsholtz and Terence Tao, "Counting the number of solutions to
the Erdős–Straus equation on unit fractions", Introduction, arXiv:1107.1010.
Credit: @KGH1113
-/

namespace OMA.R_oeis_a292581_R1_H2_R1_H2_R1

private theorem by_products {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z)
    (h : 4*x*y*z = n*(y*z + x*z + x*y)) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hq : (4 : ℚ)*x*y*z = n*((y : ℚ)*z + (x : ℚ)*z + (x : ℚ)*y) := by exact_mod_cast h
  have n0 : (n : ℚ) ≠ 0 := by positivity
  have x0 : (x : ℚ) ≠ 0 := by positivity
  have y0 : (y : ℚ) ≠ 0 := by positivity
  have z0 : (z : ℚ) ≠ 0 := by positivity
  field_simp
  linarith only [hq]

private theorem multiple {p k : ℕ} (h : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z)) (hk : 0 < k) :
    (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / (p*k : ℕ) = 1 / x + 1 / y + 1 / z) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨x*k,y*k,z*k,by positivity,by positivity,by positivity,?_⟩
  simpa only [Nat.cast_mul, div_mul_eq_div_div, add_div] using
    congrArg (fun q : ℚ => q / k) he

private theorem modThree {n : ℕ} (hn : 0<n) (hm : n%3=2) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) := by
  let t := (n+1)/3
  have ht : 0<t := by dsimp [t]; omega
  have h : n+1=3*t := by dsimp [t]; omega
  apply by_products (x:=t) (y:=n) (z:=n*t) hn ht hn (by positivity)
  linear_combination (norm := ring1) (n*n*t)*h.symm

private theorem modFour {n : ℕ} (hn : 0<n) (hm : n%4=3) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) := by
  let t := (n+1)/4
  have ht : 0<t := by dsimp [t]; omega
  have h : n+1=4*t := by dsimp [t]; omega
  apply by_products (x:=t) (y:=2*n*t) (z:=2*n*t) hn ht (by positivity) (by positivity)
  linear_combination (norm := ring1) (4*n*n*t*t)*h.symm

private theorem modEight {n : ℕ} (hn : 0<n) (hm : n%8=5) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) := by
  let t := (n+3)/8
  have ht : 0<t := by dsimp [t]; omega
  have h : n+3=8*t := by dsimp [t]; omega
  apply by_products (x:=2*t) (y:=n*t) (z:=2*n*t) hn (by positivity) (by positivity) (by positivity)
  linear_combination (norm := ring1) (2*n*n*t*t)*h.symm

private theorem modTwentyLeft {n : ℕ} (hn : 0<n) (hm : n%20=17) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) := by
  let t := (n+3)/20
  have ht : 0<t := by dsimp [t]; omega
  have h : n+3=20*t := by dsimp [t]; omega
  apply by_products (x:=5*t) (y:=2*n*t) (z:=10*n*t) hn (by positivity) (by positivity) (by positivity)
  linear_combination (norm := ring1) (20*n*n*t*t)*h.symm

private theorem modTwentyRight {n : ℕ} (hn : 0<n) (hm : n%20=13) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) := by
  let t := (3*n+1)/20
  have ht : 0<t := by dsimp [t]; omega
  have h : 3*n+1=20*t := by dsimp [t]; omega
  apply by_products (x:=5*n*t) (y:=2*t) (z:=10*t) hn (by positivity) (by positivity) (by positivity)
  linear_combination (norm := ring1) (20*n*t*t)*h.symm

private theorem small {p : ℕ} (hp : p.Prime) (h : p≤500)
    (r : p%120=1 ∨ p%120=49) : (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) := by
  have opts : p=1 ∨ p=49 ∨ p=121 ∨ p=169 ∨ p=241 ∨ p=289 ∨ p=361 ∨ p=409 ∨ p=481 := by omega
  rcases opts with h|h|h|h|h|h|h|h|h <;> subst p <;> try norm_num at hp
  · exact ⟨62,2169,134478,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨104,9816,15951,by decide,by decide,by decide,by norm_num⟩

/-- The remaining primes in the first residue class. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 500 < p → p%120=1 → (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z)

/-- The remaining primes in the second residue class. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 500 < p → p%120=49 → (
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z)

theorem main : H1 → H2 → OMA.R_oeis_a292581_R1_H2_R1.H2 := by
  intro first second n _ hn
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
  apply multiple (k:=k) _ (Nat.pos_of_ne_zero (fun hk => by subst k; simp at hn))
  by_cases m3 : p%3=2
  · exact modThree hp.pos m3
  by_cases m4 : p%4=3
  · exact modFour hp.pos m4
  by_cases m8 : p%8=5
  · exact modEight hp.pos m8
  by_cases m17 : p%20=17
  · exact modTwentyLeft hp.pos m17
  by_cases m13 : p%20=13
  · exact modTwentyRight hp.pos m13
  have oddp : p%2=1 := by
    rcases hp.eq_two_or_odd with he|ho
    · omega
    · exact ho
  have rem3 : p%3≠0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with he|he <;> omega
  have rem5 : p%5≠0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with he|he <;> omega
  have table : ∀ i : Fin 120, i.val%2=1 ∧ i.val%3≠0 ∧ i.val%5≠0 ∧
      i.val%3≠2 ∧ i.val%4≠3 ∧ i.val%8≠5 ∧ i.val%20≠17 ∧ i.val%20≠13 →
      i.val=1 ∨ i.val=49 := by decide
  have r : p%120=1 ∨ p%120=49 := by
    apply table ⟨p%120, Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 120),
      Nat.mod_mod_of_dvd p (by decide : 3 ∣ 120), Nat.mod_mod_of_dvd p (by decide : 4 ∣ 120),
      Nat.mod_mod_of_dvd p (by decide : 5 ∣ 120), Nat.mod_mod_of_dvd p (by decide : 8 ∣ 120),
      Nat.mod_mod_of_dvd p (by decide : 20 ∣ 120)]
    exact ⟨oddp,rem3,rem5,m3,m4,m8,m17,m13⟩
  by_cases h : p≤500
  · exact small hp h r
  rcases r with hr|hr
  · exact first p hp (by omega) hr
  · exact second p hp (by omega) hr

end OMA.R_oeis_a292581_R1_H2_R1_H2_R1
