import OMAReductions.R_mo_152889_R1

/-!
# Integral transfers for the first pair of Jagy forms, Q₁ to Q₂

Source: https://mathoverflow.net/questions/152889
Credit: @1E1E1EE

Theorems below do not assume the two residual statements.

* For a multiple of 3, a nonsquare at 7, 17, 19, 23 or 41 suffices.
  We also include the earlier case of 5. If 3 and 7 divide the value,
  divisibility by any of 17, 19, 23 or 41 suffices.
* Without any assumption at 3, take two nonsquares at one of
  (5,17), (5,19), (7,11), (11,17), (11,19), (13,17), (13,19).
  In (11,19) we can even allow zero at the second prime.

The two slices x=0,1 suffice for the finite-field incidence tests.
For each pair of primes, a short propositional lemma describes the
remaining possibilities after direct transfers using both primes.
Either there are none, or the whole fibre lies on two planes. In
the latter case we get two integral images under a rotation and
its inverse. At 19 with 3 we use denominator 57. For each
rotation a linear form transverse to its axis is chosen so that
vanishing forces one of the two transfer congruences at 29.

This implements in the reverse direction the method of PR 314606.
The small maps are based on @deepqntm and @Oceanswave. The plane
tests at 29 are from @huynd2210 (note 2725467 and PR 302046).
See @czm111111, PR 270365, for the argument at 5 and @dzako,
PR 293091, for different two-prime tests. For descent see also the
work of @William7743. All imports are from the merged parent alone.
-/

namespace OMA.R_mo_152889_R1_H2_R2
open OMA.S_mo_152889

lemma transfer (x y z d a b c : ℤ) (hd : d ≠ 0)
    (he : Q₂ a b c = d^2 * Q₁ x y z)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : Q₁ x y z ∈ Rep Q₂ := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hc
  have hs : Q₂ (d*u) (d*v) (d*w) = d^2 * Q₂ u v w := by unfold Q₂; ring
  rw [hs] at he
  exact ⟨u,v,w,mul_left_cancel₀ (pow_ne_zero 2 hd) he⟩

lemma rotate (x y z d a b c : ℤ) (hd : d ≠ 0)
    (he : Q₁ a b c = d^2 * Q₁ x y z)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) :
    ∃ u v w : ℤ, Q₁ u v w = Q₁ x y z ∧ a = d*u ∧ b = d*v ∧ c = d*w := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hc
  have hs : Q₁ (d*u) (d*v) (d*w) = d^2 * Q₁ u v w := by unfold Q₁; ring
  rw [hs] at he
  exact ⟨u,v,w,mul_left_cancel₀ (pow_ne_zero 2 hd) he,rfl,rfl,rfl⟩

/-- An integral functional in the transverse plane must vanish.
The coefficients u and v certify that the trace numerator is a unit modulo p. -/
lemma vanish (n p r u v : ℤ) (hp : 2 ≤ p) (hbez : u*p + v*r = 1)
    (F : ℤ → ℤ → ℤ → ℤ)
    (hstep : ∀ x y z, Q₁ x y z = n →
      ∃ a b c d e f, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        p * (F a b c + F d e f) = r * F x y z)
    (x y z : ℤ) (h : Q₁ x y z = n) : F x y z = 0 := by
  have hpow (k : ℕ) : ∀ a b c, Q₁ a b c = n → p^k ∣ F a b c := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b c habc
      obtain ⟨i,j,l,s,t,w,h₂,h₁,h₃⟩ := hstep a b c habc
      have he : F a b c = p * (u * F a b c + v * (F i j l + F s t w)) := by
        linear_combination -(F a b c) * hbez - v * h₃
      rw [he, pow_succ']
      apply mul_dvd_mul_left
      exact dvd_add (dvd_mul_of_dvd_right (ih a b c habc) _)
        (dvd_mul_of_dvd_right (dvd_add (ih i j l h₂) (ih s t w h₁)) _)
  by_contra hn
  have hb := Int.natAbs_le_of_dvd_ne_zero (hpow (F x y z).natAbs x y z h) hn
  rw [Int.natAbs_pow] at hb
  exact Nat.lt_two_pow_self.not_ge
    ((Nat.pow_le_pow_left (show 2 ≤ p.natAbs by omega) _).trans hb)

lemma congrA (x y z m : ℤ) :
    Q₁ (x%m) (y%m) (z%m) % m = Q₁ x y z % m := by
  change Q₁ (x%m) (y%m) (z%m) ≡ Q₁ x y z [ZMOD m]
  unfold Q₁
  have hx := Int.mod_modEq x m
  have hy := Int.mod_modEq y m
  have hz := Int.mod_modEq z m
  gcongr


/-- A putative counterexample is outside the denominator-6 cover of @deepqntm. -/
lemma small (x y z : ℤ) (miss : Q₁ x y z ∉ Rep Q₂) :
    2 ∣ x+z ∧ ¬ 2 ∣ y ∧ ¬ 3 ∣ y-z ∧ ¬ 3 ∣ x+y-z := by
  have hy : ¬ 2 ∣ y := by
    intro h
    apply miss
    exact transfer x y z 2 (2*x+y) (-y+2*z) (-y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have hall : ¬ 2 ∣ x+y+z := by
    intro h
    apply miss
    exact transfer x y z 2 (x+y+3*z) (x-y-z) (-x-y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  refine ⟨by omega, hy, ?_, ?_⟩
  · intro h
    apply miss
    exact transfer x y z 6 (3*x-2*y-7*z) (3*x+4*y+5*z) (-3*x+2*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h
    apply miss
    exact transfer x y z 3 (x+y-4*z) (-2*x-2*y-z) (2*x-y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

lemma three (x y z : ℤ) (ht : 3 ∣ Q₁ x y z) (miss : Q₁ x y z ∉ Rep Q₂) :
    3 ∣ x+z ∨ 3 ∣ x+y+z := by
  have table : ∀ a ∈ Finset.Ico (0 : ℤ) 3, ∀ b ∈ Finset.Ico (0 : ℤ) 3,
      ∀ c ∈ Finset.Ico (0 : ℤ) 3, Q₁ a b c % 3 = 0 →
      3 ∣ b-c ∨ 3 ∣ a+b-c ∨ 3 ∣ a+c ∨ 3 ∣ a+b+c := by decide +kernel
  have hr (k : ℤ) : k%3 ∈ Finset.Ico (0 : ℤ) 3 := by rw [Finset.mem_Ico]; omega
  have h := table _ (hr x) _ (hr y) _ (hr z) (by rw [congrA]; omega)
  obtain ⟨_, _, hz, hd⟩ := small x y z miss
  omega

/-- Only the slices x=0 and x=1 are needed in the incidence tables. -/
lemma normalise (p x : ℤ) (hp : Prime p) (hpos : 1 < p) :
    ∃ k : ℤ, ¬ p ∣ k ∧ k*x%p ∈ Finset.Ico (0 : ℤ) 2 := by
  have hu : ¬p ∣ 1 := hp.not_isUnit ∘ isUnit_of_dvd_one
  by_cases h : p ∣ x
  · refine ⟨1,hu,?_⟩
    rw [one_mul, Int.emod_eq_zero_of_dvd h, Finset.mem_Ico]
    omega
  obtain ⟨a,k,he⟩ := hp.coprime_iff_not_dvd.mpr h
  refine ⟨k,?_,?_⟩
  · intro hd
    apply hu
    rw [← he]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hd _)
  · rw [show k*x = 1 + (-a)*p by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by decide) hpos, Finset.mem_Ico]
    omega

lemma unscale (p k x y z : ℤ) (hp : Prime p) (hk : ¬ p ∣ k) (a b c : ℤ) :
    p ∣ a*(k*x%p)+b*(k*y%p)+c*(k*z%p) ↔ p ∣ a*x+b*y+c*z := by
  have eq : a*(k*x%p)+b*(k*y%p)+c*(k*z%p) ≡
      k*(a*x+b*y+c*z) [ZMOD p] := by
    rw [show k*(a*x+b*y+c*z) = a*(k*x)+b*(k*y)+c*(k*z) by ring]
    have hx := Int.mod_modEq (k*x) p
    have hy := Int.mod_modEq (k*y) p
    have hz := Int.mod_modEq (k*z) p
    gcongr
  rw [Int.dvd_iff_emod_eq_zero, eq, ← Int.dvd_iff_emod_eq_zero]
  exact ⟨fun h => (hp.dvd_or_dvd h).resolve_left hk, fun h => dvd_mul_of_dvd_right h k⟩

lemma scaleQ (p k x y z : ℤ) :
    Q₁ (k*x%p) (k*y%p) (k*z%p) % p = ((k%p)^2*(Q₁ x y z%p))%p := by
  rw [congrA, show Q₁ (k*x) (k*y) (k*z) = k^2 * Q₁ x y z by unfold Q₁; ring]
  symm
  change (k%p)^2*(Q₁ x y z%p) ≡ k^2 * Q₁ x y z [ZMOD p]
  have hk := Int.mod_modEq k p
  have hn := Int.mod_modEq (Q₁ x y z) p
  gcongr

lemma unscaleQ (p k x y z : ℤ) (hp : Prime p) (hk : ¬ p ∣ k) :
    p ∣ Q₁ (k*x%p) (k*y%p) (k*z%p) ↔ p ∣ Q₁ x y z := by
  rw [Int.dvd_iff_emod_eq_zero, congrA,
      show Q₁ (k*x) (k*y) (k*z) = k^2 * Q₁ x y z by unfold Q₁; ring,
      ← Int.dvd_iff_emod_eq_zero]
  exact ⟨fun h => (hp.dvd_or_dvd h).resolve_left (fun hd => hk (hp.dvd_of_dvd_pow hd)),
    fun h => dvd_mul_of_dvd_right h _⟩

-- uses note #2725467
/-- The two maps at 29 from @huynd2210, PR 302046. We choose our transverse
functionals so that the vanishing condition already lies on one of these planes. -/
lemma atPlane18 (x y z : ℤ) (h : 29 ∣ x+18*y+9*z) : Q₁ x y z ∈ Rep Q₂ := by
  exact transfer x y z 29 (14*x+20*y+39*z) (-24*x+3*y-13*z) (-x-18*y+20*z) (by decide)
    (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

lemma atPlane21 (x y z : ℤ) (h : 29 ∣ x+21*y+11*z) : Q₁ x y z ∈ Rep Q₂ := by
  exact transfer x y z 29 (16*x+17*y-27*z) (-25*x-3*y-14*z) (5*x+18*y+26*z) (by decide)
    (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- The 3 first planes at 5 transfer directly. At a nonzero
nonsquare, at least two of the surviving planes must be incident. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table5 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 5,
    ∀ z ∈ Finset.Ico (0 : ℤ) 5, Q₁ x y z % 5 ∈ ({0, 2, 3} : Finset ℤ) →
      5 ∣ (1*x+0*y+4*z) ∨ 5 ∣ (0*x+1*y+0*z) ∨
      5 ∣ (0*x+0*y+1*z) ∨
      (5 ∣ Q₁ x y z ∧
      (5 ∣ (1*x+2*y+0*z) ∨ 5 ∣ (1*x+3*y+1*z) ∨
       5 ∣ (1*x+4*y+3*z))) ∨
      ((5 ∣ (1*x+2*y+0*z) ∧ 5 ∣ (1*x+3*y+1*z)) ∨
       (5 ∣ (1*x+2*y+0*z) ∧ 5 ∣ (1*x+4*y+3*z)) ∨
       (5 ∣ (1*x+3*y+1*z) ∧ 5 ∣ (1*x+4*y+3*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma squareScale5 : ∀ k ∈ Finset.Ico (0 : ℤ) 5,
    ∀ a ∈ ({0, 2, 3} : Finset ℤ), (k^2*a) % 5 ∈ ({0, 2, 3} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma remain5 (x y z : ℤ)
    (hp : Q₁ x y z % 5 ∈ ({0, 2, 3} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (5 ∣ Q₁ x y z ∧
      (5 ∣ (x+2*y) ∨ 5 ∣ (x+3*y+z) ∨
       5 ∣ (x+4*y+3*z))) ∨
      ((5 ∣ (x+2*y) ∧ 5 ∣ (x+3*y+z)) ∨
       (5 ∣ (x+2*y) ∧ 5 ∣ (x+4*y+3*z)) ∨
       (5 ∣ (x+3*y+z) ∧ 5 ∣ (x+4*y+3*z))) := by
  have hprime : Prime (5 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 5 x hprime (by decide)
  have hb (a : ℤ) : a%5 ∈ Finset.Ico (0 : ℤ) 5 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have hs := table5 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale5 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero, zero_add] at hs
  clear hp hb hr hk k
  rcases hs with h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 5 (x+5*y+4*z) (x-6*z) (-4*x-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 5 (5*x-y) (3*y+5*z) (2*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 10 (5*x+10*y-z) (-5*x+9*z) (-5*x-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact h

lemma double5 (x y z : ℤ) (hp : Q₁ x y z % 5 ∈ ({2, 3} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (5 ∣ (x+2*y) ∧ 5 ∣ (x+3*y+z)) ∨
      (5 ∣ (x+2*y) ∧ 5 ∣ (x+4*y+3*z)) ∨
      (5 ∣ (x+3*y+z) ∧ 5 ∣ (x+4*y+3*z)) := by
  rcases remain5 x y z (Finset.mem_insert_of_mem hp) miss with ⟨h,_⟩|h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({2, 3} : Finset ℤ)) hp |>.elim
  · exact h

/- The 4 first planes at 7 transfer directly. At a nonzero
nonsquare, at least two of the surviving planes must be incident. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table7 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 7,
    ∀ z ∈ Finset.Ico (0 : ℤ) 7, Q₁ x y z % 7 ∈ ({0, 3, 5, 6} : Finset ℤ) →
      7 ∣ (1*x+0*y+6*z) ∨ 7 ∣ (1*x+1*y+3*z) ∨
      7 ∣ (1*x+4*y+0*z) ∨ 7 ∣ (0*x+0*y+1*z) ∨
      (7 ∣ Q₁ x y z ∧
      (7 ∣ (0*x+1*y+3*z) ∨ 7 ∣ (1*x+2*y+4*z) ∨
       7 ∣ (1*x+3*y+6*z) ∨ 7 ∣ (1*x+5*y+4*z))) ∨
      ((7 ∣ (0*x+1*y+3*z) ∧ 7 ∣ (1*x+2*y+4*z)) ∨
       (7 ∣ (0*x+1*y+3*z) ∧ 7 ∣ (1*x+3*y+6*z)) ∨
       (7 ∣ (0*x+1*y+3*z) ∧ 7 ∣ (1*x+5*y+4*z)) ∨
       (7 ∣ (1*x+2*y+4*z) ∧ 7 ∣ (1*x+3*y+6*z)) ∨
       (7 ∣ (1*x+2*y+4*z) ∧ 7 ∣ (1*x+5*y+4*z)) ∨
       (7 ∣ (1*x+3*y+6*z) ∧ 7 ∣ (1*x+5*y+4*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma squareScale7 : ∀ k ∈ Finset.Ico (0 : ℤ) 7,
    ∀ a ∈ ({0, 3, 5, 6} : Finset ℤ), (k^2*a) % 7 ∈ ({0, 3, 5, 6} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma remain7 (x y z : ℤ)
    (hp : Q₁ x y z % 7 ∈ ({0, 3, 5, 6} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (7 ∣ Q₁ x y z ∧
      (7 ∣ (y+3*z) ∨ 7 ∣ (x+2*y+4*z) ∨
       7 ∣ (x+3*y+6*z) ∨ 7 ∣ (x+5*y+4*z))) ∨
      ((7 ∣ (y+3*z) ∧ 7 ∣ (x+2*y+4*z)) ∨
       (7 ∣ (y+3*z) ∧ 7 ∣ (x+3*y+6*z)) ∨
       (7 ∣ (y+3*z) ∧ 7 ∣ (x+5*y+4*z)) ∨
       (7 ∣ (x+2*y+4*z) ∧ 7 ∣ (x+3*y+6*z)) ∨
       (7 ∣ (x+2*y+4*z) ∧ 7 ∣ (x+5*y+4*z)) ∨
       (7 ∣ (x+3*y+6*z) ∧ 7 ∣ (x+5*y+4*z))) := by
  have hprime : Prime (7 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 7 x hprime (by decide)
  have hb (a : ℤ) : a%7 ∈ Finset.Ico (0 : ℤ) 7 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have hs := table7 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale7 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero, zero_add] at hs
  clear hp hb hr hk k
  rcases hs with h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 7 (4*x+7*y+3*z) (-6*x-z) (x-8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 7 (5*x-2*y-6*z) (-4*x+3*y-5*z) (4*x+4*y+5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 14 (x+4*y-21*z) (9*x-6*y+7*z) (-9*x-8*y-7*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 14 (7*x+14*y+9*z) (-7*x-17*z) (-7*x+11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact h

lemma double7 (x y z : ℤ) (hp : Q₁ x y z % 7 ∈ ({3, 5, 6} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (7 ∣ (y+3*z) ∧ 7 ∣ (x+2*y+4*z)) ∨
      (7 ∣ (y+3*z) ∧ 7 ∣ (x+3*y+6*z)) ∨
      (7 ∣ (y+3*z) ∧ 7 ∣ (x+5*y+4*z)) ∨
      (7 ∣ (x+2*y+4*z) ∧ 7 ∣ (x+3*y+6*z)) ∨
      (7 ∣ (x+2*y+4*z) ∧ 7 ∣ (x+5*y+4*z)) ∨
      (7 ∣ (x+3*y+6*z) ∧ 7 ∣ (x+5*y+4*z)) := by
  rcases remain7 x y z (Finset.mem_insert_of_mem hp) miss with ⟨h,_⟩|h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({3, 5, 6} : Finset ℤ)) hp |>.elim
  · exact h

set_option maxHeartbeats 2800000 in
lemma left7 (x y z : ℤ) (ht : 3 ∣ Q₁ x y z)
    (hp : Q₁ x y z % 7 ∈ ({0, 3, 5, 6} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    3 ∣ x+z ∧
      ((7 ∣ (y+3*z) ∧ 7 ∣ (x+3*y+6*z)) ∨
      (7 ∣ Q₁ x y z ∧ (7 ∣ (y+3*z) ∨ 7 ∣ (x+3*y+6*z)))) := by
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have hs := remain7 x y z hp miss
  clear ht hp
  have ex0 : ¬ 7 ∣ (x+2*y+4*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 21 (17*x+6*y-16*z) (-15*x-9*y-18*z) (8*x-12*y+11*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 21 (4*x+22*y-5*z) (-15*x-9*y-18*z) (-5*x+4*y+22*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have ex1 : ¬ 7 ∣ (x+5*y+4*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 42 (x+12*y+67*z) (-33*x-18*y-27*z) (19*x-24*y+13*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 42 (-x+44*y+17*z) (-33*x-18*y-27*z) (17*x+8*y-37*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have hb : (7 ∣ (y+3*z) ∧ 7 ∣ (x+3*y+6*z)) ∨
      (7 ∣ Q₁ x y z ∧ (7 ∣ (y+3*z) ∨ 7 ∣ (x+3*y+6*z))) := by
    simp only [ex0, ex1, false_or, or_false, false_and, and_false] at hs
    exact hs.symm
  refine ⟨?_,hb⟩
  by_contra hn
  have ha : 3 ∣ x+y+z := by omega
  have hh : 7 ∣ (y+3*z) ∨ 7 ∣ (x+3*y+6*z) := by
    rcases hb with h|h
    · exact Or.inl h.1
    · exact h.2
  clear hs h₃ hn hb
  apply miss
  rcases hh with h|h
  · exact transfer x y z 21 (7*x+10*y-26*z) (-14*x+7*y+7*z) (14*x+8*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 42 (-19*x+20*y+47*z) (-7*x+14*y-49*z) (31*x+16*y+25*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- The 6 first planes at 11 transfer directly. At a nonzero
nonsquare, at least two of the surviving planes must be incident. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table11 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 11,
    ∀ z ∈ Finset.Ico (0 : ℤ) 11, Q₁ x y z % 11 ∈ ({0, 2, 6, 7, 8, 10} : Finset ℤ) →
      11 ∣ (1*x+2*y+7*z) ∨ 11 ∣ (1*x+10*y+7*z) ∨
      11 ∣ (1*x+9*y+0*z) ∨ 11 ∣ (1*x+8*y+5*z) ∨
      11 ∣ (1*x+7*y+3*z) ∨ 11 ∣ (1*x+6*y+5*z) ∨
      (11 ∣ Q₁ x y z ∧
      (11 ∣ (1*x+2*y+1*z) ∨ 11 ∣ (1*x+5*y+1*z) ∨
       11 ∣ (1*x+5*y+8*z) ∨ 11 ∣ (1*x+6*y+8*z) ∨
       11 ∣ (1*x+9*y+3*z) ∨ 11 ∣ (1*x+10*y+0*z))) ∨
      ((11 ∣ (1*x+2*y+1*z) ∧ 11 ∣ (1*x+5*y+1*z)) ∨
       (11 ∣ (1*x+2*y+1*z) ∧ 11 ∣ (1*x+5*y+8*z)) ∨
       (11 ∣ (1*x+2*y+1*z) ∧ 11 ∣ (1*x+6*y+8*z)) ∨
       (11 ∣ (1*x+2*y+1*z) ∧ 11 ∣ (1*x+9*y+3*z)) ∨
       (11 ∣ (1*x+2*y+1*z) ∧ 11 ∣ (1*x+10*y+0*z)) ∨
       (11 ∣ (1*x+5*y+1*z) ∧ 11 ∣ (1*x+5*y+8*z)) ∨
       (11 ∣ (1*x+5*y+1*z) ∧ 11 ∣ (1*x+6*y+8*z)) ∨
       (11 ∣ (1*x+5*y+1*z) ∧ 11 ∣ (1*x+9*y+3*z)) ∨
       (11 ∣ (1*x+5*y+1*z) ∧ 11 ∣ (1*x+10*y+0*z)) ∨
       (11 ∣ (1*x+5*y+8*z) ∧ 11 ∣ (1*x+6*y+8*z)) ∨
       (11 ∣ (1*x+5*y+8*z) ∧ 11 ∣ (1*x+9*y+3*z)) ∨
       (11 ∣ (1*x+5*y+8*z) ∧ 11 ∣ (1*x+10*y+0*z)) ∨
       (11 ∣ (1*x+6*y+8*z) ∧ 11 ∣ (1*x+9*y+3*z)) ∨
       (11 ∣ (1*x+6*y+8*z) ∧ 11 ∣ (1*x+10*y+0*z)) ∨
       (11 ∣ (1*x+9*y+3*z) ∧ 11 ∣ (1*x+10*y+0*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma squareScale11 : ∀ k ∈ Finset.Ico (0 : ℤ) 11,
    ∀ a ∈ ({0, 2, 6, 7, 8, 10} : Finset ℤ), (k^2*a) % 11 ∈ ({0, 2, 6, 7, 8, 10} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma remain11 (x y z : ℤ)
    (hp : Q₁ x y z % 11 ∈ ({0, 2, 6, 7, 8, 10} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (11 ∣ Q₁ x y z ∧
      (11 ∣ (x+2*y+z) ∨ 11 ∣ (x+5*y+z) ∨
       11 ∣ (x+5*y+8*z) ∨ 11 ∣ (x+6*y+8*z) ∨
       11 ∣ (x+9*y+3*z) ∨ 11 ∣ (x+10*y))) ∨
      ((11 ∣ (x+2*y+z) ∧ 11 ∣ (x+5*y+z)) ∨
       (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+5*y+8*z)) ∨
       (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+6*y+8*z)) ∨
       (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+9*y+3*z)) ∨
       (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+10*y)) ∨
       (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+5*y+8*z)) ∨
       (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+6*y+8*z)) ∨
       (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+9*y+3*z)) ∨
       (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+10*y)) ∨
       (11 ∣ (x+5*y+8*z) ∧ 11 ∣ (x+6*y+8*z)) ∨
       (11 ∣ (x+5*y+8*z) ∧ 11 ∣ (x+9*y+3*z)) ∨
       (11 ∣ (x+5*y+8*z) ∧ 11 ∣ (x+10*y)) ∨
       (11 ∣ (x+6*y+8*z) ∧ 11 ∣ (x+9*y+3*z)) ∨
       (11 ∣ (x+6*y+8*z) ∧ 11 ∣ (x+10*y)) ∨
       (11 ∣ (x+9*y+3*z) ∧ 11 ∣ (x+10*y))) := by
  have hprime : Prime (11 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 11 x hprime (by decide)
  have hb (a : ℤ) : a%11 ∈ Finset.Ico (0 : ℤ) 11 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have hs := table11 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale11 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero] at hs
  clear hp hb hr hk k
  rcases hs with h | h | h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 11 (x+2*y+18*z) (x-9*y-4*z) (8*x+5*y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 11 (7*x-7*y-6*z) (-9*x-2*y-8*z) (4*x+7*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 11 (8*x-5*y+11*z) (-9*x-4*y) (2*x-4*y-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 22 (x-14*y+27*z) (-17*x-4*y-19*z) (-x+14*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 22 (19*x-10*y+13*z) (-9*x-8*y-27*z) (-9*x-8*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 22 (19*x+4*y-15*z) (-3*x-18*y+7*z) (9*x+10*y+23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact h

lemma double11 (x y z : ℤ) (hp : Q₁ x y z % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+5*y+z)) ∨
      (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+5*y+8*z)) ∨
      (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+6*y+8*z)) ∨
      (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+9*y+3*z)) ∨
      (11 ∣ (x+2*y+z) ∧ 11 ∣ (x+10*y)) ∨
      (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+5*y+8*z)) ∨
      (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+6*y+8*z)) ∨
      (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+9*y+3*z)) ∨
      (11 ∣ (x+5*y+z) ∧ 11 ∣ (x+10*y)) ∨
      (11 ∣ (x+5*y+8*z) ∧ 11 ∣ (x+6*y+8*z)) ∨
      (11 ∣ (x+5*y+8*z) ∧ 11 ∣ (x+9*y+3*z)) ∨
      (11 ∣ (x+5*y+8*z) ∧ 11 ∣ (x+10*y)) ∨
      (11 ∣ (x+6*y+8*z) ∧ 11 ∣ (x+9*y+3*z)) ∨
      (11 ∣ (x+6*y+8*z) ∧ 11 ∣ (x+10*y)) ∨
      (11 ∣ (x+9*y+3*z) ∧ 11 ∣ (x+10*y)) := by
  rcases remain11 x y z (Finset.mem_insert_of_mem hp) miss with ⟨h,_⟩|h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) hp |>.elim
  · exact h

/- The 9 first planes at 13 transfer directly. At a nonzero
nonsquare, at least two of the surviving planes must be incident. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table13 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 13,
    ∀ z ∈ Finset.Ico (0 : ℤ) 13, Q₁ x y z % 13 ∈ ({0, 2, 5, 6, 7, 8, 11} : Finset ℤ) →
      13 ∣ (1*x+5*y+0*z) ∨ 13 ∣ (1*x+12*y+1*z) ∨
      13 ∣ (1*x+10*y+4*z) ∨ 13 ∣ (1*x+12*y+2*z) ∨
      13 ∣ (1*x+4*y+5*z) ∨ 13 ∣ (1*x+1*y+3*z) ∨
      13 ∣ (1*x+8*y+9*z) ∨ 13 ∣ (1*x+10*y+3*z) ∨
      13 ∣ (1*x+7*y+0*z) ∨
      (13 ∣ Q₁ x y z ∧
      (13 ∣ (1*x+1*y+9*z) ∨ 13 ∣ (1*x+2*y+5*z) ∨
       13 ∣ (1*x+4*y+1*z) ∨ 13 ∣ (1*x+5*y+4*z) ∨
       13 ∣ (1*x+8*y+2*z))) ∨
      ((13 ∣ (1*x+1*y+9*z) ∧ 13 ∣ (1*x+2*y+5*z)) ∨
       (13 ∣ (1*x+1*y+9*z) ∧ 13 ∣ (1*x+4*y+1*z)) ∨
       (13 ∣ (1*x+1*y+9*z) ∧ 13 ∣ (1*x+5*y+4*z)) ∨
       (13 ∣ (1*x+1*y+9*z) ∧ 13 ∣ (1*x+8*y+2*z)) ∨
       (13 ∣ (1*x+2*y+5*z) ∧ 13 ∣ (1*x+4*y+1*z)) ∨
       (13 ∣ (1*x+2*y+5*z) ∧ 13 ∣ (1*x+5*y+4*z)) ∨
       (13 ∣ (1*x+2*y+5*z) ∧ 13 ∣ (1*x+8*y+2*z)) ∨
       (13 ∣ (1*x+4*y+1*z) ∧ 13 ∣ (1*x+5*y+4*z)) ∨
       (13 ∣ (1*x+4*y+1*z) ∧ 13 ∣ (1*x+8*y+2*z)) ∨
       (13 ∣ (1*x+5*y+4*z) ∧ 13 ∣ (1*x+8*y+2*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma squareScale13 : ∀ k ∈ Finset.Ico (0 : ℤ) 13,
    ∀ a ∈ ({0, 2, 5, 6, 7, 8, 11} : Finset ℤ), (k^2*a) % 13 ∈ ({0, 2, 5, 6, 7, 8, 11} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma remain13 (x y z : ℤ)
    (hp : Q₁ x y z % 13 ∈ ({0, 2, 5, 6, 7, 8, 11} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (13 ∣ Q₁ x y z ∧
      (13 ∣ (x+y+9*z) ∨ 13 ∣ (x+2*y+5*z) ∨
       13 ∣ (x+4*y+z) ∨ 13 ∣ (x+5*y+4*z) ∨
       13 ∣ (x+8*y+2*z))) ∨
      ((13 ∣ (x+y+9*z) ∧ 13 ∣ (x+2*y+5*z)) ∨
       (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+4*y+z)) ∨
       (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+5*y+4*z)) ∨
       (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+8*y+2*z)) ∨
       (13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+4*y+z)) ∨
       (13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+5*y+4*z)) ∨
       (13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+8*y+2*z)) ∨
       (13 ∣ (x+4*y+z) ∧ 13 ∣ (x+5*y+4*z)) ∨
       (13 ∣ (x+4*y+z) ∧ 13 ∣ (x+8*y+2*z)) ∨
       (13 ∣ (x+5*y+4*z) ∧ 13 ∣ (x+8*y+2*z))) := by
  have hprime : Prime (13 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 13 x hprime (by decide)
  have hb (a : ℤ) : a%13 ∈ Finset.Ico (0 : ℤ) 13 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have hs := table13 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale13 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero] at hs
  clear hp hb hr hk k
  rcases hs with h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 13 (2*x+10*y-13*z) (-11*x-3*y) (4*x+7*y+13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 13 (2*x+11*y+15*z) (-3*x+3*y-16*z) (-9*x-4*y+4*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 13 (4*x+14*y+3*z) (-3*x-4*y+14*z) (-9*x+y-10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 13 (7*x-7*y-12*z) (7*x+6*y+14*z) (-4*x-9*y+5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 13 (14*x+4*y+5*z) (-5*x+6*y-12*z) (x-9*y-8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 13 (14*x+y+3*z) (-3*x+10*y+4*z) (-x-y-16*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 26 (5*x+14*y-33*z) (-21*x-12*y-7*z) (-x+18*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 26 (11*x-20*y-19*z) (11*x+6*y+33*z) (-17*x-14*y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 26 (17*x+2*y+39*z) (x+20*y-13*z) (-17*x-2*y+13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact h

lemma double13 (x y z : ℤ) (hp : Q₁ x y z % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+2*y+5*z)) ∨
      (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+4*y+z)) ∨
      (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+5*y+4*z)) ∨
      (13 ∣ (x+y+9*z) ∧ 13 ∣ (x+8*y+2*z)) ∨
      (13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+4*y+z)) ∨
      (13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+5*y+4*z)) ∨
      (13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+8*y+2*z)) ∨
      (13 ∣ (x+4*y+z) ∧ 13 ∣ (x+5*y+4*z)) ∨
      (13 ∣ (x+4*y+z) ∧ 13 ∣ (x+8*y+2*z)) ∨
      (13 ∣ (x+5*y+4*z) ∧ 13 ∣ (x+8*y+2*z)) := by
  rcases remain13 x y z (Finset.mem_insert_of_mem hp) miss with ⟨h,_⟩|h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({2, 5, 6, 7, 8, 11} : Finset ℤ)) hp |>.elim
  · exact h

/- The 14 first planes at 17 transfer directly. At a nonzero
nonsquare, at least two of the surviving planes must be incident. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table17 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 17,
    ∀ z ∈ Finset.Ico (0 : ℤ) 17, Q₁ x y z % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
      17 ∣ (1*x+0*y+9*z) ∨ 17 ∣ (1*x+5*y+13*z) ∨
      17 ∣ (1*x+5*y+15*z) ∨ 17 ∣ (1*x+3*y+0*z) ∨
      17 ∣ (1*x+6*y+3*z) ∨ 17 ∣ (1*x+1*y+16*z) ∨
      17 ∣ (1*x+1*y+14*z) ∨ 17 ∣ (1*x+6*y+16*z) ∨
      17 ∣ (1*x+0*y+13*z) ∨ 17 ∣ (1*x+8*y+9*z) ∨
      17 ∣ (1*x+7*y+12*z) ∨ 17 ∣ (0*x+1*y+6*z) ∨
      17 ∣ (0*x+1*y+2*z) ∨ 17 ∣ (1*x+16*y+14*z) ∨
      (17 ∣ Q₁ x y z ∧
      (17 ∣ (1*x+3*y+12*z) ∨ 17 ∣ (1*x+7*y+15*z) ∨
       17 ∣ (1*x+15*y+3*z) ∨ 17 ∣ (1*x+16*y+0*z))) ∨
      ((17 ∣ (1*x+3*y+12*z) ∧ 17 ∣ (1*x+7*y+15*z)) ∨
       (17 ∣ (1*x+3*y+12*z) ∧ 17 ∣ (1*x+15*y+3*z)) ∨
       (17 ∣ (1*x+3*y+12*z) ∧ 17 ∣ (1*x+16*y+0*z)) ∨
       (17 ∣ (1*x+7*y+15*z) ∧ 17 ∣ (1*x+15*y+3*z)) ∨
       (17 ∣ (1*x+7*y+15*z) ∧ 17 ∣ (1*x+16*y+0*z)) ∨
       (17 ∣ (1*x+15*y+3*z) ∧ 17 ∣ (1*x+16*y+0*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma squareScale17 : ∀ k ∈ Finset.Ico (0 : ℤ) 17,
    ∀ a ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ), (k^2*a) % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma remain17 (x y z : ℤ)
    (hp : Q₁ x y z % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (17 ∣ Q₁ x y z ∧
      (17 ∣ (x+3*y+12*z) ∨ 17 ∣ (x+7*y+15*z) ∨
       17 ∣ (x+15*y+3*z) ∨ 17 ∣ (x+16*y))) ∨
      ((17 ∣ (x+3*y+12*z) ∧ 17 ∣ (x+7*y+15*z)) ∨
       (17 ∣ (x+3*y+12*z) ∧ 17 ∣ (x+15*y+3*z)) ∨
       (17 ∣ (x+3*y+12*z) ∧ 17 ∣ (x+16*y)) ∨
       (17 ∣ (x+7*y+15*z) ∧ 17 ∣ (x+15*y+3*z)) ∨
       (17 ∣ (x+7*y+15*z) ∧ 17 ∣ (x+16*y)) ∨
       (17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y))) := by
  have hprime : Prime (17 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 17 x hprime (by decide)
  have hb (a : ℤ) : a%17 ∈ Finset.Ico (0 : ℤ) 17 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have hs := table17 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale17 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero, zero_add] at hs
  clear hp hb hr hk k
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 17 (x+17*y-8*z) (8*x+21*z) (-13*x+2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (8*x-11*y-15*z) (3*x-2*y+22*z) (9*x+11*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (10*x+16*y-3*z) (8*x-11*y+z) (-7*x-y-20*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (11*x+16*y) (-12*x-2*y-17*z) (-4*x+5*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (11*x-2*y-18*z) (-2*x-12*y+11*z) (10*x+9*y+13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (14*x+14*y+3*z) (-3*x-3*y+20*z) (-9*x+8*y-8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (14*x+14*y+9*z) (4*x-13*y+5*z) (x+y-20*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 17 (16*x+11*y+z) (-2*x-12*y-15*z) (-7*x+9*y-10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 34 (7*x-34*y-11*z) (-29*x-3*z) (11*x+41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 34 (7*x+22*y-39*z) (-25*x+4*y+13*z) (-7*x-22*y-29*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 34 (7*x+32*y+33*z) (9*x-22*y+23*z) (-27*x-2*y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 34 (17*x+22*y+47*z) (-17*x-24*y+9*z) (-17*x+18*y-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 34 (17*x+28*y+39*z) (17*x-6*y-29*z) (-17*x+16*y-19*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 34 (23*x+28*y+33*z) (9*x-26*y+7*z) (-19*x+2*y+23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact h

lemma double17 (x y z : ℤ) (hp : Q₁ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (17 ∣ (x+3*y+12*z) ∧ 17 ∣ (x+7*y+15*z)) ∨
      (17 ∣ (x+3*y+12*z) ∧ 17 ∣ (x+15*y+3*z)) ∨
      (17 ∣ (x+3*y+12*z) ∧ 17 ∣ (x+16*y)) ∨
      (17 ∣ (x+7*y+15*z) ∧ 17 ∣ (x+15*y+3*z)) ∨
      (17 ∣ (x+7*y+15*z) ∧ 17 ∣ (x+16*y)) ∨
      (17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y)) := by
  rcases remain17 x y z (Finset.mem_insert_of_mem hp) miss with ⟨h,_⟩|h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) hp |>.elim
  · exact h

set_option maxHeartbeats 2800000 in
lemma left17 (x y z : ℤ) (ht : 3 ∣ Q₁ x y z)
    (hp : Q₁ x y z % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    3 ∣ x+y+z ∧
      ((17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y)) ∨
      (17 ∣ Q₁ x y z ∧ (17 ∣ (x+15*y+3*z) ∨ 17 ∣ (x+16*y)))) := by
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have hs := remain17 x y z hp miss
  clear ht hp
  have ex0 : ¬ 17 ∣ (x+3*y+12*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 102 (23*x-84*y+89*z) (57*x+18*y-81*z) (-67*x-48*y-73*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 102 (49*x+28*y+163*z) (57*x+18*y-81*z) (-41*x+64*y+z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have ex1 : ¬ 17 ∣ (x+7*y+15*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 51 (28*x-42*y-5*z) (-6*x+9*y+63*z) (-35*x-24*y-32*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 51 (53*x+14*y-4*z) (-6*x+9*y+63*z) (-10*x+32*y-31*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have hb : (17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y)) ∨
      (17 ∣ Q₁ x y z ∧ (17 ∣ (x+15*y+3*z) ∨ 17 ∣ (x+16*y))) := by
    simp only [ex0, ex1, false_or, false_and, and_false] at hs
    exact hs.symm
  refine ⟨?_,hb⟩
  by_contra hn
  have ha : 3 ∣ x+z := by omega
  have hh : 17 ∣ (x+15*y+3*z) ∨ 17 ∣ (x+16*y) := by
    rcases hb with h|h
    · exact Or.inl h.1
    · exact h.2
  clear hs h₃ hn hb
  apply miss
  rcases hh with h|h
  · exact transfer x y z 102 (x+66*y+139*z) (79*x+12*y-35*z) (-x-66*y+65*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 51 (35*x+33*y-34*z) (11*x+6*y+68*z) (16*x-33*y-17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- The 14 first planes at 19 transfer directly. At a nonzero
nonsquare, at least two of the surviving planes must be incident. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table19 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 19,
    ∀ z ∈ Finset.Ico (0 : ℤ) 19, Q₁ x y z % 19 ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ) →
      19 ∣ (1*x+0*y+10*z) ∨ 19 ∣ (1*x+16*y+1*z) ∨
      19 ∣ (1*x+13*y+18*z) ∨ 19 ∣ (1*x+7*y+2*z) ∨
      19 ∣ (1*x+11*y+1*z) ∨ 19 ∣ (1*x+16*y+6*z) ∨
      19 ∣ (1*x+6*y+5*z) ∨ 19 ∣ (0*x+1*y+4*z) ∨
      19 ∣ (1*x+0*y+8*z) ∨ 19 ∣ (1*x+2*y+6*z) ∨
      19 ∣ (1*x+11*y+13*z) ∨ 19 ∣ (1*x+10*y+5*z) ∨
      19 ∣ (0*x+1*y+6*z) ∨ 19 ∣ (1*x+10*y+18*z) ∨
      (19 ∣ Q₁ x y z ∧
      (19 ∣ (1*x+2*y+13*z) ∨ 19 ∣ (1*x+3*y+2*z) ∨
       19 ∣ (1*x+3*y+8*z) ∨ 19 ∣ (1*x+6*y+16*z) ∨
       19 ∣ (1*x+7*y+10*z) ∨ 19 ∣ (1*x+13*y+16*z))) ∨
      ((19 ∣ (1*x+2*y+13*z) ∧ 19 ∣ (1*x+3*y+2*z)) ∨
       (19 ∣ (1*x+2*y+13*z) ∧ 19 ∣ (1*x+3*y+8*z)) ∨
       (19 ∣ (1*x+2*y+13*z) ∧ 19 ∣ (1*x+6*y+16*z)) ∨
       (19 ∣ (1*x+2*y+13*z) ∧ 19 ∣ (1*x+7*y+10*z)) ∨
       (19 ∣ (1*x+2*y+13*z) ∧ 19 ∣ (1*x+13*y+16*z)) ∨
       (19 ∣ (1*x+3*y+2*z) ∧ 19 ∣ (1*x+3*y+8*z)) ∨
       (19 ∣ (1*x+3*y+2*z) ∧ 19 ∣ (1*x+6*y+16*z)) ∨
       (19 ∣ (1*x+3*y+2*z) ∧ 19 ∣ (1*x+7*y+10*z)) ∨
       (19 ∣ (1*x+3*y+2*z) ∧ 19 ∣ (1*x+13*y+16*z)) ∨
       (19 ∣ (1*x+3*y+8*z) ∧ 19 ∣ (1*x+6*y+16*z)) ∨
       (19 ∣ (1*x+3*y+8*z) ∧ 19 ∣ (1*x+7*y+10*z)) ∨
       (19 ∣ (1*x+3*y+8*z) ∧ 19 ∣ (1*x+13*y+16*z)) ∨
       (19 ∣ (1*x+6*y+16*z) ∧ 19 ∣ (1*x+7*y+10*z)) ∨
       (19 ∣ (1*x+6*y+16*z) ∧ 19 ∣ (1*x+13*y+16*z)) ∨
       (19 ∣ (1*x+7*y+10*z) ∧ 19 ∣ (1*x+13*y+16*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma squareScale19 : ∀ k ∈ Finset.Ico (0 : ℤ) 19,
    ∀ a ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ), (k^2*a) % 19 ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma remain19 (x y z : ℤ)
    (hp : Q₁ x y z % 19 ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (19 ∣ Q₁ x y z ∧
      (19 ∣ (x+2*y+13*z) ∨ 19 ∣ (x+3*y+2*z) ∨
       19 ∣ (x+3*y+8*z) ∨ 19 ∣ (x+6*y+16*z) ∨
       19 ∣ (x+7*y+10*z) ∨ 19 ∣ (x+13*y+16*z))) ∨
      ((19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+3*y+2*z)) ∨
       (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+3*y+8*z)) ∨
       (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+6*y+16*z)) ∨
       (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
       (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
       (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+3*y+8*z)) ∨
       (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+6*y+16*z)) ∨
       (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
       (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
       (19 ∣ (x+3*y+8*z) ∧ 19 ∣ (x+6*y+16*z)) ∨
       (19 ∣ (x+3*y+8*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
       (19 ∣ (x+3*y+8*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
       (19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
       (19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
       (19 ∣ (x+7*y+10*z) ∧ 19 ∣ (x+13*y+16*z))) := by
  have hprime : Prime (19 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 19 x hprime (by decide)
  have hb (a : ℤ) : a%19 ∈ Finset.Ico (0 : ℤ) 19 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have hs := table19 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale19 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero, zero_add] at hs
  clear hp hb hr hk k
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 19 (7*x+19*y-6*z) (-12*x+13*z) (13*x+16*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (7*x+17*y-12*z) (6*x+y+25*z) (9*x-8*y-10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (7*x-4*y-26*z) (7*x+15*y+12*z) (8*x-10*y+11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (7*x-8*y-24*z) (11*x+y+22*z) (-10*x-13*y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (8*x-7*y+27*z) (-x-11*y-20*z) (-14*x-2*y+5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (16*x-10*y+z) (-6*x-y+21*z) (-9*x-11*y-16*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (17*x+7*y-10*z) (x+6*y+24*z) (4*x-14*y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 19 (19*x+11*y+6*z) (-16*y-7*z) (y+23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 38 (x+38*y+27*z) (x-49*z) (29*x+23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 38 (7*x+14*y+61*z) (25*x+12*y-21*z) (5*x-28*y+11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 38 (17*x+16*y-45*z) (-33*x-2*y-11*z) (11*x+26*y+29*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 38 (17*x-20*y+47*z) (15*x-2*y-39*z) (-25*x-22*y-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 38 (19*x+8*y-47*z) (-19*x-30*y-9*z) (-19*x+20*y-13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 38 (25*x+22*y+51*z) (-7*x-32*y+7*z) (23*x+2*y-23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact h

lemma double19 (x y z : ℤ) (hp : Q₁ x y z % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+3*y+2*z)) ∨
      (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+3*y+8*z)) ∨
      (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+6*y+16*z)) ∨
      (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
      (19 ∣ (x+2*y+13*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
      (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+3*y+8*z)) ∨
      (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+6*y+16*z)) ∨
      (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
      (19 ∣ (x+3*y+2*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
      (19 ∣ (x+3*y+8*z) ∧ 19 ∣ (x+6*y+16*z)) ∨
      (19 ∣ (x+3*y+8*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
      (19 ∣ (x+3*y+8*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
      (19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+7*y+10*z)) ∨
      (19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
      (19 ∣ (x+7*y+10*z) ∧ 19 ∣ (x+13*y+16*z)) := by
  rcases remain19 x y z (Finset.mem_insert_of_mem hp) miss with ⟨h,_⟩|h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) hp |>.elim
  · exact h

set_option maxHeartbeats 2800000 in
lemma left19 (x y z : ℤ) (ht : 3 ∣ Q₁ x y z)
    (hp : Q₁ x y z % 19 ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    3 ∣ x+y+z ∧
      ((19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
      (19 ∣ Q₁ x y z ∧ (19 ∣ (x+6*y+16*z) ∨ 19 ∣ (x+13*y+16*z)))) := by
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have hs := remain19 x y z hp miss
  clear ht hp
  have ex0 : ¬ 19 ∣ (x+2*y+13*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 57 (25*x+12*y-74*z) (6*x-45*y+21*z) (34*x+30*y+43*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 114 (73*x+70*y+151*z) (9*x-96*y+3*z) (55*x+34*y-83*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have ex1 : ¬ 19 ∣ (x+3*y+2*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 114 (-49*x+24*y+149*z) (27*x-90*y-3*z) (77*x+60*y+59*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 57 (56*x+35*y+17*z) (3*x-48*y+6*z) (-7*x+17*y+62*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have ex2 : ¬ 19 ∣ (x+3*y+8*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 57 (46*x-33*y+7*z) (16*x+48*y-5*z) (-x-3*y+68*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 114 (-103*x+14*y-121*z) (71*x+80*y+17*z) (-41*x+10*y+109*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have ex3 : ¬ 19 ∣ (x+7*y+10*z) := by
    intro h
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 114 (53*x-66*y+131*z) (11*x+96*y+53*z) (67*x-6*y-71*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 57 (-56*x+7*y-47*z) (22*x+40*y+49*z) (17*x+5*y-58*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have hb : (19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+13*y+16*z)) ∨
      (19 ∣ Q₁ x y z ∧ (19 ∣ (x+6*y+16*z) ∨ 19 ∣ (x+13*y+16*z))) := by
    simp only [ex0, ex1, ex2, ex3, false_or, or_false, false_and, and_false] at hs
    exact hs.symm
  refine ⟨?_,hb⟩
  by_contra hn
  have ha : 3 ∣ x+z := by omega
  have hh : 19 ∣ (x+6*y+16*z) ∨ 19 ∣ (x+13*y+16*z) := by
    rcases hb with h|h
    · exact Or.inl h.1
    · exact h.2
  clear hs h₃ hn hb
  apply miss
  rcases hh with h|h
  · exact transfer x y z 57 (44*x-21*y-37*z) (-3*x-18*y+66*z) (26*x+42*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 114 (7*x-42*y+169*z) (63*x-36*y-75*z) (43*x+84*y+61*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- Incidence at 23. A nonzero nonsquare gives two planes, a zero
residue gives at least one. The last two planes need a separate argument. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table23 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 23,
    ∀ z ∈ Finset.Ico (0 : ℤ) 23, Q₁ x y z % 23 ∈ ({0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
      23 ∣ (1*x+1*y+6*z) ∨ 23 ∣ (1*x+7*y+10*z) ∨
      23 ∣ (1*x+9*y+13*z) ∨ 23 ∣ (1*x+9*y+14*z) ∨
      23 ∣ (1*x+10*y+0*z) ∨ 23 ∣ (1*x+16*y+6*z) ∨
      23 ∣ (1*x+16*y+18*z) ∨ 23 ∣ (1*x+22*y+2*z) ∨
      23 ∣ (1*x+7*y+8*z) ∨ 23 ∣ (1*x+15*y+10*z) ∨
      23 ∣ (1*x+15*y+21*z) ∨ 23 ∣ (1*x+18*y+14*z) ∨
      23 ∣ (1*x+20*y+3*z) ∨ 23 ∣ (1*x+20*y+16*z) ∨
      23 ∣ (1*x+21*y+16*z) ∨ 23 ∣ (1*x+21*y+19*z) ∨
      23 ∣ (1*x+1*y+8*z) ∨ 23 ∣ (1*x+10*y+20*z) ∨
      23 ∣ (1*x+18*y+19*z) ∨ 23 ∣ (1*x+11*y+13*z) ∨
      23 ∣ (1*x+13*y+2*z) ∨ 23 ∣ (1*x+13*y+20*z) ∨
      (23 ∣ (1*x+11*y+0*z) ∧ 23 ∣ (1*x+22*y+3*z)) ∨
      (23 ∣ Q₁ x y z ∧ (23 ∣ (1*x+11*y+0*z) ∨ 23 ∣ (1*x+22*y+3*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma squareScale23 : ∀ k ∈ Finset.Ico (0 : ℤ) 23,
    ∀ a ∈ ({0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ), (k^2*a) % 23 ∈ ({0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma left23 (x y z : ℤ) (ht : 3 ∣ Q₁ x y z)
    (hp : Q₁ x y z % 23 ∈ ({0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    3 ∣ x+y+z ∧
      ((23 ∣ (x+11*y) ∧ 23 ∣ (x+22*y+3*z)) ∨
      (23 ∣ Q₁ x y z ∧ (23 ∣ (x+11*y) ∨ 23 ∣ (x+22*y+3*z)))) := by
  have hprime : Prime (23 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 23 x hprime (by decide)
  have hb (a : ℤ) : a%23 ∈ Finset.Ico (0 : ℤ) 23 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have hs := table23 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale23 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero] at hs
  clear ht hp hb hr hk k
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 23 (16*x+16*y+27*z) (3*x+3*y-28*z) (9*x-14*y+8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (22*x-7*y+13*z) (-3*x+2*y-30*z) (-9*x-17*y+2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (11*x-16*y-18*z) (11*x+7*y+28*z) (4*x+13*y-17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (4*x-10*y+33*z) (-3*x+19*y+4*z) (18*x+y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (16*x-y-23*z) (-11*x-18*y) (14*x+2*y+23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (10*x+22*y-9*z) (-8*x-13*y-25*z) (17*x-4*y+10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (17*x-4*y+30*z) (8*x+13*y-17*z) (-8*x+10*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 23 (7*x-7*y-32*z) (3*x+20*y+6*z) (-18*x-5*y-13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (-25*x-14*y+53*z) (9*x+40*y+3*z) (-31*x-10*y-41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (37*x-20*y-21*z) (x+38*y-13*z) (17*x+2*y+55*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (47*x-8*y+21*z) (-9*x+26*y+41*z) (9*x+20*y-41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (35*x-14*y+53*z) (-33*x+4*y+21*z) (-7*x-34*y-29*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (-7*x-2*y+71*z) (-11*x-36*y-33*z) (37*x+4*y+19*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (43*x+32*y+21*z) (-25*x+6*y+37*z) (17*x-28*y+19*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (x+44*y+39*z) (-33*x-26*y+z) (27*x-8*y+41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 46 (-7*x-32*y+51*z) (39*x+14*y+5*z) (-13*x+26*y+29*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 69 (49*x+3*y-68*z) (-15*x+54*y+18*z) (40*x-6*y+67*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (-28*x-28*y-109*z) (-15*x+54*y+18*z) (-37*x-37*y+26*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 69 (32*x-48*y+65*z) (6*x-9*y-87*z) (41*x+42*y+38*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 138 (-71*x+118*y-17*z) (9*x-48*y-165*z) (-89*x-62*y+37*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 69 (28*x+21*y-89*z) (-11*x-60*y-2*z) (-49*x+15*y-34*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 138 (41*x+2*y+227*z) (-19*x-112*y-85*z) (-101*x+22*y+13*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 138 (-61*x+42*y+173*z) (-13*x-120*y-31*z) (-83*x+30*y-113*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (67*x+y-26*z) (-26*x-56*y+7*z) (-22*x+11*y-79*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 138 (-19*x+6*y+215*z) (3*x+108*y-63*z) (107*x-12*y+53*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (28*x-50*y-59*z) (39*x+24*y+78*z) (-35*x-41*y+22*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 138 (97*x-96*y+31*z) (-81*x-18*y+105*z) (79*x+84*y+85*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (-22*x+59*y-49*z) (-39*x-24*y+48*z) (-13*x-31*y-76*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hb : (23 ∣ (x+11*y) ∧ 23 ∣ (x+22*y+3*z)) ∨
      (23 ∣ Q₁ x y z ∧ (23 ∣ (x+11*y) ∨ 23 ∣ (x+22*y+3*z))) := h
    refine ⟨?_,hb⟩
    by_contra hn
    have ha : 3 ∣ x+z := by omega
    have hh : 23 ∣ (x+11*y) ∨ 23 ∣ (x+22*y+3*z) := by
      rcases hb with h|h
      · exact Or.inl h.1
      · exact h.2
    clear h h₃ hn hb
    apply miss
    rcases hh with h|h
    · exact transfer x y z 69 (73*x+21*y+46*z) (-11*x-6*y-92*z) (-10*x+51*y+23*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 138 (119*x+42*y+173*z) (-103*x-12*y+59*z) (13*x+102*y-53*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- Incidence at 41. A nonzero nonsquare gives two planes, a zero
residue gives at least one. The last two planes need a separate argument. -/
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma table41 : ∀ x ∈ Finset.Ico (0 : ℤ) 2, ∀ y ∈ Finset.Ico (0 : ℤ) 41,
    ∀ z ∈ Finset.Ico (0 : ℤ) 41, Q₁ x y z % 41 ∈ ({0, 3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ) →
      41 ∣ (1*x+0*y+32*z) ∨ 41 ∣ (1*x+2*y+7*z) ∨
      41 ∣ (1*x+3*y+4*z) ∨ 41 ∣ (1*x+11*y+26*z) ∨
      41 ∣ (1*x+12*y+21*z) ∨ 41 ∣ (1*x+15*y+10*z) ∨
      41 ∣ (1*x+16*y+28*z) ∨ 41 ∣ (1*x+16*y+29*z) ∨
      41 ∣ (1*x+18*y+2*z) ∨ 41 ∣ (1*x+18*y+25*z) ∨
      41 ∣ (1*x+20*y+9*z) ∨ 41 ∣ (1*x+20*y+29*z) ∨
      41 ∣ (1*x+21*y+3*z) ∨ 41 ∣ (1*x+34*y+8*z) ∨
      41 ∣ (1*x+35*y+19*z) ∨ 41 ∣ (1*x+35*y+40*z) ∨
      41 ∣ (1*x+39*y+0*z) ∨ 41 ∣ (1*x+39*y+40*z) ∨
      41 ∣ (1*x+40*y+7*z) ∨ 41 ∣ (1*x+40*y+18*z) ∨
      41 ∣ (0*x+1*y+27*z) ∨ 41 ∣ (0*x+1*y+40*z) ∨
      41 ∣ (1*x+0*y+19*z) ∨ 41 ∣ (1*x+4*y+24*z) ∨
      41 ∣ (1*x+10*y+20*z) ∨ 41 ∣ (1*x+12*y+14*z) ∨
      41 ∣ (1*x+14*y+37*z) ∨ 41 ∣ (1*x+15*y+21*z) ∨
      41 ∣ (1*x+21*y+20*z) ∨ 41 ∣ (1*x+24*y+32*z) ∨
      41 ∣ (1*x+31*y+0*z) ∨ 41 ∣ (1*x+37*y+3*z) ∨
      41 ∣ (1*x+2*y+14*z) ∨ 41 ∣ (1*x+4*y+8*z) ∨
      41 ∣ (1*x+10*y+4*z) ∨ 41 ∣ (1*x+11*y+24*z) ∨
      41 ∣ (1*x+14*y+9*z) ∨ 41 ∣ (1*x+34*y+25*z) ∨
      41 ∣ (1*x+3*y+2*z) ∨ 41 ∣ (1*x+31*y+37*z) ∨
      (41 ∣ (1*x+24*y+28*z) ∧ 41 ∣ (1*x+37*y+26*z)) ∨
      (41 ∣ Q₁ x y z ∧ (41 ∣ (1*x+24*y+28*z) ∨ 41 ∣ (1*x+37*y+26*z))) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma squareScale41 : ∀ k ∈ Finset.Ico (0 : ℤ) 41,
    ∀ a ∈ ({0, 3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ), (k^2*a) % 41 ∈ ({0, 3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma left41 (x y z : ℤ) (ht : 3 ∣ Q₁ x y z)
    (hp : Q₁ x y z % 41 ∈ ({0, 3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    3 ∣ x+y+z ∧
      ((41 ∣ (x+24*y+28*z) ∧ 41 ∣ (x+37*y+26*z)) ∨
      (41 ∣ Q₁ x y z ∧ (41 ∣ (x+24*y+28*z) ∨ 41 ∣ (x+37*y+26*z)))) := by
  have hprime : Prime (41 : ℤ) := by decide
  obtain ⟨k,hk,hr⟩ := normalise 41 x hprime (by decide)
  have hb (a : ℤ) : a%41 ∈ Finset.Ico (0 : ℤ) 41 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have hs := table41 _ hr _ (hb (k*y)) _ (hb (k*z)) (by
    rw [scaleQ]
    exact squareScale41 _ (hb k) _ hp)
  simp only [unscale _ k x y z hprime hk, unscaleQ _ k x y z hprime hk] at hs
  simp only [one_mul, zero_mul, add_zero, zero_add] at hs
  clear ht hp hb hr hk k
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    exact transfer x y z 41 (10*x+41*y+33*z) (-17*x-52*z) (32*x-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (14*x+28*y+57*z) (-12*x+17*y-43*z) (-27*x-13*y+16*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (x+44*y+4*z) (24*x-10*y-27*z) (-29*x-5*y-34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (22*x+37*y+39*z) (21*x-15*y-28*z) (-17*x+18*y-32*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (7*x+43*y+24*z) (-12*x-21*y+35*z) (-27*x+4*y-34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (37*x+22*y+42*z) (-18*x-24*y+25*z) (18*x-17*y-25*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (38*x-7*y+39*z) (-11*x+29*y+20*z) (-17*x-26*y+16*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (44*x+7*y+5*z) (-17*x+15*y-42*z) (-2*x-32*y-17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (11*x-7*y-60*z) (11*x+34*y+22*z) (-32*x-2*y-23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (7*x-38*y-30*z) (-29*x+11*y-28*z) (-10*x-16*y+37*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (4*x-43*y-5*z) (9*x+16*y-42*z) (27*x+7*y+38*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (37*x+2*y+48*z) (-24*x-29*y+z) (-9*x+25*y+26*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (28*x+14*y-39*z) (-21*x-31*y-22*z) (25*x-8*y+34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (32*x+22*y+51*z) (-31*x+12*y-2*z) (-2*x-27*y+25*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (22*x+32*y+49*z) (-9*x+13*y-48*z) (-27*x-2*y+20*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (10*x+22*y-51*z) (24*x-21*y+17*z) (9*x+28*y+32*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (2*x+37*y+41*z) (-29*x-24*y) (-8*x+16*y-41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (8*x+25*y-49*z) (-35*x-12*y-6*z) (7*x+27*y+34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (28*x-28*y-9*z) (-26*x-15*y+23*z) (23*x+18*y+38*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 41 (25*x+16*y-42*z) (18*x-18*y+37*z) (-18*x-23*y-37*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (-41*x+44*y+81*z) (41*x-42*y+55*z) (41*x+56*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (-41*x+50*y+73*z) (-41*x-24*y-99*z) (41*x+54*y-13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (43*x+82*y-3*z) (-69*x+z) (31*x+97*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (-x-86*y+17*z) (-33*x+32*y+69*z) (65*x+14*y+43*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (19*x-56*y+93*z) (-3*x-30*y-101*z) (61*x+36*y+31*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (-49*x-14*y+93*z) (33*x+68*y+11*z) (-55*x-4*y-73*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (-23*x-76*y+51*z) (-57*x+22*y-59*z) (27*x-32*y-67*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (85*x+4*y+63*z) (-23*x-58*y-73*z) (17*x+50*y-53*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (71*x+56*y-15*z) (-55*x+34*y+7*z) (-11*x-26*y-97*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (71*x+64*y+17*z) (-57*x+26*y+21*z) (-7*x-4*y-101*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (-11*x+28*y+123*z) (-43*x-62*y-41*z) (59*x-16*y+41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 82 (43*x+74*y-35*z) (-29*x-48*y-87*z) (-49*x+32*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 123 (8*x-66*y-175*z) (93*x+63*y+72*z) (-x-84*y+68*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 123 (-59*x+46*y-170*z) (93*x+63*y+72*z) (-68*x+28*y+73*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 123 (-22*x-129*y+29*z) (-15*x+63*y+126*z) (-85*x-12*y-106*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 123 (-109*x+56*y-52*z) (15*x-63*y-126*z) (-46*x-61*y+83*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 123 (125*x-21*y+8*z) (-66*x-45*y-141*z) (26*x+96*y-19*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 246 (-161*x+112*y-275*z) (-111*x-126*y+171*z) (37*x-122*y-221*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 123 (59*x-48*y-142*z) (72*x+54*y+129*z) (-31*x+69*y-88*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 246 (19*x+250*y+169*z) (-69*x-144*y+189*z) (199*x+16*y+61*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 123 (89*x-66*y+104*z) (-30*x+72*y+99*z) (71*x+51*y-58*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 123 (47*x+125*y-28*z) (30*x-72*y-99*z) (65*x+8*y+134*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 123 (-31*x-111*y+86*z) (-63*x+72*y+24*z) (-40*x-48*y-139*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 246 (-37*x+218*y-187*z) (-171*x-156*y-93*z) (-19*x+92*y+263*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 246 (-167*x-132*y+199*z) (165*x+126*y+207*z) (67*x-168*y-71*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 246 (-229*x+92*y-7*z) (165*x+126*y+207*z) (5*x+56*y-277*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 246 (55*x-222*y-179*z) (-39*x+144*y-213*z) (-179*x-96*y+19*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 123 (-56*x+109*y+19*z) (-66*x-78*y-105*z) (61*x+46*y-80*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hb : (41 ∣ (x+24*y+28*z) ∧ 41 ∣ (x+37*y+26*z)) ∨
      (41 ∣ Q₁ x y z ∧ (41 ∣ (x+24*y+28*z) ∨ 41 ∣ (x+37*y+26*z))) := h
    refine ⟨?_,hb⟩
    by_contra hn
    have ha : 3 ∣ x+z := by omega
    have hh : 41 ∣ (x+24*y+28*z) ∨ 41 ∣ (x+37*y+26*z) := by
      rcases hb with h|h
      · exact Or.inl h.1
      · exact h.2
    clear h h₃ hn hb
    apply miss
    rcases hh with h|h
    · exact transfer x y z 123 (70*x-42*y-131*z) (-32*x+93*y-35*z) (83*x+24*y+110*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 246 (-61*x-84*y+341*z) (-67*x+186*y-61*z) (193*x+48*y+139*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- Two self-isometries of denominator 5. Their sum on the
functional 5*x+3*y-13*z acts by -2/5. -/
set_option maxHeartbeats 2200000 in
lemma escape5 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 5 ∣ (x+2*y) ∧ 5 ∣ (x+4*y+3*z)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        5 * ((5*a+3*b-13*c) + (5*d+3*e-13*f)) = (-2) * (5*x+3*y-13*z) := by
    obtain ⟨h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 5 (3*x-3*y+4*z) (x-y-7*z) (2*x+3*y+z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 5 (4*x+3*y+5*z) (-3*x-y+5*z) (x-3*y) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 5 (-2) 1 2 (by decide) (by decide)
    (fun x y z => 5*x+3*y-13*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane18 x y z (by omega)

/- Two self-isometries of denominator 14. Their sum on the
functional 5*x+3*y-13*z acts by -10/7. -/
set_option maxHeartbeats 2200000 in
lemma escape7 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 7 ∣ (y+3*z) ∧ 7 ∣ (x+3*y+6*z)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        7 * ((5*a+3*b-13*c) + (5*d+3*e-13*f)) = (-10) * (5*x+3*y-13*z) := by
    obtain ⟨h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 14 (7*x-6*y+17*z) (-10*y-16*z) (7*x+6*y-3*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 14 (9*x+6*y+19*z) (-8*x-10*y+8*z) (5*x-6*y-5*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 7 (-10) 3 2 (by decide) (by decide)
    (fun x y z => 5*x+3*y-13*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane18 x y z (by omega)

/- Two self-isometries of denominator 26. Their sum on the
functional 4*x-3*y+15*z acts by -18/13. -/
set_option maxHeartbeats 2200000 in
lemma escape13 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+5*y+4*z)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        13 * ((4*a-3*b+15*c) + (4*d-3*e+15*f)) = (-18) * (4*x-3*y+15*z) := by
    obtain ⟨h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 26 (-9*x+8*y+33*z) (22*x+18*y+6*z) (-9*x+8*y-19*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 26 (-15*x+16*y-21*z) (14*x+18*y+30*z) (13*x-13*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 13 (-18) 7 5 (by decide) (by decide)
    (fun x y z => 4*x-3*y+15*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane21 x y z (by omega)

/- Two self-isometries of denominator 34. Their sum on the
functional 10*x+6*y+3*z acts by -26/17. -/
set_option maxHeartbeats 2200000 in
lemma escape17 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        17 * ((10*a+6*b+3*c) + (10*d+6*e+3*f)) = (-26) * (10*x+6*y+3*z) := by
    obtain ⟨h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 34 (-19*x-32*y-17*z) (-18*x+18*y-34*z) (17*x-17*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 34 (-9*x-16*y+41*z) (-26*x+18*y-10*z) (-9*x-16*y-27*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 17 (-26) 23 15 (by decide) (by decide)
    (fun x y z => 10*x+6*y+3*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane18 x y z (by omega)

/- Two self-isometries of denominator 57. Their sum on the
functional 11*x-y+5*z acts by -14/19. -/
set_option maxHeartbeats 2200000 in
lemma escape19 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 3 ∣ x+y+z ∧ 19 ∣ (x+6*y+16*z) ∧ 19 ∣ (x+13*y+16*z)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        19 * ((11*a-b+5*c) + (11*d-e+5*f)) = (-14) * (11*x-y+5*z) := by
    obtain ⟨h₃,h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 57 (-30*x+9*y-81*z) (13*x+55*y+37*z) (35*x-y-10*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 57 (-9*x+3*y+84*z) (25*x+55*y+z) (-34*x+5*y-31*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 19 (-14) 3 4 (by decide) (by decide)
    (fun x y z => 11*x-y+5*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane21 x y z (by omega)

/- Two self-isometries of denominator 23. Their sum on the
functional 10*x+6*y+3*z acts by -14/23. -/
set_option maxHeartbeats 2200000 in
lemma escape23 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 23 ∣ (x+11*y) ∧ 23 ∣ (x+22*y+3*z)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        23 * ((10*a+6*b+3*c) + (10*d+6*e+3*f)) = (-14) * (10*x+6*y+3*z) := by
    obtain ⟨h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 23 (-6*x-20*y-23*z) (-7*x+15*y-23*z) (15*x+4*y) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 23 (4*x-4*y+35*z) (-15*x+15*y+z) (-11*x-12*y-10*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 23 (-14) 11 18 (by decide) (by decide)
    (fun x y z => 10*x+6*y+3*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane18 x y z (by omega)

/- Two self-isometries of denominator 41. Their sum on the
functional 11*x-y+5*z acts by -74/41. -/
set_option maxHeartbeats 2200000 in
lemma escape41 (n : ℤ) (miss : n ∉ Rep Q₂) (hn : n ∈ Rep Q₁)
    (dom : ∀ x y z, Q₁ x y z = n → 41 ∣ (x+24*y+28*z) ∧ 41 ∣ (x+37*y+26*z)) : False := by
  have step (x y z : ℤ) (he : Q₁ x y z = n) :
      ∃ a b c d e f : ℤ, Q₁ a b c = n ∧ Q₁ d e f = n ∧
        41 * ((11*a-b+5*c) + (11*d-e+5*f)) = (-74) * (11*x-y+5*z) := by
    obtain ⟨h,k⟩ := dom x y z he
    have h₂ := (small x y z (by rw [he]; exact miss)).1
    obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
      rotate x y z 41 (-39*x+7*y-26*z) (17*x+39*y+25*z) (12*x+y-33*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
      rotate x y z 41 (-32*x+5*y+29*z) (21*x+39*y+13*z) (-11*x+3*y-40*z) (by decide)
        (by unfold Q₁; ring) (by omega) (by omega) (by omega)
    exact ⟨a,b,c,d,e,f,ha.trans he,hd.trans he,by omega⟩
  obtain ⟨x,y,z,he⟩ := hn
  have hf := vanish n 41 (-74) 65 36 (by decide) (by decide)
    (fun x y z => 11*x-y+5*z) step x y z he
  apply miss
  rw [← he]
  exact atPlane21 x y z (by omega)

/-- The non-square case at five is due to @czm111111, PR 270365. -/
theorem transfer5 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 5 ∈ ({2, 3} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape5 n miss hn
  intro x y z he
  subst n
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have hs := double5 x y z hp miss
  clear hp ht
  rcases h₃ with h₃|h₃
  · have ha : ¬ 5 ∣ x+3*y+z := by
      intro h
      apply miss
      exact transfer x y z 15 (16*x+3*y+z) (-3*x-9*y+12*z) (-2*x-6*y-17*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    rcases hs with h|h|h
    · exact (ha h.2).elim
    · exact h
    · exact (ha h.1).elim
  · exfalso
    have hh : 5 ∣ x+2*y ∨ 5 ∣ x+4*y+3*z := by
      rcases hs with h|h|h
      · exact Or.inl h.1
      · exact Or.inl h.1
      · exact Or.inr h.2
    apply miss
    rcases hh with h|h
    · exact transfer x y z 30 (11*x+32*y+5*z) (5*x-10*y+35*z) (-23*x+4*y-5*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 15 (4*x+16*y+7*z) (10*x-5*y-5*z) (-7*x+2*y-16*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer7 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 7 ∈ ({3, 5, 6} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape7 n miss hn
  intro x y z he
  subst n
  obtain ⟨h₃, hs⟩ := left7 x y z ht (Finset.mem_insert_of_mem hp) miss
  rcases hs with h|⟨h,_⟩
  · exact h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({3, 5, 6} : Finset ℤ)) hp |>.elim

theorem transfer17 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape17 n miss hn
  intro x y z he
  subst n
  obtain ⟨h₃, hs⟩ := left17 x y z ht (Finset.mem_insert_of_mem hp) miss
  rcases hs with h|⟨h,_⟩
  · exact h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) hp |>.elim

theorem transfer19 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape19 n miss hn
  intro x y z he
  subst n
  obtain ⟨h₃, hs⟩ := left19 x y z ht (Finset.mem_insert_of_mem hp) miss
  rcases hs with h|⟨h,_⟩
  · exact ⟨h₃,h⟩
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) hp |>.elim

theorem transfer23 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape23 n miss hn
  intro x y z he
  subst n
  obtain ⟨h₃, hs⟩ := left23 x y z ht (Finset.mem_insert_of_mem hp) miss
  rcases hs with h|⟨h,_⟩
  · exact h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ)) hp |>.elim

theorem transfer41 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 41 ∈ ({3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape41 n miss hn
  intro x y z he
  subst n
  obtain ⟨h₃, hs⟩ := left41 x y z ht (Finset.mem_insert_of_mem hp) miss
  rcases hs with h|⟨h,_⟩
  · exact h
  · rw [Int.emod_eq_zero_of_dvd h] at hp
    exact (by decide : (0 : ℤ) ∉ ({3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ)) hp |>.elim

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join5_17Rule (a0 a1 a2 b0 b1 b2 b3 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a1 ∧ a2))
    (hb : (b0 ∧ b1) ∨ (b0 ∧ b2) ∨ (b0 ∧ b3) ∨ (b1 ∧ b2) ∨ (b1 ∧ b3) ∨ (b2 ∧ b3))
    (e00 : a0 → b0 → False)
    (e02 : a0 → b2 → False)
    (e03 : a0 → b3 → False)
    (e21 : a2 → b1 → False)
    (e22 : a2 → b2 → False)
    (e23 : a2 → b3 → False) :
    False := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join5_17 (x y z : ℤ) (hp : Q₁ x y z % 5 ∈ ({2, 3} : Finset ℤ))
    (hq : Q₁ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    False := by
  have h₂ := (small x y z miss).1
  have ha := double5 x y z hp miss
  have hb := double17 x y z hq miss
  refine join5_17Rule _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 85 (23*x+y+140*z) (60*x+10*y-45*z) (-19*x+62*y+10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 85 (32*x+89*y+45*z) (39*x-27*y-70*z) (26*x-18*y+95*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 170 (41*x-58*y+255*z) (121*x+32*y-85*z) (-59*x-128*y-85*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 170 (163*x+2*y-71*z) (15*x+20*y+225*z) (-9*x+124*y-67*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 85 (74*x-29*y-33*z) (9*x+16*y+112*z) (-36*x-64*y-23*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 85 (49*x-49*y-68*z) (-72*x-13*y-51*z) (27*x+58*y-34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer85 (n : ℤ) (hp : n % 5 ∈ ({2, 3} : Finset ℤ))
    (hq : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  obtain ⟨x,y,z,rfl⟩ := hn
  exact join5_17 x y z hp hq miss

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join5_19Rule (a0 a1 a2 b0 b1 b2 b3 b4 b5 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a1 ∧ a2))
    (hb : (b0 ∧ b1) ∨ (b0 ∧ b2) ∨ (b0 ∧ b3) ∨ (b0 ∧ b4) ∨ (b0 ∧ b5) ∨ (b1 ∧ b2) ∨ (b1 ∧ b3) ∨ (b1 ∧ b4) ∨ (b1 ∧ b5) ∨ (b2 ∧ b3) ∨ (b2 ∧ b4) ∨ (b2 ∧ b5) ∨ (b3 ∧ b4) ∨ (b3 ∧ b5) ∨ (b4 ∧ b5))
    (e00 : a0 → b0 → False)
    (e01 : a0 → b1 → False)
    (e03 : a0 → b3 → False)
    (e04 : a0 → b4 → False)
    (e13 : a1 → b3 → False)
    (e15 : a1 → b5 → False)
    (e20 : a2 → b0 → False)
    (e21 : a2 → b1 → False)
    (e22 : a2 → b2 → False) :
    False := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join5_19 (x y z : ℤ) (hp : Q₁ x y z % 5 ∈ ({2, 3} : Finset ℤ))
    (hq : Q₁ x y z % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    False := by
  have h₂ := (small x y z miss).1
  have ha := double5 x y z hp miss
  have hb := double19 x y z hq miss
  refine join5_19Rule _ _ _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 95 (37*x+74*y+120*z) (10*x-75*y+35*z) (59*x+23*y-50*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 190 (-83*x-116*y+195*z) (-45*x+150*y+5*z) (139*x+18*y+145*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 95 (14*x+103*y+15*z) (-5*x-30*y+110*z) (73*x+y-10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 95 (28*x+101*y-5*z) (63*x-34*y+60*z) (-2*x-14*y-115*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 190 (-59*x-202*y-89*z) (165*x+40*y+75*z) (-53*x-14*y+197*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 95 (-37*x-101*y-22*z) (60*x+20*y+105*z) (36*x-7*y-89*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 95 (28*x-58*y-111*z) (-10*x+75*y-35*z) (71*x+9*y+68*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 190 (157*x+148*y-9*z) (45*x-150*y-5*z) (9*x+46*y+227*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 190 (23*x+202*y+89*z) (123*x-68*y+129*z) (-117*x-28*y+109*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer95 (n : ℤ) (hp : n % 5 ∈ ({2, 3} : Finset ℤ))
    (hq : n % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  obtain ⟨x,y,z,rfl⟩ := hn
  exact join5_19 x y z hp hq miss

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join7_11Rule (a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a0 ∧ a3) ∨ (a1 ∧ a2) ∨ (a1 ∧ a3) ∨ (a2 ∧ a3))
    (hb : (b0 ∧ b1) ∨ (b0 ∧ b2) ∨ (b0 ∧ b3) ∨ (b0 ∧ b4) ∨ (b0 ∧ b5) ∨ (b1 ∧ b2) ∨ (b1 ∧ b3) ∨ (b1 ∧ b4) ∨ (b1 ∧ b5) ∨ (b2 ∧ b3) ∨ (b2 ∧ b4) ∨ (b2 ∧ b5) ∨ (b3 ∧ b4) ∨ (b3 ∧ b5) ∨ (b4 ∧ b5))
    (e01 : a0 → b1 → False)
    (e03 : a0 → b3 → False)
    (e12 : a1 → b2 → False)
    (e14 : a1 → b4 → False)
    (e15 : a1 → b5 → False)
    (e20 : a2 → b0 → False)
    (e22 : a2 → b2 → False)
    (e23 : a2 → b3 → False)
    (e30 : a3 → b0 → False)
    (e31 : a3 → b1 → False)
    (e32 : a3 → b2 → False)
    (e35 : a3 → b5 → False) :
    a0 ∧ a2 := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join7_11 (x y z : ℤ) (hp : Q₁ x y z % 7 ∈ ({3, 5, 6} : Finset ℤ))
    (hq : Q₁ x y z % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    7 ∣ (y+3*z) ∧ 7 ∣ (x+3*y+6*z) := by
  have h₂ := (small x y z miss).1
  have ha := double7 x y z hp miss
  have hb := double11 x y z hq miss
  refine join7_11Rule _ _ _ _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 77 (56*x+16*y+111*z) (-63*x-7*y+14*z) (14*x+59*y-19*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (49*x+74*y+40*z) (-63*x+7*y-42*z) (28*x-8*y-73*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (46*x-34*y+93*z) (28*x+63*y-7*z) (-43*x+5*y+52*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 154 (-43*x+152*y+3*z) (75*x-18*y+181*z) (-117*x-52*y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (-4*x-29*y-121*z) (41*x-30*y+66*z) (34*x+54*y-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (64*x-4*y-57*z) (-54*x+13*y-65*z) (-9*x-62*y+2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 154 (89*x+148*y+107*z) (-105*x+14*y-147*z) (-45*x-16*y+157*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (16*x+41*y+117*z) (38*x+30*y-59*z) (29*x-46*y+34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (34*x+79*y+45*z) (47*x-38*y-8*z) (-16*x-10*y+83*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (4*x+20*y-117*z) (-63*x-7*y+14*z) (27*x+58*y+38*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (-37*x-31*y-120*z) (-45*x+6*y+58*z) (20*x-54*y+17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 77 (-10*x+76*y-33*z) (64*x-9*y+11*z) (-29*x-26*y-88*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer77 (n : ℤ) (hp : n % 7 ∈ ({3, 5, 6} : Finset ℤ))
    (hq : n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape7 n miss hn
  intro x y z he
  subst n
  exact join7_11 x y z hp hq miss

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join11_17Rule (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a0 ∧ a3) ∨ (a0 ∧ a4) ∨ (a0 ∧ a5) ∨ (a1 ∧ a2) ∨ (a1 ∧ a3) ∨ (a1 ∧ a4) ∨ (a1 ∧ a5) ∨ (a2 ∧ a3) ∨ (a2 ∧ a4) ∨ (a2 ∧ a5) ∨ (a3 ∧ a4) ∨ (a3 ∧ a5) ∨ (a4 ∧ a5))
    (hb : (b0 ∧ b1) ∨ (b0 ∧ b2) ∨ (b0 ∧ b3) ∨ (b1 ∧ b2) ∨ (b1 ∧ b3) ∨ (b2 ∧ b3))
    (e01 : a0 → b1 → False)
    (e02 : a0 → b2 → False)
    (e13 : a1 → b3 → False)
    (e20 : a2 → b0 → False)
    (e21 : a2 → b1 → False)
    (e30 : a3 → b0 → False)
    (e31 : a3 → b1 → False)
    (e40 : a4 → b0 → False)
    (e41 : a4 → b1 → False)
    (e50 : a5 → b0 → False)
    (e52 : a5 → b2 → False) :
    b2 ∧ b3 := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join11_17 (x y z : ℤ) (hp : Q₁ x y z % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ))
    (hq : Q₁ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y) := by
  have h₂ := (small x y z miss).1
  have ha := double11 x y z hp miss
  have hb := double17 x y z hq miss
  refine join11_17Rule _ _ _ _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 187 (-137*x-109*y-236*z) (43*x-90*y+186*z) (-106*x+74*y+59*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (28*x-175*y-137*z) (107*x+126*y-36*z) (-127*x-y-160*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (172*x+134*y+51*z) (-125*x+57*y-136*z) (-10*x+27*y+221*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 374 (-71*x+382*y+15*z) (-89*x-148*y+377*z) (299*x+98*y+137*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (149*x+74*y+246*z) (-147*x-9*y+56*z) (36*x-139*y+13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 374 (395*x+148*y+201*z) (-91*x-18*y-497*z) (49*x-278*y+95*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (-14*x+191*y-57*z) (72*x-74*y-161*z) (109*x+49*y+190*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (35*x+139*y-192*z) (127*x-78*y+62*z) (-98*x-90*y-173*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (164*x+145*y+63*z) (-97*x+18*y+160*z) (-59*x+63*y-188*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 374 (227*x+290*y+429*z) (63*x+36*y-451*z) (-247*x+126*y+11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 187 (-35*x+2*y+286*z) (108*x-97*y-33*z) (-137*x-83*y-88*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer187 (n : ℤ) (hp : n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ))
    (hq : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape17 n miss hn
  intro x y z he
  subst n
  exact join11_17 x y z hp hq miss

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join11_19Rule (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a0 ∧ a3) ∨ (a0 ∧ a4) ∨ (a0 ∧ a5) ∨ (a1 ∧ a2) ∨ (a1 ∧ a3) ∨ (a1 ∧ a4) ∨ (a1 ∧ a5) ∨ (a2 ∧ a3) ∨ (a2 ∧ a4) ∨ (a2 ∧ a5) ∨ (a3 ∧ a4) ∨ (a3 ∧ a5) ∨ (a4 ∧ a5))
    (hb : b0 ∨ b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5)
    (e01 : a0 → b1 → False)
    (e03 : a0 → b3 → False)
    (e05 : a0 → b5 → False)
    (e10 : a1 → b0 → False)
    (e12 : a1 → b2 → False)
    (e13 : a1 → b3 → False)
    (e14 : a1 → b4 → False)
    (e15 : a1 → b5 → False)
    (e20 : a2 → b0 → False)
    (e21 : a2 → b1 → False)
    (e22 : a2 → b2 → False)
    (e23 : a2 → b3 → False)
    (e24 : a2 → b4 → False)
    (e30 : a3 → b0 → False)
    (e31 : a3 → b1 → False)
    (e32 : a3 → b2 → False)
    (e34 : a3 → b4 → False)
    (e35 : a3 → b5 → False)
    (e40 : a4 → b0 → False)
    (e41 : a4 → b1 → False)
    (e42 : a4 → b2 → False)
    (e43 : a4 → b3 → False)
    (e44 : a4 → b4 → False)
    (e45 : a4 → b5 → False)
    (e50 : a5 → b0 → False)
    (e51 : a5 → b1 → False)
    (e52 : a5 → b2 → False)
    (e53 : a5 → b3 → False)
    (e54 : a5 → b4 → False)
    (e55 : a5 → b5 → False) :
    False := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join11_19 (x y z : ℤ) (hp : Q₁ x y z % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ))
    (hq : Q₁ x y z % 19 ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    False := by
  have h₂ := (small x y z miss).1
  have ha := double11 x y z hp miss
  have hb : 19 ∣ (x+2*y+13*z) ∨ 19 ∣ (x+3*y+2*z) ∨ 19 ∣ (x+3*y+8*z) ∨
      19 ∣ (x+6*y+16*z) ∨ 19 ∣ (x+7*y+10*z) ∨ 19 ∣ (x+13*y+16*z) := by
    rcases remain19 x y z hq miss with ⟨_,h⟩|h
    · exact h
    · clear hp hq ha h₂ miss
      grind (splits := 40) only
  refine join11_19Rule _ _ _ _ _ _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 209 (83*x-131*y-214*z) (-70*x-96*y+183*z) (157*x+72*y+124*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (217*x-28*y+52*z) (-60*x+y+237*z) (43*x+163*y-34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (269*x-56*y+599*z) (177*x+2*y-417*z) (9*x+326*y+163*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-184*x-7*y+135*z) (5*x+124*y-182*z) (-65*x-149*y-142*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (223*x+4*y+36*z) (-96*x-117*y-217*z) (13*x+153*y-86*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-107*x-205*y+36*z) (-116*x+102*y-127*z) (68*x-67*y-185*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (259*x+8*y+633*z) (-313*x-234*y-71*z) (-73*x+306*y+125*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (-71*x-410*y-357*z) (-243*x+204*y-221*z) (-117*x-134*y+389*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (-317*x+164*y-435*z) (-147*x-218*y+331*z) (49*x-206*y-389*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (203*x+58*y+216*z) (-76*x-171*y+19*z) (-68*x+100*y+149*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (49*x+14*y-653*z) (-337*x-156*y+21*z) (191*x-244*y+65*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (149*x-113*y+180*z) (76*x+171*y-19*z) (4*x-90*y-221*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-10*x-127*y+261*z) (27*x-96*y-224*z) (153*x+83*y+124*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (419*x+116*y+393*z) (-57*x-342*y-247*z) (81*x+200*y-353*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-188*x+82*y-129*z) (46*x-109*y-193*z) (-85*x-103*y+134*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (251*x-254*y-291*z) (-197*x-192*y+305*z) (277*x+166*y+335*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-151*x+7*y+200*z) (-79*x-78*y-258*z) (64*x-122*y+127*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (205*x+119*y+12*z) (-12*x-61*y+245*z) (-68*x+142*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (127*x+197*y+150*z) (98*x-108*y-113*z) (-7*x-52*y+232*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-40*x+146*y+243*z) (157*x-61*y+86*z) (-122*x-119*y+41*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (217*x-280*y+387*z) (-3*x+314*y+299*z) (-299*x-194*y-17*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (124*x-149*y+141*z) (-101*x+59*y+170*z) (-103*x-124*y-166*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (203*x+34*y-535*z) (-139*x+300*y+111*z) (301*x+36*y+331*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (-35*x-436*y-237*z) (269*x+210*y-161*z) (131*x-64*y+481*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (203*x+292*y-363*z) (243*x-122*y+385*z) (-81*x-238*y-407*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 418 (277*x+394*y+231*z) (-15*x-216*y+407*z) (225*x-104*y-253*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-83*x+17*y+286*z) (-7*x+150*y-132*z) (158*x+18*y+143*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (-68*x-218*y+33*z) (27*x+105*y+242*z) (153*x-32*y-22*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (151*x-140*y+66*z) (74*x+157*y-77*z) (-79*x-97*y-220*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 209 (218*x+79*y+11*z) (-51*x-169*y-132*z) (-49*x+104*y-176*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer209 (n : ℤ) (hp : n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ))
    (hq : n % 19 ∈ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  obtain ⟨x,y,z,rfl⟩ := hn
  exact join11_19 x y z hp hq miss

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join13_17Rule (a0 a1 a2 a3 a4 b0 b1 b2 b3 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a0 ∧ a3) ∨ (a0 ∧ a4) ∨ (a1 ∧ a2) ∨ (a1 ∧ a3) ∨ (a1 ∧ a4) ∨ (a2 ∧ a3) ∨ (a2 ∧ a4) ∨ (a3 ∧ a4))
    (hb : (b0 ∧ b1) ∨ (b0 ∧ b2) ∨ (b0 ∧ b3) ∨ (b1 ∧ b2) ∨ (b1 ∧ b3) ∨ (b2 ∧ b3))
    (e01 : a0 → b1 → False)
    (e10 : a1 → b0 → False)
    (e12 : a1 → b2 → False)
    (e13 : a1 → b3 → False)
    (e22 : a2 → b2 → False)
    (e23 : a2 → b3 → False)
    (e30 : a3 → b0 → False)
    (e32 : a3 → b2 → False)
    (e33 : a3 → b3 → False)
    (e40 : a4 → b0 → False) :
    b2 ∧ b3 := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join13_17 (x y z : ℤ) (hp : Q₁ x y z % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ))
    (hq : Q₁ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    17 ∣ (x+15*y+3*z) ∧ 17 ∣ (x+16*y) := by
  have h₂ := (small x y z miss).1
  have ha := double13 x y z hp miss
  have hb := double17 x y z hq miss
  refine join13_17Rule _ _ _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 442 (319*x-266*y+297*z) (-113*x+212*y+413*z) (257*x+218*y-157*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (193*x+35*y+276*z) (49*x-6*y-262*z) (-40*x-171*y+47*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 442 (-179*x-254*y+483*z) (-269*x+164*y-331*z) (179*x+254*y+401*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (121*x-70*y+306*z) (114*x+124*y-119*z) (-9*x-161*y-136*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (148*x-58*y+291*z) (-138*x-149*y-125*z) (127*x+y-146*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 442 (439*x-116*y+153*z) (-263*x-298*y-289*z) (-19*x+2*y+527*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (161*x+194*y-6*z) (-179*x+41*y-40*z) (58*x+4*y+271*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (178*x+188*y+75*z) (33*x-134*y+184*z) (-108*x+97*y+101*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (76*x-127*y-255*z) (-150*x+82*y-119*z) (145*x+127*y+34*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 221 (154*x-133*y+165*z) (75*x+106*y-188*z) (25*x+109*y+232*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer221 (n : ℤ) (hp : n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ))
    (hq : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape17 n miss hn
  intro x y z he
  subst n
  exact join13_17 x y z hp hq miss

/- Compatibility of the two incidence lists. Each forbidden pair
is certified below by its own change of variables. -/
set_option maxHeartbeats 4000000 in
lemma join13_19Rule (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 : Prop)
    (ha : (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a0 ∧ a3) ∨ (a0 ∧ a4) ∨ (a1 ∧ a2) ∨ (a1 ∧ a3) ∨ (a1 ∧ a4) ∨ (a2 ∧ a3) ∨ (a2 ∧ a4) ∨ (a3 ∧ a4))
    (hb : (b0 ∧ b1) ∨ (b0 ∧ b2) ∨ (b0 ∧ b3) ∨ (b0 ∧ b4) ∨ (b0 ∧ b5) ∨ (b1 ∧ b2) ∨ (b1 ∧ b3) ∨ (b1 ∧ b4) ∨ (b1 ∧ b5) ∨ (b2 ∧ b3) ∨ (b2 ∧ b4) ∨ (b2 ∧ b5) ∨ (b3 ∧ b4) ∨ (b3 ∧ b5) ∨ (b4 ∧ b5))
    (e00 : a0 → b0 → False)
    (e01 : a0 → b1 → False)
    (e04 : a0 → b4 → False)
    (e05 : a0 → b5 → False)
    (e11 : a1 → b1 → False)
    (e13 : a1 → b3 → False)
    (e15 : a1 → b5 → False)
    (e22 : a2 → b2 → False)
    (e24 : a2 → b4 → False)
    (e30 : a3 → b0 → False)
    (e33 : a3 → b3 → False)
    (e35 : a3 → b5 → False)
    (e40 : a4 → b0 → False)
    (e41 : a4 → b1 → False)
    (e42 : a4 → b2 → False)
    (e43 : a4 → b3 → False) :
    a1 ∧ a3 := by
  grind (splits := 40) only

set_option maxHeartbeats 7000000 in
lemma join13_19 (x y z : ℤ) (hp : Q₁ x y z % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ))
    (hq : Q₁ x y z % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (miss : Q₁ x y z ∉ Rep Q₂) :
    13 ∣ (x+2*y+5*z) ∧ 13 ∣ (x+5*y+4*z) := by
  have h₂ := (small x y z miss).1
  have ha := double13 x y z hp miss
  have hb := double19 x y z hq miss
  refine join13_19Rule _ _ _ _ _ _ _ _ _ _ _ ha hb
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro h k
    apply miss
    exact transfer x y z 494 (241*x+254*y+739*z) (-191*x+264*y-393*z) (-289*x-198*y+233*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 494 (523*x+68*y+z) (-171*x-418*y-57*z) (-83*x+112*y-565*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (-x+259*y-48*z) (190*x-57*y-19*z) (-119*x-54*y-278*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 494 (-77*x-298*y-719*z) (-301*x-132*y+333*z) (-121*x+308*y-283*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (151*x+16*y+378*z) (88*x-97*y-223*z) (53*x+197*y-8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 494 (83*x-224*y+701*z) (159*x+422*y+93*z) (-391*x-28*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 494 (-23*x-280*y+639*z) (-275*x+282*y-49*z) (-187*x-322*y-389*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 494 (-427*x-122*y+327*z) (59*x-336*y-383*z) (-197*x+226*y-379*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (-25*x-61*y-402*z) (-81*x-168*y+140*z) (-144*x+113*y-53*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 494 (529*x+32*y+75*z) (-135*x-194*y+487*z) (45*x+394*y+167*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (154*x-140*y-177*z) (-81*x+141*y-194*z) (-144*x-161*y-43*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (196*x-112*y-113*z) (63*x+211*y+96*z) (-99*x-14*y-292*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (131*x+34*y+392*z) (-57*x-209*y-114*z) (-162*x+56*y+79*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (245*x+127*y-4*z) (-146*x+132*y-45*z) (-14*x-99*y-275*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (229*x+155*y+198*z) (-168*x+47*y+119*z) (55*x-158*y+136*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h k
    apply miss
    exact transfer x y z 247 (-199*x-149*y+122*z) (8*x-66*y-309*z) (-101*x+154*y-20*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

theorem transfer247 (n : ℤ) (hp : n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ))
    (hq : n % 19 ∈ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra miss
  apply escape13 n miss hn
  intro x y z he
  subst n
  exact join13_19 x y z hp hq miss

/- These four congruence tests are adapted from the reductions by
@Oceanswave and @huynd2210. -/
lemma atNine (x y z : ℤ) (miss : Q₁ x y z ∉ Rep Q₂) :
    Q₁ x y z % 3 = 1 ∨ (3 ∣ Q₁ x y z ∧ ¬ 9 ∣ Q₁ x y z) := by
  have tab : ∀ x ∈ Finset.Ico (0 : ℤ) 9, ∀ y ∈ Finset.Ico (0 : ℤ) 9,
      ∀ z ∈ Finset.Ico (0 : ℤ) 9, 3 ∣ y-z ∨ 3 ∣ x+y-z ∨
      9 ∣ x+y+z ∨ 9 ∣ 2*x-3*y-13*z ∨ 9 ∣ -x+2*y+2*z ∨ 9 ∣ x+4*y-5*z ∨
      (Q₁ x y z % 3 = 1 ∨ (3 ∣ Q₁ x y z ∧ ¬ 9 ∣ Q₁ x y z)) := by decide +kernel
  have hr (k : ℤ) : k%9 ∈ Finset.Ico (0 : ℤ) 9 := by rw [Finset.mem_Ico]; omega
  obtain ⟨h₂,_,hz,hd⟩ := small x y z miss
  rcases tab _ (hr x) _ (hr y) _ (hr z) with h|h|h|h|h|h|h
  · omega
  · omega
  · exfalso
    apply miss
    exact transfer x y z 9 (7*x+7*y-2*z) (-6*x+3*y+3*z) (-2*x-2*y-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 9 (2*x-3*y-13*z) (-4*x+6*y-z) (7*x+3*y+4*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 9 (8*x+2*y+11*z) (-6*x+3*y+3*z) (-x-7*y+2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 18 (19*x+4*y+13*z) (-3*x+6*y-21*z) (x-14*y-5*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have he := congrA x y z 9
    omega

lemma atTwentyNine (x y z : ℤ) (miss : Q₁ x y z ∉ Rep Q₂) : ¬ 29 ∣ Q₁ x y z := by
  intro h
  have he : 3*((x+18*y+9*z)*(x+21*y+11*z)) =
      Q₁ x y z + 29*(4*x*y + 2*x*z + 39*y^2 + 40*y*z + 10*z^2) := by
    unfold Q₁
    ring
  have hd : (29:ℤ) ∣ 3*((x+18*y+9*z)*(x+21*y+11*z)) := by
    rw [he]
    exact dvd_add h (dvd_mul_right _ _)
  have hp : Prime (29:ℤ) := by decide
  rcases hp.dvd_or_dvd ((hp.dvd_or_dvd hd).resolve_left (by decide)) with h₁|h₂
  · exact miss (atPlane18 x y z h₁)
  · exact miss (atPlane21 x y z h₂)

/-- The two distinct branches at 3 cannot hold simultaneously for a missed value. -/
lemma exclusive (x y z : ℤ) (ht : 3 ∣ Q₁ x y z) (miss : Q₁ x y z ∉ Rep Q₂)
    (h : 3 ∣ x+z) (k : 3 ∣ x+y+z) : False := by
  have tab : ∀ a ∈ Finset.Ico (0 : ℤ) 3, ∀ b ∈ Finset.Ico (0 : ℤ) 3,
      ∀ c ∈ Finset.Ico (0 : ℤ) 3, Q₁ a b c % 3 = 0 →
      3 ∣ a+c → 3 ∣ a+b+c → 3 ∣ b-c := by decide +kernel
  have hr (u : ℤ) : u%3 ∈ Finset.Ico (0 : ℤ) 3 := by rw [Finset.mem_Ico]; omega
  have hs := tab _ (hr x) _ (hr y) _ (hr z) (by rw [congrA]; omega) (by omega) (by omega)
  exact (small x y z miss).2.2.1 (by omega)

theorem transferMixed (n : ℤ) (ht : 3 ∣ n) (h7 : 7 ∣ n)
    (h : 17 ∣ n ∨ 19 ∣ n ∨ 23 ∣ n ∨ 41 ∣ n) (hn : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  obtain ⟨x,y,z,rfl⟩ := hn
  by_contra miss
  apply exclusive x y z ht miss
  · exact (left7 x y z ht (by rw [Int.emod_eq_zero_of_dvd h7]; decide) miss).1
  · rcases h with h|h|h|h
    · exact (left17 x y z ht (by rw [Int.emod_eq_zero_of_dvd h]; decide) miss).1
    · exact (left19 x y z ht (by rw [Int.emod_eq_zero_of_dvd h]; decide) miss).1
    · exact (left23 x y z ht (by rw [Int.emod_eq_zero_of_dvd h]; decide) miss).1
    · exact (left41 x y z ht (by rw [Int.emod_eq_zero_of_dvd h]; decide) miss).1

lemma basic (x y z : ℤ) (miss : Q₁ x y z ∉ Rep Q₂) :
    0 < Q₁ x y z ∧ Odd (Q₁ x y z) := by
  obtain ⟨h₁,h₂,_,_⟩ := small x y z miss
  have tab : ∀ a ∈ Finset.Ico (0 : ℤ) 2, ∀ b ∈ Finset.Ico (0 : ℤ) 2,
      ∀ c ∈ Finset.Ico (0 : ℤ) 2, 2 ∣ a+c → ¬ 2 ∣ b → Q₁ a b c % 2 = 1 := by
    decide +kernel
  have hr (k : ℤ) : k%2 ∈ Finset.Ico (0 : ℤ) 2 := by rw [Finset.mem_Ico]; omega
  have h := tab _ (hr x) _ (hr y) _ (hr z) (by omega) (by omega)
  rw [congrA] at h
  have hn : 0 ≤ Q₁ x y z := by
    unfold Q₁
    nlinarith [sq_nonneg (x+y), sq_nonneg (x+z), sq_nonneg (y+z),
      sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact ⟨by omega, (Q₁ x y z)/2, by omega⟩

/-- The unit class at 3 outside the two-prime transfers. In both cases
it suffices to consider values minimal among those represented by Q₁
in the order given by multiplication by positive integer squares. -/
def H1 : Prop :=
  ∀ n : ℤ, 0 < n → Odd n → n % 3 = 1 → ¬ 29 ∣ n →
    (n % 5 ∈ ({2, 3} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 5 ∈ ({2, 3} : Finset ℤ) →
      n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (n % 7 ∈ ({3, 5, 6} : Finset ℤ) →
      n % 11 ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) →
    (n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ) →
      n % 19 ∉ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ) →
      n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁) →
    n ∈ Rep Q₁ → n ∈ Rep Q₂

/-- Exact valuation one at 3. The value must be zero or a square at
each of the six indicated primes, with further conditions at zero. -/
def H2 : Prop :=
  ∀ n : ℤ, 0 < n → Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ 29 ∣ n →
    n % 5 ∉ ({2, 3} : Finset ℤ) →
    n % 7 ∉ ({3, 5, 6} : Finset ℤ) →
    n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
    n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ) →
    n % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
    n % 41 ∉ ({3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ) →
    (7 ∣ n → ¬ (17 ∣ n ∨ 19 ∣ n ∨ 23 ∣ n ∨ 41 ∣ n)) →
    (19 ∣ n → n % 11 ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁) →
    n ∈ Rep Q₁ → n ∈ Rep Q₂

/-- Descend on the value whenever any smaller represented value
differs from it by a square factor, irrespective of the given vector. -/
lemma descend (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∀ n : ℤ, n.natAbs < N → n ∈ Rep Q₁ → n ∈ Rep Q₂ := by
  induction N with
  | zero => intro n h; omega
  | succ N ih =>
    intro n hN hn
    by_contra miss
    obtain ⟨x,y,z,he⟩ := hn
    have hx : Q₁ x y z ∉ Rep Q₂ := by rw [he]; exact miss
    have hb := basic x y z hx
    have h9 := atNine x y z hx
    have h29 := atTwentyNine x y z hx
    rw [he] at hb h9 h29
    obtain ⟨pos,odd⟩ := hb
    have current : n ∈ Rep Q₁ := ⟨x,y,z,he⟩
    have minimal : ∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁ := by
      intro d m hd hm hrep
      have hp : 0 < m := by
        by_contra! h
        have hs := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) h
        omega
      have hlt : m < n := by
        rw [hm]
        exact lt_mul_of_one_lt_left hp (by nlinarith)
      obtain ⟨a,b,c,ha⟩ := ih m (by omega) hrep
      apply miss
      refine ⟨d*a,d*b,d*c,?_⟩
      rw [hm, ← ha]
      unfold Q₂
      ring
    apply miss
    rcases h9 with h | ⟨h,h'⟩
    · exact h₁ n pos odd h h29
        (fun a b => miss (transfer85 n a b current))
        (fun a b => miss (transfer95 n a b current))
        (fun a b => miss (transfer77 n a b current))
        (fun a b => miss (transfer187 n a b current))
        (fun a b => miss (transfer209 n a b current))
        (fun a b => miss (transfer221 n a b current))
        (fun a b => miss (transfer247 n a b current))
        minimal current
    · exact h₂ n pos odd h h' h29
        (fun hs => miss (transfer5 n h hs current))
        (fun hs => miss (transfer7 n h hs current))
        (fun hs => miss (transfer17 n h hs current))
        (fun hs => miss (transfer19 n h hs current))
        (fun hs => miss (transfer23 n h hs current))
        (fun hs => miss (transfer41 n h hs current))
        (fun h7 hm => miss (transferMixed n h h7 hm current))
        (fun h19 h11 => miss (transfer209 n h11 (by rw [Int.emod_eq_zero_of_dvd h19]; decide) current))
        minimal current

theorem main : H1 → H2 → OMA.R_mo_152889_R1.H2 := by
  intro h₁ h₂ x y z _ _ _
  exact descend h₁ h₂ ((Q₁ x y z).natAbs + 1) _ (Nat.lt_succ_self _) ⟨x,y,z,rfl⟩

end OMA.R_mo_152889_R1_H2_R2
