import OMAReductions.R_mo_152889_R1

/-!
# Local transfers for the discriminant 232 pair

Source: https://mathoverflow.net/questions/152889
Credit: @1E1E1EE

Unconditional results for the direction Q₂ to Q₁:

* If 3 divides the represented value, a nonsquare at any one of
  7, 17 or 23 suffices. No restriction at 5 or 13 is needed.
* Multiples of 3·7·17 or 3·7·23 also transfer.
* Without any condition at 3, simultaneous nonsquares at 5 and 17
  suffice.

Use the small maps in the reductions by @deepqntm and @Oceanswave.
See also the work of @William7743 on descent and the ramified prime.
For the first result we use the rotation idea of @czm111111 (PR 270365)
and the plane method of @dzako (PR 293091), with different local tests.
For each of 7, 17 and 23 a failure of the direct tests forces two
specific planes. Both a rational isometry and its inverse then preserve
integrality on every representation of the same value. Their sum on a
transverse functional has a denominator, forcing arbitrarily high
divisibility. At 7 the axis transfers, and at 17 and 23 the functional
cannot vanish by parity.

Two claims remain open. They concern only minimal represented values
under division by squares, with the local exclusions above.
-/

namespace OMA.R_mo_152889_R1_H1_R1
open OMA.S_mo_152889

lemma transfer (x y z d a b c : ℤ) (hd : d ≠ 0)
    (he : Q₁ a b c = d^2 * Q₂ x y z)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : Q₂ x y z ∈ Rep Q₁ := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hc
  have hs : Q₁ (d*u) (d*v) (d*w) = d^2 * Q₁ u v w := by unfold Q₁; ring
  rw [hs] at he
  exact ⟨u,v,w,mul_left_cancel₀ (pow_ne_zero 2 hd) he⟩

lemma rotate (x y z d a b c : ℤ) (hd : d ≠ 0)
    (he : Q₂ a b c = d^2 * Q₂ x y z)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) :
    ∃ u v w : ℤ, Q₂ u v w = Q₂ x y z ∧ a = d*u ∧ b = d*v ∧ c = d*w := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hc
  have hs : Q₂ (d*u) (d*v) (d*w) = d^2 * Q₂ u v w := by unfold Q₂; ring
  rw [hs] at he
  exact ⟨u,v,w,mul_left_cancel₀ (pow_ne_zero 2 hd) he,rfl,rfl,rfl⟩

/-- An integral functional in the transverse plane must vanish.
The coefficients u and v certify that the trace numerator is a unit modulo p. -/
lemma vanish (n p r u v : ℤ) (hp : 2 ≤ p) (hbez : u*p + v*r = 1)
    (F : ℤ → ℤ → ℤ → ℤ)
    (hstep : ∀ x y z, Q₂ x y z = n →
      ∃ a b c d e f, Q₂ a b c = n ∧ Q₂ d e f = n ∧
        p * (F a b c + F d e f) = r * F x y z)
    (x y z : ℤ) (h : Q₂ x y z = n) : F x y z = 0 := by
  have hpow (k : ℕ) : ∀ a b c, Q₂ a b c = n → p^k ∣ F a b c := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b c habc
      obtain ⟨i,j,l,s,t,w,h₁,h₂,h₃⟩ := hstep a b c habc
      have he : F a b c = p * (u * F a b c + v * (F i j l + F s t w)) := by
        linear_combination -(F a b c) * hbez - v * h₃
      rw [he, pow_succ']
      apply mul_dvd_mul_left
      exact dvd_add (dvd_mul_of_dvd_right (ih a b c habc) _)
        (dvd_mul_of_dvd_right (dvd_add (ih i j l h₁) (ih s t w h₂)) _)
  by_contra hn
  have hb := Int.natAbs_le_of_dvd_ne_zero (hpow (F x y z).natAbs x y z h) hn
  rw [Int.natAbs_pow] at hb
  exact Nat.lt_two_pow_self.not_ge
    ((Nat.pow_le_pow_left (show 2 ≤ p.natAbs by omega) _).trans hb)

lemma congrB (x y z m : ℤ) :
    Q₂ (x%m) (y%m) (z%m) % m = Q₂ x y z % m := by
  change Q₂ (x%m) (y%m) (z%m) ≡ Q₂ x y z [ZMOD m]
  unfold Q₂
  have hx := Int.mod_modEq x m
  have hy := Int.mod_modEq y m
  have hz := Int.mod_modEq z m
  gcongr

lemma small (x y z : ℤ) (miss : Q₂ x y z ∉ Rep Q₁) :
    2 ∣ x+y ∧ ¬ 2 ∣ x+z ∧ ¬ 3 ∣ z ∧ ¬ 3 ∣ x-y := by
  have hx : ¬ 2 ∣ x+z := by
    intro h
    apply miss
    exact transfer x y z 2 (x+2*y-z) (-2*y-2*z) (x+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have hy : ¬ 2 ∣ y+z := by
    intro h
    apply miss
    exact transfer x y z 2 (2*x+y+z) (-2*y-2*z) (y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  refine ⟨by omega, hx, ?_, ?_⟩
  · intro h
    apply miss
    exact transfer x y z 6 (3*x-3*y+4*z) (6*y+6*z) (3*x+3*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · intro h
    apply miss
    exact transfer x y z 3 (x-y+3*z) (-3*y-3*z) (-2*x-y) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

lemma three (x y z : ℤ) (ht : 3 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁) :
    3 ∣ x+y ∨ 3 ∣ x-z := by
  have table : ∀ a ∈ Finset.Ico (0 : ℤ) 3, ∀ b ∈ Finset.Ico (0 : ℤ) 3,
      ∀ c ∈ Finset.Ico (0 : ℤ) 3, Q₂ a b c % 3 = 0 →
      3 ∣ c ∨ 3 ∣ a-b ∨ 3 ∣ a+b ∨ 3 ∣ a-c := by decide +kernel
  have hr (k : ℤ) : k%3 ∈ Finset.Ico (0 : ℤ) 3 := by rw [Finset.mem_Ico]; omega
  have h := table _ (hr x) _ (hr y) _ (hr z) (by rw [congrB]; omega)
  obtain ⟨_, _, hz, hd⟩ := small x y z miss
  omega

/- At a nonsquare there are two incident planes, and at zero there
is at least one. An unlisted plane would give a direct transfer. -/
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
lemma table7 : ∀ x ∈ Finset.Ico (0 : ℤ) 7, ∀ y ∈ Finset.Ico (0 : ℤ) 7,
    ∀ z ∈ Finset.Ico (0 : ℤ) 7, (Q₂ x y z % 7 ∈ ({3, 5, 6} : Finset ℤ) ∨ 7 ∣ Q₂ x y z) →
      7 ∣ (y+6*z) ∨ 7 ∣ (x+y+5*z) ∨ 7 ∣ (x) ∨
      7 ∣ (x+z) ∨ 7 ∣ (x+y+4*z) ∨ 7 ∣ (x+4*y) ∨
      ((7 ∣ (y+2*z) ∧ 7 ∣ (x+4*y+5*z)) ∨
      (7 ∣ Q₂ x y z ∧ (7 ∣ (y+2*z) ∨ 7 ∣ (x+4*y+5*z)))) := by
  decide +kernel

set_option maxHeartbeats 4800000 in
lemma left7 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : Q₂ x y z % 7 ∈ ({3, 5, 6} : Finset ℤ) ∨ 7 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁) :
    (7 ∣ (y+2*z) ∧ 7 ∣ (x+4*y+5*z)) ∨
      (7 ∣ Q₂ x y z ∧ (7 ∣ (y+2*z) ∨ 7 ∣ (x+4*y+5*z))) := by
  have hr (k : ℤ) : k%7 ∈ Finset.Ico (0 : ℤ) 7 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have he := congrB x y z 7
  have hs := table7 _ (hr x) _ (hr y) _ (hr z) (by
    simp only [Int.dvd_iff_emod_eq_zero, he] at hp ⊢
    exact hp)
  clear ht hp hr
  rcases hs with h | h | h | h | h | h | h
  · exfalso
    apply miss
    have hL : 7 ∣ (y+6*z) := by omega
    clear h
    exact transfer x y z 7 (-8*y+z) (7*x+5*y+2*z) (-y-6*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 7 ∣ (x+y+5*z) := by omega
    clear h
    exact transfer x y z 7 (5*x-2*y+4*z) (7*y+7*z) (-4*x-4*y+z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 7 ∣ (x) := by omega
    clear h
    exact transfer x y z 14 (-x+7*y-14*z) (14*y+14*z) (-9*x-7*y) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 7 ∣ (x+z) := by omega
    clear h
    exact transfer x y z 14 (-9*x-7*y-16*z) (10*x+14*y-4*z) (5*x-7*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 7 ∣ (x+y+4*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 21 (-3*x+18*y-12*z) (7*x-14*y-21*z) (-13*x-13*y-3*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 42 (9*x+51*y+36*z) (-16*x-30*y+34*z) (25*x-3*y+2*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 7 ∣ (x+4*y) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 42 (27*x+3*y+42*z) (14*x-28*y-42*z) (-23*x-29*y) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 21 (6*x+24*y+21*z) (-20*x-3*y-7*z) (5*x+6*y-14*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · omega

lemma planes7 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : Q₂ x y z % 7 ∈ ({3, 5, 6} : Finset ℤ)) (miss : Q₂ x y z ∉ Rep Q₁) :
    7 ∣ (y+2*z) ∧ 7 ∣ (x+4*y+5*z) := by
  have hn : ¬ 7 ∣ Q₂ x y z := by
    intro h
    rw [Int.emod_eq_zero_of_dvd h] at hp
    revert hp
    decide
  rcases left7 x y z ht (Or.inl hp) miss with h | ⟨h,_⟩
  · exact h
  · exact (hn h).elim

/-- The two exceptional planes also transfer when the input is
on the other branch at three. This includes the zero residue. -/
lemma zero7 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : 7 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁)
    (hr : 3 ∣ x-z) : False := by
  have h₂ := (small x y z miss).1
  have hs : 7 ∣ (y+2*z) ∨ 7 ∣ (x+4*y+5*z) := by
    rcases left7 x y z ht (Or.inr hp) miss with h | h
    · exact Or.inl h.1
    · exact h.2
  apply miss
  clear ht hp
  rcases hs with h | h
  · have hL : 7 ∣ (y+2*z) := by omega
    clear h
    exact transfer x y z 21 (7*x-21*y-7*z) (3*y+27*z) (-14*x-9*y-4*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hL : 7 ∣ (x+4*y+5*z) := by omega
    clear h
    exact transfer x y z 42 (-7*x-21*y-56*z) (-24*x+30*y+6*z) (-19*x-27*y+10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

set_option maxHeartbeats 1200000 in
lemma simultaneous7 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 7 ∈ ({3, 5, 6} : Finset ℤ)) (miss : n ∉ Rep Q₁)
    (x y z : ℤ) (he : Q₂ x y z = n) :
    ∃ a b c d e f : ℤ, Q₂ a b c = n ∧ Q₂ d e f = n ∧
          7 * ((a-2*b) + (d-2*e)) = (-10) * (x-2*y) ∧
          7 * ((b+2*c) + (e+2*f)) = (-10) * (y+2*z) := by
  subst n
  obtain ⟨h,k⟩ := planes7 x y z ht hp miss
  have h₂ := (small x y z miss).1
  clear ht hp miss
  obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
    rotate x y z 14 (7*x+19*y+10*z) (7*x-5*y-10*z) (-7*x+3*y-8*z) (by decide)
      (by unfold Q₂; ring) (by omega) (by omega) (by omega)
  obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
    rotate x y z 14 (5*x+13*y-10*z) (9*x+y+10*z) (-x-11*y-12*z) (by decide)
      (by unfold Q₂; ring) (by omega) (by omega) (by omega)
  refine ⟨a,b,c,d,e,f,ha,hd,?_⟩
  constructor <;> omega

/-- Unconditional transfer to the first form on the indicated classes. -/
theorem transfer7 (n : ℤ) (ht : 3 ∣ n) (hp : n % 7 ∈ ({3, 5, 6} : Finset ℤ))
    (hn : n ∈ Rep Q₂) : n ∈ Rep Q₁ := by
  by_contra miss
  obtain ⟨x,y,z,he⟩ := hn
  have hf0 := vanish n 7 (-10) 3 2 (by decide) (by decide)
    (fun x y z => x-2*y) (by
      intro i j k h
      obtain ⟨a,b,c,d,e,f,ha,hd,h₁,h₂⟩ := simultaneous7 n ht hp miss i j k h
      exact ⟨a,b,c,d,e,f,ha,hd,h₁⟩) x y z he
  have hf1 := vanish n 7 (-10) 3 2 (by decide) (by decide)
    (fun x y z => y+2*z) (by
      intro i j k h
      obtain ⟨a,b,c,d,e,f,ha,hd,h₁,h₂⟩ := simultaneous7 n ht hp miss i j k h
      exact ⟨a,b,c,d,e,f,ha,hd,h₂⟩) x y z he
  apply miss
  refine ⟨4*z,3*z,0,?_⟩
  have h₁ : x = -4*z := by omega
  have h₂ : y = -2*z := by omega
  rw [← he, h₁, h₂]
  unfold Q₁ Q₂
  ring

/- At a nonsquare there are two incident planes, and at zero there
is at least one. An unlisted plane would give a direct transfer. -/
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
lemma table17 : ∀ x ∈ Finset.Ico (0 : ℤ) 17, ∀ y ∈ Finset.Ico (0 : ℤ) 17,
    ∀ z ∈ Finset.Ico (0 : ℤ) 17, (Q₂ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) ∨ 17 ∣ Q₂ x y z) →
      17 ∣ (y+15*z) ∨ 17 ∣ (x+3*z) ∨ 17 ∣ (x+2*y+6*z) ∨
      17 ∣ (x+5*y+13*z) ∨ 17 ∣ (x+6*y+6*z) ∨ 17 ∣ (x+8*y+13*z) ∨
      17 ∣ (x+13*y+10*z) ∨ 17 ∣ (x+16*y) ∨ 17 ∣ (z) ∨
      17 ∣ (x+3*y+5*z) ∨ 17 ∣ (x+7*y+11*z) ∨ 17 ∣ (x+11*y+12*z) ∨
      17 ∣ (x+14*y+5*z) ∨ 17 ∣ (x+15*y+z) ∨
      ((17 ∣ (x+4*y+z) ∧ 17 ∣ (x+10*y+10*z)) ∨
      (17 ∣ Q₂ x y z ∧ (17 ∣ (x+4*y+z) ∨ 17 ∣ (x+10*y+10*z))) ∨
      ((17 ∣ (x+y+3*z) ∨ 17 ∣ (x+12*y)) ∧
        ((17 ∣ (x+y+3*z) ∧ 17 ∣ (x+12*y)) ∨ 17 ∣ (x+4*y+z) ∨ 17 ∣ (x+10*y+10*z) ∨ 17 ∣ Q₂ x y z))) := by
  decide +kernel

set_option maxHeartbeats 4800000 in
lemma left17 (x y z : ℤ)
    (hp : Q₂ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) ∨ 17 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁) :
    (17 ∣ (x+4*y+z) ∧ 17 ∣ (x+10*y+10*z)) ∨
      (17 ∣ Q₂ x y z ∧ (17 ∣ (x+4*y+z) ∨ 17 ∣ (x+10*y+10*z))) ∨
      ((17 ∣ (x+y+3*z) ∨ 17 ∣ (x+12*y)) ∧
        ((17 ∣ (x+y+3*z) ∧ 17 ∣ (x+12*y)) ∨ 17 ∣ (x+4*y+z) ∨ 17 ∣ (x+10*y+10*z) ∨ 17 ∣ Q₂ x y z)) := by
  have hr (k : ℤ) : k%17 ∈ Finset.Ico (0 : ℤ) 17 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have he := congrB x y z 17
  have hs := table17 _ (hr x) _ (hr y) _ (hr z) (by
    simp only [Int.dvd_iff_emod_eq_zero, he] at hp ⊢
    exact hp)
  clear hp hr
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    have hL : 17 ∣ (y+15*z) := by omega
    clear h
    exact transfer x y z 17 (2*y-21*z) (17*x+6*y+5*z) (13*y+8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+3*z) := by omega
    clear h
    exact transfer x y z 17 (15*x+17*y+11*z) (5*x-17*y-2*z) (x-14*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+2*y+6*z) := by omega
    clear h
    exact transfer x y z 17 (14*x+11*y+16*z) (-12*x-7*y+13*z) (-3*x+11*y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+5*y+13*z) := by omega
    clear h
    exact transfer x y z 17 (15*x+7*y-9*z) (5*x-9*y+14*z) (-6*x-13*y-10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+6*y+6*z) := by omega
    clear h
    exact transfer x y z 17 (3*x-16*y-16*z) (16*x+11*y+11*z) (-4*x-7*y+10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+8*y+13*z) := by omega
    clear h
    exact transfer x y z 17 (13*x+19*y-z) (9*x-13*y-2*z) (-5*x-6*y-14*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+13*y+10*z) := by omega
    clear h
    exact transfer x y z 17 (15*x+8*y+14*z) (-8*x-19*y+5*z) (-6*x+7*y+8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+16*y) := by omega
    clear h
    exact transfer x y z 17 (8*x-8*y-17*z) (12*x+5*y+17*z) (3*x+14*y) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (z) := by omega
    clear h
    exact transfer x y z 34 (17*x-17*y-32*z) (34*y-14*z) (17*x+17*y+22*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+3*y+5*z) := by omega
    clear h
    exact transfer x y z 34 (33*x+31*y+12*z) (-2*x-6*y-44*z) (3*x-25*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+7*y+11*z) := by omega
    clear h
    exact transfer x y z 34 (31*x+13*y-16*z) (-18*x+10*y-28*z) (-9*x-29*y-14*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+11*y+12*z) := by omega
    clear h
    exact transfer x y z 34 (23*x-19*y+4*z) (18*x+28*y-22*z) (5*x+21*y+26*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+14*y+5*z) := by omega
    clear h
    exact transfer x y z 34 (9*x+41*y-6*z) (-32*x-6*y+10*z) (9*x+7*y+28*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 17 ∣ (x+15*y+z) := by omega
    clear h
    exact transfer x y z 34 (21*x+43*y+4*z) (-10*x-14*y-44*z) (15*x-13*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · omega

lemma extra17 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁)
    (hs : 17 ∣ (x+y+3*z) ∨ 17 ∣ (x+12*y)) : False := by
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  apply miss
  rcases hs with h | h
  · have hL : 17 ∣ (x+y+3*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 102 (15*x+117*y+96*z) (82*x-20*y+42*z) (29*x+29*y-66*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 51 (45*x-6*y-18*z) (16*x+33*y+65*z) (2*x+36*y-11*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hL : 17 ∣ (x+12*y) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 51 (9*x+57*y+51*z) (5*x+26*y-51*z) (31*x-2*y) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 102 (57*x+21*y-102*z) (-16*x+114*y+34*z) (49*x+27*y+68*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

lemma planes17 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : Q₂ x y z % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : Q₂ x y z ∉ Rep Q₁) :
    17 ∣ (x+4*y+z) ∧ 17 ∣ (x+10*y+10*z) := by
  have hn : ¬ 17 ∣ Q₂ x y z := by
    intro h
    rw [Int.emod_eq_zero_of_dvd h] at hp
    revert hp
    decide
  rcases left17 x y z (Or.inl hp) miss with h | ⟨h,_⟩ | ⟨h,_⟩
  · exact h
  · exact (hn h).elim
  · exact (extra17 x y z ht miss h).elim

/-- The two exceptional planes also transfer when the input is
on the other branch at three. This includes the zero residue. -/
lemma zero17 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : 17 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁)
    (hr : 3 ∣ x+y) : False := by
  have h₂ := (small x y z miss).1
  have hs : 17 ∣ (x+4*y+z) ∨ 17 ∣ (x+10*y+10*z) := by
    rcases left17 x y z (Or.inr hp) miss with h | h | h
    · exact Or.inl h.1
    · exact h.2
    · exact (extra17 x y z ht miss h.1).elim
  apply miss
  clear ht hp
  rcases hs with h | h
  · have hL : 17 ∣ (x+4*y+z) := by omega
    clear h
    exact transfer x y z 51 (20*x+29*y-48*z) (-39*x-54*y-39*z) (20*x-22*y+3*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hL : 17 ∣ (x+10*y+10*z) := by omega
    clear h
    exact transfer x y z 102 (97*x+y+18*z) (-54*x-132*y-30*z) (-5*x+y-84*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

set_option maxHeartbeats 1200000 in
lemma simultaneous17 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (miss : n ∉ Rep Q₁)
    (x y z : ℤ) (he : Q₂ x y z = n) :
    ∃ a b c d e f : ℤ, Q₂ a b c = n ∧ Q₂ d e f = n ∧
          17 * ((7*a-c) + (7*d-f)) = 26 * (7*x-z) := by
  subst n
  obtain ⟨h,k⟩ := planes17 x y z ht hp miss
  have h₂ := (small x y z miss).1
  clear ht hp miss
  obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
    rotate x y z 17 (11*x-7*y+11*z) (-2*x-8*y-19*z) (-11*x-10*y+6*z) (by decide)
      (by unfold Q₂; ring) (by omega) (by omega) (by omega)
  obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
    rotate x y z 17 (14*x+4*y-13*z) (-13*x-11*y-11*z) (4*x-11*y+6*z) (by decide)
      (by unfold Q₂; ring) (by omega) (by omega) (by omega)
  refine ⟨a,b,c,d,e,f,ha,hd,?_⟩
  omega

/-- Unconditional transfer to the first form on the indicated classes. -/
theorem transfer17 (n : ℤ) (ht : 3 ∣ n) (hp : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ))
    (hn : n ∈ Rep Q₂) : n ∈ Rep Q₁ := by
  by_contra miss
  obtain ⟨x,y,z,he⟩ := hn
  have hf0 := vanish n 17 26 (-3) 2 (by decide) (by decide)
    (fun x y z => 7*x-z) (simultaneous17 n ht hp miss) x y z he
  have hbad := (small x y z (by rw [he]; exact miss)).2.1
  omega

/- At a nonsquare there are two incident planes, and at zero there
is at least one. An unlisted plane would give a direct transfer. -/
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
lemma table23 : ∀ x ∈ Finset.Ico (0 : ℤ) 23, ∀ y ∈ Finset.Ico (0 : ℤ) 23,
    ∀ z ∈ Finset.Ico (0 : ℤ) 23, (Q₂ x y z % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) ∨ 23 ∣ Q₂ x y z) →
      23 ∣ (x+2*y+2*z) ∨ 23 ∣ (x+5*y+10*z) ∨ 23 ∣ (x+9*y+z) ∨
      23 ∣ (x+10*y) ∨ 23 ∣ (x+10*y+19*z) ∨ 23 ∣ (x+12*y+16*z) ∨
      23 ∣ (x+14*y+8*z) ∨ 23 ∣ (x+22*y+6*z) ∨ 23 ∣ (x+7*z) ∨
      23 ∣ (x+y+10*z) ∨ 23 ∣ (x+2*y+15*z) ∨ 23 ∣ (x+5*y+2*z) ∨
      23 ∣ (x+14*y+12*z) ∨ 23 ∣ (x+19*y+21*z) ∨ 23 ∣ (x+21*y+8*z) ∨
      23 ∣ (x+22*y+16*z) ∨ 23 ∣ (x+21*z) ∨ 23 ∣ (x+9*y+12*z) ∨
      23 ∣ (x+15*y+19*z) ∨ 23 ∣ (x+12*y+15*z) ∨ 23 ∣ (x+15*y+7*z) ∨
      23 ∣ (x+19*y+6*z) ∨
      ((23 ∣ (x+y+z) ∧ 23 ∣ (x+3*y)) ∨
      (23 ∣ Q₂ x y z ∧ (23 ∣ (x+y+z) ∨ 23 ∣ (x+3*y)))) := by
  decide +kernel

set_option maxHeartbeats 4800000 in
lemma left23 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : Q₂ x y z % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) ∨ 23 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁) :
    (23 ∣ (x+y+z) ∧ 23 ∣ (x+3*y)) ∨
      (23 ∣ Q₂ x y z ∧ (23 ∣ (x+y+z) ∨ 23 ∣ (x+3*y))) := by
  have hr (k : ℤ) : k%23 ∈ Finset.Ico (0 : ℤ) 23 := by rw [Finset.mem_Ico]; omega
  have h₂ := (small x y z miss).1
  have h₃ := three x y z ht miss
  have he := congrB x y z 23
  have hs := table23 _ (hr x) _ (hr y) _ (hr z) (by
    simp only [Int.dvd_iff_emod_eq_zero, he] at hp ⊢
    exact hp)
  clear ht hp hr
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    apply miss
    have hL : 23 ∣ (x+2*y+2*z) := by omega
    clear h
    exact transfer x y z 23 (10*x-3*y-26*z) (3*x+29*y+6*z) (-15*x-7*y-7*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+5*y+10*z) := by omega
    clear h
    exact transfer x y z 23 (17*x+16*y-14*z) (23*y+23*z) (8*x-6*y+11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+9*y+z) := by omega
    clear h
    exact transfer x y z 23 (18*x+y+18*z) (-11*x-30*y-11*z) (-10*x+2*y+13*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+10*y) := by omega
    clear h
    exact transfer x y z 23 (16*x+22*y+23*z) (12*x+5*y-23*z) (3*x-16*y) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+10*y+19*z) := by omega
    clear h
    exact transfer x y z 23 (10*x+8*y+29*z) (15*x-11*y-14*z) (-11*x-18*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+12*y+16*z) := by omega
    clear h
    exact transfer x y z 23 (21*x+22*y+14*z) (-13*x+5*y+22*z) (-5*x+9*y-11*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+14*y+8*z) := by omega
    clear h
    exact transfer x y z 23 (22*x+9*y-8*z) (-12*x-7*y-27*z) (-3*x-19*y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+22*y+6*z) := by omega
    clear h
    exact transfer x y z 23 (x-y+29*z) (-3*x+26*y+5*z) (15*x+8*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+7*z) := by omega
    clear h
    exact transfer x y z 46 (39*x+23*y-26*z) (8*x-46*y+10*z) (-21*x-23*y-32*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+y+10*z) := by omega
    clear h
    exact transfer x y z 46 (15*x+61*y+12*z) (40*x-6*y-14*z) (-13*x-13*y-38*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+2*y+15*z) := by omega
    clear h
    exact transfer x y z 46 (-11*x+47*y-4*z) (18*x-10*y-52*z) (-27*x-31*y-14*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+5*y+2*z) := by omega
    clear h
    exact transfer x y z 46 (33*x-19*y-26*z) (26*x+38*y+52*z) (-15*x-29*y+16*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+14*y+12*z) := by omega
    clear h
    exact transfer x y z 46 (x+37*y-34*z) (-30*x-52*y-38*z) (-21*x+5*y+24*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+19*y+21*z) := by omega
    clear h
    exact transfer x y z 46 (47*x+19*y-2*z) (46*y+46*z) (-9*x+13*y-28*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+21*y+8*z) := by omega
    clear h
    exact transfer x y z 46 (29*x+57*y+2*z) (-30*x+14*y+36*z) (15*x-7*y+28*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+22*y+16*z) := by omega
    clear h
    exact transfer x y z 46 (-29*x+29*y-4*z) (18*x+28*y+58*z) (25*x+21*y-14*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+21*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 69 (30*x+69*y+78*z) (55*x-23*y-18*z) (-22*x-46*y+21*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (30*x+69*y+78*z) (-4*x-69*y+31*z) (37*x-28*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+9*y+12*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 69 (48*x+87*y+24*z) (x-14*y+81*z) (-40*x+8*y+3*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (48*x+87*y+24*z) (-52*x+15*y+43*z) (13*x-21*y+41*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+15*y+19*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 69 (2*x+53*y-54*z) (-60*x-3*y+33*z) (-19*x-55*y-39*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 138 (-19*x+129*y-62*z) (120*x+6*y-66*z) (41*x+63*y+112*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+12*y+15*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 138 (111*x+159*y+78*z) (-94*x+68*y-30*z) (-35*x-29*y+96*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 138 (111*x+159*y+78*z) (-80*x+6*y+134*z) (-49*x+33*y-68*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+15*y+7*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 138 (21*x+177*y+78*z) (50*x+14*y-156*z) (-89*x-47*y-48*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (54*x+51*y-36*z) (-52*x-21*y-65*z) (-11*x+42*y+38*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 23 ∣ (x+19*y+6*z) := by omega
    clear h
    rcases h₃ with h₃ | h₃
    · exact transfer x y z 138 (109*x+y+102*z) (-96*x-30*y+114*z) (-35*x-113*y-72*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
    · exact transfer x y z 69 (43*x+12*y+74*z) (48*x+15*y-57*z) (-2*x+54*y+11*z) (by decide)
        (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · omega

lemma planes23 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : Q₂ x y z % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ)) (miss : Q₂ x y z ∉ Rep Q₁) :
    23 ∣ (x+y+z) ∧ 23 ∣ (x+3*y) := by
  have hn : ¬ 23 ∣ Q₂ x y z := by
    intro h
    rw [Int.emod_eq_zero_of_dvd h] at hp
    revert hp
    decide
  rcases left23 x y z ht (Or.inl hp) miss with h | ⟨h,_⟩
  · exact h
  · exact (hn h).elim

/-- The two exceptional planes also transfer when the input is
on the other branch at three. This includes the zero residue. -/
lemma zero23 (x y z : ℤ) (ht : 3 ∣ Q₂ x y z)
    (hp : 23 ∣ Q₂ x y z) (miss : Q₂ x y z ∉ Rep Q₁)
    (hr : 3 ∣ x+y) : False := by
  have h₂ := (small x y z miss).1
  have hs : 23 ∣ (x+y+z) ∨ 23 ∣ (x+3*y) := by
    rcases left23 x y z ht (Or.inr hp) miss with h | h
    · exact Or.inl h.1
    · exact h.2
  apply miss
  clear ht hp
  rcases hs with h | h
  · have hL : 23 ∣ (x+y+z) := by omega
    clear h
    exact transfer x y z 138 (125*x-13*y-36*z) (42*x+180*y+42*z) (-x-y+114*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hL : 23 ∣ (x+3*y) := by omega
    clear h
    exact transfer x y z 69 (37*x+19*y-69*z) (45*x+66*y+69*z) (-29*x+28*y) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

set_option maxHeartbeats 1200000 in
lemma simultaneous23 (n : ℤ) (ht : 3 ∣ n)
    (hp : n % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ)) (miss : n ∉ Rep Q₁)
    (x y z : ℤ) (he : Q₂ x y z = n) :
    ∃ a b c d e f : ℤ, Q₂ a b c = n ∧ Q₂ d e f = n ∧
          23 * ((7*a-c) + (7*d-f)) = 14 * (7*x-z) := by
  subst n
  obtain ⟨h,k⟩ := planes23 x y z ht hp miss
  have h₂ := (small x y z miss).1
  clear ht hp miss
  obtain ⟨a,b,c,ha,ha₁,ha₂,ha₃⟩ :=
    rotate x y z 46 (19*x+19*y-50*z) (-37*x-37*y-14*z) (23*x-23*y) (by decide)
      (by unfold Q₂; ring) (by omega) (by omega) (by omega)
  obtain ⟨d,e,f,hd,hd₁,hd₂,hd₃⟩ :=
    rotate x y z 46 (7*x-25*y+46*z) (7*x-25*y-46*z) (-37*x-19*y) (by decide)
      (by unfold Q₂; ring) (by omega) (by omega) (by omega)
  refine ⟨a,b,c,d,e,f,ha,hd,?_⟩
  omega

/-- Unconditional transfer to the first form on the indicated classes. -/
theorem transfer23 (n : ℤ) (ht : 3 ∣ n) (hp : n % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ))
    (hn : n ∈ Rep Q₂) : n ∈ Rep Q₁ := by
  by_contra miss
  obtain ⟨x,y,z,he⟩ := hn
  have hf0 := vanish n 23 14 (-3) 5 (by decide) (by decide)
    (fun x y z => 7*x-z) (simultaneous23 n ht hp miss) x y z he
  have hbad := (small x y z (by rw [he]; exact miss)).2.1
  omega

/-- At 5, two of the three surviving planes force one of these two. -/
lemma left5 (x y z : ℤ) (hp : Q₂ x y z % 5 ∈ ({2, 3} : Finset ℤ))
    (miss : Q₂ x y z ∉ Rep Q₁) : 5 ∣ (x+y+z) ∨ 5 ∣ (x+3*y) := by
  have table5 : ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5,
      ∀ z ∈ Finset.Ico (0 : ℤ) 5, Q₂ x y z % 5 ∈ ({2, 3} : Finset ℤ) →
      5 ∣ (y+z) ∨ 5 ∣ (y+4*z) ∨ 5 ∣ (x+z) ∨ (5 ∣ (x+y+z) ∨ 5 ∣ (x+3*y)) := by decide +kernel
  have h₂ := (small x y z miss).1
  have hr (k : ℤ) : k%5 ∈ Finset.Ico (0 : ℤ) 5 := by rw [Finset.mem_Ico]; omega
  have hs := table5 _ (hr x) _ (hr y) _ (hr z) (by rw [congrB]; exact hp)
  clear hp hr
  rcases hs with h | h | h | h
  · exfalso
    apply miss
    have hL : 5 ∣ (y+z) := by omega
    clear h
    exact transfer x y z 5 (5*x+y+z) (5*y+5*z) (2*y-3*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 5 ∣ (y+4*z) := by omega
    clear h
    exact transfer x y z 5 (y-6*z) (5*x+3*y+2*z) (-4*y-z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    have hL : 5 ∣ (x+z) := by omega
    clear h
    exact transfer x y z 10 (7*x-5*y+2*z) (6*x+10*y-4*z) (-3*x-5*y-8*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · omega

/- No condition at three. The 5 and 17 congruences cross in six
integral transfers with denominators 85 or 170. -/
set_option maxHeartbeats 2400000 in
theorem transfer85 (n : ℤ) (h5 : n % 5 ∈ ({2, 3} : Finset ℤ))
    (h17 : n % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) (hn : n ∈ Rep Q₂) : n ∈ Rep Q₁ := by
  obtain ⟨x,y,z,rfl⟩ := hn
  by_contra miss
  have h₂ := (small x y z miss).1
  have h₅ := left5 x y z h5 miss
  have h₁₇ : 17 ∣ (x+4*y+z) ∨ 17 ∣ (x+10*y+10*z) ∨ (17 ∣ (x+y+3*z) ∧ 17 ∣ (x+12*y)) := by
    have hn : ¬ 17 ∣ Q₂ x y z := by
      intro hd
      rw [Int.emod_eq_zero_of_dvd hd] at h17
      exact (by decide : (0 : ℤ) ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) h17
    rcases left17 x y z (Or.inl h17) miss with h | h | ⟨_,h⟩
    · exact Or.inl h.1
    · exact (hn h.1).elim
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (hn h).elim
  apply miss
  clear h5 h17
  rcases h₅ with f | f <;> rcases h₁₇ with g | g | ⟨g,h⟩
  · exact transfer x y z 85 (-42*x+53*y-42*z) (65*x+90*y+65*z) (-29*x-14*y+56*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 170 (171*x+61*y-24*z) (-62*x-42*y-212*z) (-9*x+131*y+46*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 85 (81*x+71*y+51*z) (-41*x+69*y+34*z) (2*x+7*y-68*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 85 (64*x+52*y-55*z) (27*x-79*y+10*z) (19*x+42*y+70*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 85 (61*x-2*y-70*z) (-45*x-110*y-25*z) (-38*x+11*y-40*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 170 (101*x+203*y-20*z) (-6*x+62*y+220*z) (77*x-59*y+10*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)


/-- Recover the small local restrictions of the second reduction
using congruences modulo 9 after the parity argument. -/
lemma atNine (x y z : ℤ) (miss : Q₂ x y z ∉ Rep Q₁) :
    Q₂ x y z % 3 = 1 ∨ (3 ∣ Q₂ x y z ∧ ¬ 9 ∣ Q₂ x y z) := by
  have tab : ∀ x ∈ Finset.Ico (0 : ℤ) 9, ∀ y ∈ Finset.Ico (0 : ℤ) 9,
      ∀ z ∈ Finset.Ico (0 : ℤ) 9, 3 ∣ z ∨ 3 ∣ x-y ∨
      9 ∣ 8*x+z ∨ 9 ∣ 4*x+7*y ∨ 9 ∣ x+3*y+8*z ∨ 9 ∣ 2*x+3*y+7*z ∨
      (Q₂ x y z % 3 = 1 ∨ (3 ∣ Q₂ x y z ∧ ¬ 9 ∣ Q₂ x y z)) := by decide +kernel
  have hr (k : ℤ) : k%9 ∈ Finset.Ico (0 : ℤ) 9 := by rw [Finset.mem_Ico]; omega
  obtain ⟨h₂,_,hz,hd⟩ := small x y z miss
  rcases tab _ (hr x) _ (hr y) _ (hr z) with h|h|h|h|h|h|h
  · omega
  · omega
  · exfalso
    apply miss
    exact transfer x y z 9 (3*x-9*y-3*z) (8*x+9*y+z) (-2*x-7*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 9 (4*x-2*y+9*z) (3*x-6*y-9*z) (4*x+7*y) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 9 (3*x-9*y-3*z) (x+3*y-10*z) (5*x+6*y+4*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exfalso
    apply miss
    exact transfer x y z 18 (3*x+9*y+24*z) (-14*x+6*y-4*z) (-7*x-15*y-2*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have he := congrB x y z 9
    omega

/-- At the ramified prime the conic is a pair of lines. -/
lemma atTwentyNine (x y z : ℤ) (miss : Q₂ x y z ∉ Rep Q₁) : ¬ 29 ∣ Q₂ x y z := by
  intro h
  have he : 3 * ((x+16*y+7*z) * (x+14*y+3*z)) =
      Q₂ x y z + 29*(3*x*y+x*z+23*y^2+2*z^2+15*y*z) := by unfold Q₂; ring
  have hd : (29:ℤ) ∣ 3 * ((x+16*y+7*z) * (x+14*y+3*z)) := by
    rw [he]
    exact dvd_add h (dvd_mul_right _ _)
  have hp : Prime (29:ℤ) := by norm_num
  have hv := (hp.dvd_or_dvd hd).resolve_left (by decide)
  apply miss
  rcases hp.dvd_or_dvd hv with h₁ | h₂
  · exact transfer x y z 29 (30*x+16*y+7*z) (-5*x-22*y+23*z) (-3*x-19*y-21*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact transfer x y z 29 (30*x+14*y+3*z) (-4*x-27*y+17*z) (-3*x+16*y+20*z) (by decide)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- Pairing the complementary branches at 3 also rules out the
simultaneous zero residues for (7,17) and (7,23). -/
theorem transferMixed (n : ℤ) (ht : 3 ∣ n) (h7 : 7 ∣ n)
    (h : 17 ∣ n ∨ 23 ∣ n) (hn : n ∈ Rep Q₂) : n ∈ Rep Q₁ := by
  obtain ⟨x,y,z,rfl⟩ := hn
  by_contra miss
  rcases three x y z ht miss with ha|hb
  · rcases h with h17|h23
    · exact zero17 x y z ht h17 miss ha
    · exact zero23 x y z ht h23 miss ha
  · exact zero7 x y z ht h7 miss hb

lemma basic (x y z : ℤ) (miss : Q₂ x y z ∉ Rep Q₁) :
    0 < Q₂ x y z ∧ Odd (Q₂ x y z) := by
  obtain ⟨h₁,h₂,_,_⟩ := small x y z miss
  have tab : ∀ a ∈ Finset.Ico (0 : ℤ) 2, ∀ b ∈ Finset.Ico (0 : ℤ) 2,
      ∀ c ∈ Finset.Ico (0 : ℤ) 2, 2 ∣ a+b → ¬ 2 ∣ a+c → Q₂ a b c % 2 = 1 := by
    decide +kernel
  have hr (k : ℤ) : k%2 ∈ Finset.Ico (0 : ℤ) 2 := by rw [Finset.mem_Ico]; omega
  have h := tab _ (hr x) _ (hr y) _ (hr z) (by omega) (by omega)
  rw [congrB] at h
  have hn : 0 ≤ Q₂ x y z := by
    unfold Q₂
    nlinarith [sq_nonneg (x+y), sq_nonneg (x+z), sq_nonneg (y+z),
      sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact ⟨by omega, (Q₂ x y z)/2, by omega⟩

/-- An odd value congruent to one modulo three. Only values minimal
under division by squares among those represented by Q₂ are needed. -/
def H1 : Prop :=
  ∀ n : ℤ, 0 < n → Odd n → n % 3 = 1 → ¬ 29 ∣ n →
    (n % 5 ∉ ({2, 3} : Finset ℤ) ∨
     n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂) →
    n ∈ Rep Q₂ → n ∈ Rep Q₁

/-- Exact 3-adic valuation one. The remaining values are simultaneous
squares, possibly zero, at 7, 17 and 23, subject to the mixed exclusions. -/
def H2 : Prop :=
  ∀ n : ℤ, 0 < n → Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ 29 ∣ n →
    n % 7 ∉ ({3, 5, 6} : Finset ℤ) →
    n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
    n % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
    (7 ∣ n → ¬ (17 ∣ n ∨ 23 ∣ n)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂) →
    n ∈ Rep Q₂ → n ∈ Rep Q₁

/-- Descend on the value whenever any smaller represented value
differs from it by a square factor, irrespective of the given vector. -/
lemma descend (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∀ n : ℤ, n.natAbs < N → n ∈ Rep Q₂ → n ∈ Rep Q₁ := by
  induction N with
  | zero => intro n h; omega
  | succ N ih =>
    intro n hN hn
    by_contra miss
    obtain ⟨x,y,z,he⟩ := hn
    have hx : Q₂ x y z ∉ Rep Q₁ := by rw [he]; exact miss
    have hb := basic x y z hx
    have h9 := atNine x y z hx
    have h29 := atTwentyNine x y z hx
    rw [he] at hb h9 h29
    obtain ⟨pos,odd⟩ := hb
    have current : n ∈ Rep Q₂ := ⟨x,y,z,he⟩
    have minimal : ∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂ := by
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
      unfold Q₁
      ring
    apply miss
    rcases h9 with h | ⟨h,h'⟩
    · refine h₁ n pos odd h h29 ?_ minimal current
      by_cases h5 : n % 5 ∈ ({2, 3} : Finset ℤ)
      · exact Or.inr (fun h17 => miss (transfer85 n h5 h17 current))
      · exact Or.inl h5
    · exact h₂ n pos odd h h' h29
        (fun hs => miss (transfer7 n h hs current))
        (fun hs => miss (transfer17 n h hs current))
        (fun hs => miss (transfer23 n h hs current))
        (fun h7 hm => miss (transferMixed n h h7 hm current)) minimal current

theorem main : H1 → H2 → OMA.R_mo_152889_R1.H1 := by
  intro h₁ h₂ x y z _ _ _
  exact descend h₁ h₂ ((Q₂ x y z).natAbs + 1) _ (Nat.lt_succ_self _) ⟨x,y,z,rfl⟩

end OMA.R_mo_152889_R1_H1_R1
