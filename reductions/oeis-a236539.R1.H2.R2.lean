import OMAReductions.R_oeis_a236539_R1
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination

/-!
Exclude index gap six in the equal-longer-sides branch of A236539.
Formalizes Hurlburt–Kettlestrings, Further Nonexistence of Fibonacci Triangles, Theorem 5.2.
https://www.phfactor.net/hurlburt/FibTriangle.pdf
-/


private theorem fibModThree (n : ℕ) :
    (Nat.fib n : ZMod 3) = 0 ↔ 4 ∣ n := by
  rw [ZMod.natCast_eq_zero_iff]
  change Nat.fib 4 ∣ Nat.fib n ↔ _
  constructor
  · intro hn
    have hg : Nat.fib (Nat.gcd 4 n) = 3 := by
      rw [Nat.fib_gcd, Nat.gcd_eq_left_iff_dvd.mpr hn]
      decide
    have hle : Nat.gcd 4 n ≤ 4 := Nat.gcd_le_left n (by decide)
    have hsmall : ∀ t : Fin 5, Nat.fib t.val = 3 → t.val = 4 := by decide
    have h4 : Nat.gcd 4 n = 4 := hsmall ⟨_, by omega⟩ hg
    exact Nat.gcd_eq_left_iff_dvd.mp h4
  · exact fun h => Nat.fib_dvd 4 n h

/-- If the repeated Fibonacci index is divisible by four but the base index is not,
the Heron identity for an integral area is impossible. -/
private theorem fibTriangle_modThree (i j A : ℕ) (hi : ¬ 4 ∣ i) (hj : 4 ∣ j) :
    16 * (A : ℤ)^2 ≠ (Nat.fib i : ℤ)^2 *
      (4 * (Nat.fib j : ℤ)^2 - (Nat.fib i : ℤ)^2) := by
  intro h
  have hc := congrArg (Int.castRingHom (ZMod 3)) h
  simp only [Int.coe_castRingHom] at hc
  push_cast at hc
  change (16 : ZMod 3) * (A : ZMod 3)^2 = (Nat.fib i : ZMod 3)^2 *
      (4 * (Nat.fib j : ZMod 3)^2 - (Nat.fib i : ZMod 3)^2) at hc
  rw [(fibModThree j).2 hj] at hc
  have hne : (Nat.fib i : ZMod 3) ≠ 0 := fun hzero => hi ((fibModThree i).1 hzero)
  have hfinite (x y : ZMod 3) (hx : x ≠ 0) :
      16 * y^2 ≠ x^2 * (4 * 0^2 - x^2) := by
    have vals (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = 2 := by
      exact (show ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 by decide) u
    rcases vals x with rfl | rfl | rfl
    · exact False.elim (hx rfl)
    all_goals rcases vals y with rfl | rfl | rfl <;> decide
  exact hfinite _ _ hne hc

private theorem fibTriangle_gapSix_odd (k A : ℕ) :
    16 * (A : ℤ)^2 ≠ (Nat.fib (12*k+6) : ℤ)^2 *
      (4 * (Nat.fib (12*k+12) : ℤ)^2 - (Nat.fib (12*k+6) : ℤ)^2) :=
  fibTriangle_modThree _ _ _ (by omega) (by omega)


private theorem square_mod4 (z : ℤ) : z^2 % 4 = z % 2 := by
  let k := z / 2
  let e := z % 2
  have he : e = 0 ∨ e = 1 := by dsimp [e]; omega
  have hz : z = 2*k + e := by dsimp [k,e]; omega
  have he' : e^2 = e := by rcases he with h | h <;> rw [h] <;> decide
  have hsq : z^2 = 4*(k^2+k*e)+e := calc
    z^2 = (2*k+e)^2 := by rw [← hz]
    _ = 4*(k^2+k*e)+e^2 := by ring
    _ = 4*(k^2+k*e)+e := by rw [he']
  rw [hsq]
  change (4*(k^2+k*e)+e) % 4 = e
  omega

private theorem odd_base_impossible (x y z : ℤ) (hx : x%2 = 1) :
    z^2 ≠ x^2 * (4*y^2-x^2) := by
  intro h
  have hx2 := square_mod4 x
  have hx4 := square_mod4 (x^2)
  have hz := square_mod4 z
  have hh : z^2 = 4*(x^2*y^2) - (x^2)^2 := by rw [h]; ring
  omega

private theorem fibSix (n : ℕ) : Nat.fib (n+6) = 5*Nat.fib n + 8*Nat.fib (n+1) := by
  simpa only [show Nat.fib 5 = 5 by decide, show Nat.fib (5+1) = 8 by decide, mul_comm]
    using Nat.fib_add n 5

private theorem fib_mod4_reduce (n : ℕ) : Nat.fib n % 4 = Nat.fib (n%6) %4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<6
    · rw [Nat.mod_eq_of_lt hn]
    · have hlt : n-6<n := by omega
      have hsum : n-6+6=n := by omega
      have hrem : (n-6)%6=n%6 := by omega
      have h := fibSix (n-6)
      rw [hsum] at h
      have hh := ih (n-6) hlt
      rw [hrem] at hh
      omega

private theorem gapSix_index (n A : ℕ)
    (h : 16*(A:ℤ)^2 = (Nat.fib n : ℤ)^2 *
      (4*(Nat.fib (n+6) : ℤ)^2-(Nat.fib n : ℤ)^2)) : 12 ∣ n := by
  let a : ℤ := Nat.fib n
  let b : ℤ := Nat.fib (n+6)
  change 16*(A:ℤ)^2 = a^2*(4*b^2-a^2) at h
  have hae : a%2 = 0 := by
    by_contra hn
    have ho : a%2 = 1 := by omega
    apply odd_base_impossible a b (4*A) ho
    exact (by ring : (4*(A:ℤ))^2 = 16*(A:ℤ)^2).trans h
  have ha4 := fib_mod4_reduce n
  have hb4 := fib_mod4_reduce (n+6)
  have hr : (n+6)%6 = n%6 := by omega
  rw [hr] at hb4
  have ca : a %4 = (Nat.fib (n%6) % 4 : ℕ) := by
    dsimp [a]
    exact_mod_cast ha4
  have cb : b %4 = (Nat.fib (n%6) % 4 : ℕ) := by
    dsimp [b]
    exact_mod_cast hb4
  have htab : ∀ t : Fin 6, Nat.fib t.val %4 = 0 ∨ Nat.fib t.val %4 = 2 →
      t.val = 0 ∨ t.val = 3 := by decide
  have ht := htab ⟨n%6, by omega⟩ (by
    change Nat.fib (n%6) %4 = 0 ∨ Nat.fib (n%6) %4 = 2
    omega)
  change n%6 = 0 ∨ n%6 = 3 at ht
  rcases ht with ht | ht
  · by_contra hn
    have hform : n = 12*(n/12)+6 := by omega
    have hn6 : n+6 = 12*(n/12)+12 := by omega
    exact fibTriangle_gapSix_odd (n/12) A (by
      dsimp [a,b] at h
      rwa [← hform, ← hn6])
  · rw [ht, show Nat.fib 3 % 4 = 2 by decide] at ca cb
    let x := a/2
    let y := b/2
    have hax : a = 2*x := by dsimp [x]; omega
    have hby : b = 2*y := by dsimp [y]; omega
    have hx : x%2 = 1 := by dsimp [x]; omega
    apply False.elim
    apply odd_base_impossible x y A hx
    rw [hax,hby] at h
    have hmul : (2*x)^2 * (4*(2*y)^2-(2*x)^2) =
        16*(x^2*(4*y^2-x^2)) := by ring
    rw [hmul] at h
    omega

/-- In the exact natural-number Heron equation used by A236539,
a gap-six example with positive base would have base index divisible by 12. -/
private theorem fibTriangle_gapSix_need_twelve (n A : ℕ)
    (h : 16*A^2 = (Nat.fib n + Nat.fib (n+6) + Nat.fib (n+6)) *
        (Nat.fib n + Nat.fib (n+6) - Nat.fib (n+6)) *
        (Nat.fib n + Nat.fib (n+6) - Nat.fib (n+6)) *
        (Nat.fib (n+6) + Nat.fib (n+6) - Nat.fib n)) : 12 ∣ n := by
  have hab : Nat.fib n ≤ Nat.fib (n+6) := Nat.fib_mono (by omega)
  have hab' : Nat.fib n ≤ Nat.fib (n+6)+Nat.fib (n+6) := by omega
  simp only [Nat.add_sub_cancel] at h
  zify [hab'] at h
  apply gapSix_index n A
  calc
    _ = _ := h
    _ = _ := by ring


private theorem fib_cassini_int (n : ℕ) :
    (Nat.fib (n+1) : ℤ)^2 - (Nat.fib n : ℤ)*(Nat.fib (n+2) : ℤ) = (-1 : ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (Nat.fib (n+2) : ℤ)^2 - (Nat.fib (n+1) : ℤ)*(Nat.fib (n+3) : ℤ) = (-1 : ℤ)^(n+1)
    have h₁ : (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n:=n))
    have h₂ : (Nat.fib (n+3) : ℤ) = (Nat.fib (n+1) : ℤ) + (Nat.fib (n+2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n:=n+1))
    conv_rhs => rw [pow_succ, ← ih]
    rw [h₂]
    linear_combination (Nat.fib (n+2) : ℤ) * h₁

private theorem fib_mul_add_one_cast (d t : ℕ) :
    (Nat.fib (d*t+1) : ZMod (Nat.fib d)) = (Nat.fib (d+1) : ZMod (Nat.fib d))^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Nat.fib_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ih, pow_succ]
    have hz : (Nat.fib d : ZMod (Nat.fib d)) = 0 := ZMod.natCast_self _
    rw [hz, mul_zero, zero_add]

/-- At odd multiples of an even index, the neighbouring Fibonacci number is
congruent to the corresponding neighbour of the even index. -/
private theorem fib_odd_mul_neighbour (d t : ℕ) (hd : Even d) (ht : Odd t) :
    (Nat.fib (d*t+1) : ZMod (Nat.fib d)) = (Nat.fib (d+1) : ZMod (Nat.fib d)) := by
  let R := ZMod (Nat.fib d)
  let a : R := Nat.fib (d+1)
  have hc := congrArg (Int.castRingHom R) (fib_cassini_int d)
  simp only [Int.coe_castRingHom] at hc
  push_cast at hc
  change a^2 - (Nat.fib d : R)*(Nat.fib (d+2) : R) = (-1 : R)^d at hc
  rw [ZMod.natCast_self, zero_mul, sub_zero, hd.neg_one_pow] at hc
  rw [fib_mul_add_one_cast]
  change a^t = a
  obtain ⟨k, rfl⟩ := ht
  rw [pow_add, pow_mul, hc, one_pow, one_mul, pow_one]


private theorem lucas_mod5 (n : ℕ) :
    2*(Nat.fib (n+1) : ZMod 5) - (Nat.fib n : ZMod 5) = 2*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2*(Nat.fib (n+2) : ZMod 5)-(Nat.fib (n+1) : ZMod 5) = 2*3^(n+1)
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ, ← mul_assoc, ← ih]
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination ((Nat.fib n : ZMod 5)-(Nat.fib (n+1) : ZMod 5)) * h5

/-- The Lucas factor at a dyadic Fibonacci index reduces to a nonsquare modulo 5. -/
private theorem lucas_dyadic_nonsquare (k : ℕ) (hk : 0 < k) :
    ¬ IsSquare (2*(Nat.fib (2^k+1) : ZMod 5) - (Nat.fib (2^k) : ZMod 5)) := by
  have vals (u : ZMod 5) : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 :=
    (show ∀ v : Fin 5, v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 by decide) u
  rw [lucas_mod5]
  by_cases h : k = 1
  · rw [h]
    rintro ⟨x,hx⟩
    rcases vals x with rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide
  · have hd : 4 ∣ (2:ℕ)^k := by
      exact pow_dvd_pow _ (by omega : 2 ≤ k)
    obtain ⟨m, hm⟩ := hd
    rw [hm, pow_mul, show (3:ZMod 5)^4 = 1 by decide, one_pow, mul_one]
    rintro ⟨x,hx⟩
    rcases vals x with rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide


private theorem fib_gapSix_normalize (n : ℕ) (hn : 12 ∣ n) :
    16 ∣ Nat.fib n ∧ 8 ∣ Nat.fib (n+6) ∧
      (Nat.fib n/8).Coprime (Nat.fib (n+6)/8) := by
  have hn6 : 6 ∣ n := dvd_trans (by decide : 6 ∣ 12) hn
  have ha16 : 16 ∣ Nat.fib n := dvd_trans (by decide : 16 ∣ Nat.fib 12)
    (Nat.fib_dvd 12 n hn)
  have ha8 : 8 ∣ Nat.fib n := dvd_trans (by decide : 8 ∣ 16) ha16
  have hb8 : 8 ∣ Nat.fib (n+6) :=
    Nat.fib_dvd 6 (n+6) (dvd_add hn6 (dvd_refl 6))
  have hg : (Nat.fib n).gcd (Nat.fib (n+6)) = 8 := by
    rw [← Nat.fib_gcd, Nat.add_comm n 6, Nat.gcd_add_self_right, Nat.gcd_eq_right_iff_dvd.mpr hn6]
    decide
  refine ⟨ha16, hb8, ?_⟩
  have ha := Nat.mul_div_cancel' ha8
  have hb := Nat.mul_div_cancel' hb8
  have hg' := Nat.gcd_mul_left 8 (Nat.fib n/8) (Nat.fib (n+6)/8)
  rw [ha,hb,hg] at hg'
  change (Nat.fib n/8).gcd (Nat.fib (n+6)/8) = 1
  omega


private theorem fib_mod32_reduce (n : ℕ) : Nat.fib n % 32 = Nat.fib (n%48) %32 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<48
    · rw [Nat.mod_eq_of_lt hn]
    · have hlt : n-48<n := by omega
      have hsum : n-48+47+1=n := by omega
      have hrem : (n-48)%48=n%48 := by omega
      have h := Nat.fib_add (n-48) 47
      rw [hsum, show Nat.fib 47 = 2971215073 by decide,
        show Nat.fib (47+1) = 4807526976 by decide] at h
      have hh := ih (n-48) hlt
      rw [hrem] at hh
      omega

private theorem hyp_not_three_mod4 {x y z : ℕ} (h : x^2+z^2=y^2)
    (hc : Nat.Coprime x y) : (y:ℤ)%4 ≠ 3 := by
  have hc' : Nat.Coprime x z := by
    by_contra hn
    obtain ⟨p,hp,hpx,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpy2 : p ∣ y^2 := h ▸ dvd_add (dvd_pow hpx (by decide)) (dvd_pow hpz (by decide))
    exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpx)) (hp.dvd_of_dvd_pow hpy2)
  have he : (x:ℤ)^2+(z:ℤ)^2=(y:ℤ)^2 := by exact_mod_cast h
  have ht : PythagoreanTriple (x:ℤ) (z:ℤ) (y:ℤ) := by
    simpa [PythagoreanTriple, pow_two] using he
  have hci : Int.gcd (x:ℤ) (z:ℤ) = 1 := by exact_mod_cast hc'
  obtain ⟨m,n,_,hp,_,_⟩ := PythagoreanTriple.coprime_classification.mp ⟨ht,hci⟩
  have hnn : 0 ≤ m^2+n^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : (y:ℤ) = m^2+n^2 := by
    rcases hp with h|h
    · exact h
    · omega
  have hm := square_mod4 m
  have hn := square_mod4 n
  omega

private theorem gapSix_square_factor (n A : ℕ) (hn : 0 < n) (h12 : 12 ∣ n)
    (h : 16*(A:ℤ)^2 = (Nat.fib n : ℤ)^2 *
      (4*(Nat.fib (n+6) : ℤ)^2-(Nat.fib n : ℤ)^2)) :
    IsSquare (Nat.fib (n+6)/8 + Nat.fib n/16) := by
  let x := Nat.fib n/16
  let y := Nat.fib (n+6)/8
  obtain ⟨ha,hb,hc⟩ := fib_gapSix_normalize n h12
  have hx : 16*x = Nat.fib n := Nat.mul_div_cancel' ha
  have hy : 8*y = Nat.fib (n+6) := Nat.mul_div_cancel' hb
  have hcx : Nat.Coprime (2*x) y := by
    have he : Nat.fib n/8 = 2*x := by rw [← hx]; omega
    simpa only [he,y] using hc
  have hxy : x ≤ y := by
    have hm : Nat.fib n ≤ Nat.fib (n+6) := Nat.fib_mono (by omega)
    omega
  have hxpos : 0 < x := by have hf := Nat.fib_pos.mpr hn; omega
  have hic : (16:ℤ) * (x:ℤ) = (Nat.fib n:ℤ) := by exact_mod_cast hx
  have hjc : (8:ℤ) * (y:ℤ) = (Nat.fib (n+6):ℤ) := by exact_mod_cast hy
  rw [← hic, ← hjc] at h
  have hnat : A^2 = (64*x)^2*((y+x)*(y-x)) := by
    have he : (16:ℤ) * ((A:ℤ)^2 - (64*(x:ℤ))^2*
      (((y:ℤ)+(x:ℤ))*((y:ℤ)-(x:ℤ)))) = 0 := by linear_combination h
    have hev : (A:ℤ)^2 = (64*(x:ℤ))^2*
      (((y:ℤ)+(x:ℤ))*((y:ℤ)-(x:ℤ))) :=
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by decide))
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hxy]
    exact hev
  have hd : (64*x)^2 ∣ A^2 := ⟨_,hnat⟩
  have hd' : 64*x ∣ A := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hd
  obtain ⟨z,hz⟩ := hd'
  rw [hz,mul_pow] at hnat
  have hprod : z^2 = (y+x)*(y-x) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0<(64*x)^2) hnat
  have htr : x^2+z^2=y^2 := by
    zify [hxy] at hprod ⊢
    linear_combination hprod
  have h24 : 24 ∣ n := by
    by_contra hn24
    have hm : n%24=12 := by omega
    have hh := fib_mod32_reduce (n+6)
    have hres : (n+6)%48=18 ∨ (n+6)%48=42 := by omega
    rcases hres with hr | hr
    all_goals
      rw [hr] at hh
      norm_num [show Nat.fib 18 % 32=24 by decide, show Nat.fib 42 % 32=24 by decide] at hh
      apply hyp_not_three_mod4 htr (hcx.of_dvd_left (dvd_mul_left x 2))
      omega
  have h32 : 32 ∣ Nat.fib n := dvd_trans (by decide : 32 ∣ Nat.fib 24) (Nat.fib_dvd 24 n h24)
  have hxe : x%2=0 := by omega
  have hy2 := Nat.prime_two.coprime_iff_not_dvd.mp (hcx.of_dvd_left (dvd_mul_right 2 x))
  have hyo : y%2=1 := by omega
  have hc2 : Nat.Coprime 2 (y-x) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcx' : Nat.Coprime x (y-x) := (Nat.coprime_sub_self_right hxy).mpr
    (hcx.of_dvd_left (dvd_mul_left x 2))
  have hc3 : Nat.Coprime (y+x) (y-x) := by
    have hdif : y+x-(y-x)=2*x := by omega
    apply Nat.Coprime.symm
    apply (Nat.coprime_sub_self_right (by omega : y-x ≤ y+x)).mp
    rw [hdif]
    exact (hc2.mul_left hcx').symm
  have hu : IsUnit (gcd (y+x) (y-x)) :=
    (Nat.coprime_iff_isRelPrime.mp hc3) (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow hu hprod.symm
  exact ⟨w,by simpa [pow_two] using hw⟩


private theorem fib_dyadic_odd (k : ℕ) : Odd (Nat.fib (2^k)) := by
  have hn3 : ¬ 3 ∣ (2:ℕ)^k := by
    intro hd
    exact (by decide : ¬ 3 ∣ (2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  have he : Nat.fib (2^k) % 4 = Nat.fib ((2^k)%6) %4 := fib_mod4_reduce _
  have ht : ∀ t : Fin 6, t.val %3 ≠ 0 → Nat.fib t.val %4 %2=1 := by decide
  have hr : ((2:ℕ)^k%6)%3 ≠ 0 := by omega
  have hh := ht ⟨(2^k)%6, by omega⟩ hr
  change Nat.fib ((2^k)%6)%4%2=1 at hh
  apply Nat.odd_iff.mpr
  omega

private theorem jacobi_dyadic (k : ℕ) (hk : 0 < k) :
    jacobiSym (Nat.fib (2^(k+1)+1) : ℤ) (Nat.fib (2^(k+1))) = -1 := by
  let s := 2^k-1
  have hsp : 0 < (2:ℕ)^k := by positivity
  have hs : s+1=2^k := by dsimp [s]; omega
  have hs2 : 2*s+2=2^(k+1) := by rw [pow_succ]; omega
  let u := Nat.fib (s+1)
  let v := Nat.fib s
  let w := u+2*v
  have heprod : Nat.fib (2^(k+1)) = u*w := by
    rw [← hs2,Nat.fib_two_mul_add_two]
    dsimp [u,v,w]
    ring
  have hen : Nat.fib (2^(k+1)+1) = u^2+v^2+u*w := by
    rw [← hs2,show 2*s+2+1=2*s+1+2 by omega,Nat.fib_add_two,
      Nat.fib_two_mul_add_one,show 2*s+1+1=2*s+2 by omega, Nat.fib_two_mul_add_two]
    dsimp [u,v,w]
    ring
  have hcu : Nat.Coprime v u := Nat.fib_coprime_fib_succ s
  have hcw : Nat.Coprime v w := (Nat.coprime_add_mul_right_right v u 2).mpr hcu
  have hu : 0 < u := Nat.fib_pos.mpr (by omega)
  have hw : 0 < w := by dsimp [w]; omega
  have huo : Odd u := by dsimp [u]; rw [hs]; exact fib_dyadic_odd k
  have hwo : Odd w := Nat.odd_iff.mpr (by have ho := Nat.odd_iff.mp huo; dsimp [w]; omega)
  have hciu : Int.gcd (v:ℤ) u = 1 := by exact_mod_cast hcu
  have hciw : Int.gcd (v:ℤ) w = 1 := by exact_mod_cast hcw
  rw [heprod, hen, jacobiSym.mul_right' _ hu.ne' hw.ne']
  push_cast
  let p : ℤ := (u:ℤ)^2+(v:ℤ)^2+(u:ℤ)*(w:ℤ)
  change jacobiSym p u * jacobiSym p w = -1
  have hju : jacobiSym p u = jacobiSym ((v:ℤ)^2) u := by
    apply jacobiSym.mod_left'
    apply Int.modEq_of_dvd
    refine ⟨-((u:ℤ)+(w:ℤ)),?_⟩
    dsimp [p]
    ring
  have hjw : jacobiSym p w = jacobiSym (5*(v:ℤ)^2) w := by
    apply jacobiSym.mod_left'
    apply Int.modEq_of_dvd
    refine ⟨2*(v:ℤ)-2*(u:ℤ),?_⟩
    dsimp [p,w]
    ring
  rw [hju,jacobiSym.sq_one' hciu,hjw,jacobiSym.mul_left,jacobiSym.sq_one' hciw,
    one_mul,mul_one]
  change jacobiSym ((5:ℕ):ℤ) w = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide : (5:ℕ)%4=1) hwo]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  push_cast
  have hh : (w:ZMod 5) = 2*(Nat.fib (2^k+1):ZMod 5)-(Nat.fib (2^k):ZMod 5) := by
    rw [← hs, Nat.fib_add_two (n:=s)]
    dsimp [w,u,v]
    push_cast
    ring
  rw [hh]
  exact lucas_dyadic_nonsquare k hk


private theorem gapSix_no_integral_area_int (n A : ℕ) (hn : 0 < n) :
    16*(A:ℤ)^2 ≠ (Nat.fib n : ℤ)^2 *
      (4*(Nat.fib (n+6) : ℤ)^2-(Nat.fib n : ℤ)^2) := by
  intro h
  have h12 := gapSix_index n A h
  have hsq := gapSix_square_factor n A hn h12 h
  obtain ⟨l,t,hto,hn'⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have ht1 := Nat.odd_iff.mp hto
  have hl : 2 ≤ l := by
    by_contra hl'
    have hcases : l=0 ∨ l=1 := by omega
    rcases hcases with hc|hc <;> rw [hc] at hn' <;> norm_num at hn' <;> omega
  let d := (2:ℕ)^l
  let x := Nat.fib n/16
  let y := Nat.fib (n+6)/8
  have hnd : n = d*t := hn'
  have hde : Even d := even_iff_two_dvd.mpr (by
    dsimp [d]
    exact dvd_pow (dvd_refl 2) (by omega))
  obtain ⟨h16,h8,_⟩ := fib_gapSix_normalize n h12
  have hx : 16*x = Nat.fib n := Nat.mul_div_cancel' h16
  have hy : 8*y = Nat.fib (n+6) := Nat.mul_div_cancel' h8
  have hfd : Nat.fib d ∣ Nat.fib n := Nat.fib_dvd d n ⟨t,hnd⟩
  have hfo := fib_dyadic_odd l
  have hcop : Nat.Coprime (Nat.fib d) 16 := by
    have hc : Nat.Coprime (Nat.fib d) 2 := Nat.Coprime.symm
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hh => (Nat.not_even_iff_odd.mpr hfo) (even_iff_two_dvd.mpr hh)))
    change Nat.Coprime (Nat.fib d) (2^4)
    exact hc.pow_right _
  rw [← hx] at hfd
  have hdx : Nat.fib d ∣ x := hcop.dvd_of_dvd_mul_left hfd
  have heq : y+x = Nat.fib (n+1)+11*x := by
    have hf := fibSix n
    omega
  have hmod : ((y+x : ℕ):ZMod (Nat.fib d)) = (Nat.fib (d+1):ZMod (Nat.fib d)) := by
    rw [heq,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hdx,mul_zero,add_zero,hnd]
    exact fib_odd_mul_neighbour d t hde hto
  have hj : jacobiSym (Nat.fib (d+1):ℤ) (Nat.fib d) = -1 := by
    cases l with
    | zero => omega
    | succ k => exact jacobi_dyadic k (by omega)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  rw [Int.cast_natCast, ← hmod]
  obtain ⟨z,hz⟩ := hsq
  change y+x=z*z at hz
  exact ⟨(z : ZMod (Nat.fib d)), (congrArg (fun q : ℕ => (q : ZMod (Nat.fib d))) hz).trans (Nat.cast_mul z z)⟩

/-- Hurlburt–Kettlestrings, Theorem 5.2, in the exact natural-number Heron form
used by Left to Solve A236539. The base is Fibonacci index n and both longer
sides have Fibonacci index n+6. This theorem does not claim general uniqueness. -/
private theorem fibTriangle_gapSix_no_integral_area (n A : ℕ) (hn : 0 < n) :
    16*A^2 ≠ (Nat.fib n + Nat.fib (n+6) + Nat.fib (n+6)) *
        (Nat.fib n + Nat.fib (n+6) - Nat.fib (n+6)) *
        (Nat.fib n + Nat.fib (n+6) - Nat.fib (n+6)) *
        (Nat.fib (n+6) + Nat.fib (n+6) - Nat.fib n) := by
  intro h
  have hab : Nat.fib n ≤ Nat.fib (n+6) := Nat.fib_mono (by omega)
  have hab' : Nat.fib n ≤ Nat.fib (n+6)+Nat.fib (n+6) := by omega
  simp only [Nat.add_sub_cancel] at h
  zify [hab'] at h
  apply gapSix_no_integral_area_int n A hn
  calc
    _ = _ := h
    _ = _ := by ring

namespace OMA.R_oeis_a236539_R1_H2_R2

def H1 : Prop :=
  ∀ i j A : ℕ, j < i+6 → 0 < Nat.fib i → Nat.fib i < Nat.fib j → 0 < A →
    (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
    16*A^2 ≠ (Nat.fib i+Nat.fib j+Nat.fib j) * (Nat.fib i+Nat.fib j-Nat.fib j) *
      (Nat.fib i+Nat.fib j-Nat.fib j) * (Nat.fib j+Nat.fib j-Nat.fib i)

def H2 : Prop :=
  ∀ i j A : ℕ, i+6 < j → 0 < Nat.fib i → Nat.fib i < Nat.fib j → 0 < A →
    (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
    16*A^2 ≠ (Nat.fib i+Nat.fib j+Nat.fib j) * (Nat.fib i+Nat.fib j-Nat.fib j) *
      (Nat.fib i+Nat.fib j-Nat.fib j) * (Nat.fib j+Nat.fib j-Nat.fib i)

theorem main : H1 → H2 → OMA.R_oeis_a236539_R1.H2 := by
  intro shortGap longGap i j A hi hij hA hh
  rcases lt_trichotomy j (i+6) with hsmall | rfl | hlarge
  · exact shortGap i j A hsmall hi hij hA hh
  · exact fibTriangle_gapSix_no_integral_area i A (Nat.fib_pos.mp hi)
  · exact longGap i j A hlarge hi hij hA hh

end OMA.R_oeis_a236539_R1_H2_R2
