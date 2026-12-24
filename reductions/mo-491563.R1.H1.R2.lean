import OMAReductions.R_mo_491563_R1
import Mathlib

-- Credit: @Aranduil

/-!
Digit obstructions for perfect powers among central trinomial coefficients.
We prove the claim through n=2187. Above that bound a prime dividing the product of
two block coefficients exactly once rules out a power whenever the boundary conditions in separated
hold. For example, in base 3 a leading 20 and an arbitrary suffix using 0 and 1
give an obstruction (see ternary and lucas). The cases left are squares and odd
prime powers passing the block tests. The earlier R1 proposal #248622 covered n=2.
The coefficient extraction in `center` is adapted from the proof of mo-491563.R1.H2.
The mod-p Lucas step also occurs in the OMA library, e.g. SunTrinomial.digit_lucas
(oeis-a329107.R1.H1.R2). Here we lift to a first-order digit formula mod p².
-/
namespace OMA.R_mo_491563_R1_H1_R2
open OMA.S_mo_491563 Polynomial Finset
open scoped BigOperators


lemma center (n : ℕ) : ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff n = (centralTrinomial n : ℤ) := by
  unfold centralTrinomial
  have hb : (1 + X + X ^ 2 : ℤ[X]) ^ n =
      ∑ r ∈ range (n+1), C (n.choose r : ℤ) * X ^ (n-r) * (1+X^2)^r := by
    rw [show (1 + X + X ^ 2 : ℤ[X]) = (1 + X ^ 2) + X by ring, add_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [C_eq_natCast]
    ring
  rw [hb, finsetSum_coeff]
  have hterm : ∀ r ∈ range (n+1),
      (C (n.choose r : ℤ) * X ^ (n-r) * (1+X^2)^r).coeff n =
      if 2 ∣ r then ((n.choose r * r.choose (r/2) : ℕ) : ℤ) else 0 := by
    intro r hr
    have := mem_range.mp hr
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
      show n - (n-r) = r by omega,
      show (1+X^2 : ℤ[X])^r = expand ℤ 2 ((X+1)^r) by
        rw [map_pow, map_add, expand_X, map_one, add_comm],
      coeff_expand (by decide : 0 < 2), coeff_X_add_one_pow]
    split <;> simp
  rw [sum_congr rfl hterm, ← sum_filter]
  push_cast
  symm
  refine sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    simp only [mem_filter, mem_range]
    omega
  · intro i _ j _ h; omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    exact ⟨r/2, mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp

lemma degree_bound (n : ℕ) : ((1 + X + X ^ 2 : ℤ[X]) ^ n).natDegree ≤ 2 * n := by
  rw [natDegree_pow, mul_comm 2]
  apply Nat.mul_le_mul_left
  compute_degree!

lemma symmetry (n k : ℕ) (hk : k ≤ 2 * n) :
    ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff (2*n-k) = ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff k := by
  have he : reflect 2 (1 + X + X ^ 2 : ℤ[X]) = (1 + X + X ^ 2 : ℤ[X]) := by
    have h : reflect 2 (1 : ℤ[X]) = X ^ 2 := by
      simp
    have h' : reflect 2 (X : ℤ[X]) = X := by
      simpa [revAt_le (by decide : 1 ≤ 2)] using reflect_monomial (R := ℤ) 2 1
    rw [reflect_add, reflect_add, h, h', reflect_monomial, revAt_le (le_refl 2)]
    norm_num
    ring
  have hpow : reflect (2*n) ((1 + X + X ^ 2 : ℤ[X])^n) = (1 + X + X ^ 2 : ℤ[X])^n := by
    clear hk
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_succ, reflect_mul _ _ (degree_bound n)
        (by simpa using degree_bound 1), he, ih]
  simpa only [coeff_reflect, revAt_le hk] using congrArg (fun f : ℤ[X] => f.coeff k) hpow

lemma frobenius {p : ℕ} (hp : p.Prime) (k : ℕ) :
    C (p : ℤ) ∣ (1 + X + X ^ 2 : ℤ[X])^(p^k) - expand ℤ (p^k) (1 + X + X ^ 2 : ℤ[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have h : Polynomial.map (Int.castRingHom (ZMod p)) ((1 + X + X ^ 2 : ℤ[X])^(p^k) - expand ℤ (p^k) (1 + X + X ^ 2 : ℤ[X])) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, map_X, map_add, expand_X, map_one, map_pow,
      add_pow_expChar_pow _ _ p k, one_pow, ← pow_mul, mul_comm 2, sub_self]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [coeff_map, Int.coe_castRingHom, coeff_zero] using
    congrArg (fun f : (ZMod p)[X] => f.coeff i) h

lemma sparse (p d m : ℕ) (hp : 0 < p) (f g : ℤ[X])
    (h : ∀ j k : ℕ, k*p + j = m*p + d → k ≠ m → g.coeff j = 0) :
    (expand ℤ p f * g).coeff (m*p+d) = f.coeff m * g.coeff d := by
  rw [coeff_mul, sum_eq_single (m*p,d)]
  · rw [coeff_expand_mul hp]
  · rintro ⟨i,j⟩ hij hn
    simp only [HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_expand hp]
    split
    · rename_i hpi
      obtain ⟨k, rfl⟩ := hpi
      rw [h j k (by rw [mul_comm]; exact hij) (by
        rintro rfl
        rw [mul_comm] at hij
        exact hn (Prod.ext (mul_comm p k) (Nat.add_left_cancel hij))), mul_zero]
    · exact zero_mul _
  · simp

lemma single_digit (p r m : ℕ) (hp : 0 < p) (hr : r < p) :
    (expand ℤ p ((1 + X + X ^ 2 : ℤ[X])^m) * (1 + X + X ^ 2 : ℤ[X])^r).coeff (m*p+r) = (centralTrinomial m : ℤ) * centralTrinomial r := by
  rw [← center, ← center, sparse _ _ _ hp]
  intro j k eq ne
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt (degree_bound r)
  rcases ne.lt_or_gt with h|h
  · have := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at this
    omega

lemma double_digit (p r m : ℕ) (hp : 0 < p) (hr : r < p) :
    (expand ℤ p ((1 + X + X ^ 2 : ℤ[X])^m) * (1 + X + X ^ 2 : ℤ[X])^(p+r)).coeff ((m+1)*p+r) =
      (centralTrinomial m : ℤ) * centralTrinomial (p+r) + ((centralTrinomial (m+1) : ℤ) - centralTrinomial m) * ((1 + X + X ^ 2 : ℤ[X])^(p+r)).coeff r := by
  let u := ((1 + X + X ^ 2 : ℤ[X])^(p+r)).coeff r
  let g := (1 + X + X ^ 2 : ℤ[X])^(p+r) - C u * (expand ℤ p (1 + X + X ^ 2 : ℤ[X]) * X ^ r)
  have he (k : ℕ) : g.coeff (k*p+r) =
      ((1 + X + X ^ 2 : ℤ[X])^(p+r)).coeff (k*p+r) - u * ((1 + X + X ^ 2 : ℤ[X])).coeff k := by
    unfold g
    rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega),
      Nat.add_sub_cancel, coeff_expand_mul hp]
  have h0 : g.coeff r = 0 := by
    have e := he 0
    simpa [u] using e
  have h1 : g.coeff (p+r) = (centralTrinomial (p+r) : ℤ) - u := by
    simpa [center, coeff_add, coeff_one, coeff_X, coeff_X_pow] using he 1
  have h2 : g.coeff (2*p+r) = 0 := by
    have hs := symmetry (p+r) r (by omega)
    rw [show 2*(p+r)-r = 2*p+r by omega] at hs
    simpa [hs, u, coeff_add, coeff_one, coeff_X, coeff_X_pow] using he 2
  have hg : (expand ℤ p ((1 + X + X ^ 2 : ℤ[X])^m) * g).coeff (m*p+(p+r)) = (centralTrinomial m : ℤ) * ((centralTrinomial (p+r) : ℤ) - u) := by
    rw [← h1, ← center m, sparse _ _ _ hp]
    intro j k eq ne
    rcases ne.lt_or_gt with h|h
    · by_cases hk : k+1 = m
      · subst m
        rw [Nat.succ_mul] at eq
        rwa [show j = 2*p+r by omega]
      · have := Nat.mul_le_mul_right p (show k+2 ≤ m by omega)
        rw [Nat.add_mul] at this
        have hbig : 2*(p+r) < j := by omega
        have hs : ((1 + X + X ^ 2 : ℤ[X])).natDegree ≤ 2 := by simpa using degree_bound 1
        have hdeg : (expand ℤ p (1 + X + X ^ 2 : ℤ[X])).natDegree ≤ 2*p := by
          rw [natDegree_expand]
          exact Nat.mul_le_mul_right p hs
        unfold g
        rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_bound _) hbig),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero, sub_zero]
    · have h' : k = m + 1 := by
        by_contra ht
        have := Nat.mul_le_mul_right p (show m+2 ≤ k by omega)
        rw [Nat.add_mul] at this
        omega
      subst k
      rw [Nat.succ_mul] at eq
      rwa [show j = r by omega]
  have hx : expand ℤ p ((1 + X + X ^ 2 : ℤ[X])^m) * g = expand ℤ p ((1 + X + X ^ 2 : ℤ[X])^m) * (1 + X + X ^ 2 : ℤ[X])^(p+r) -
      C u * (expand ℤ p ((1 + X + X ^ 2 : ℤ[X])^(m+1)) * X^r) := by
    dsimp [g]
    rw [pow_succ (1 + X + X ^ 2 : ℤ[X]) m, map_mul]
    ring
  rw [hx, coeff_sub, coeff_C_mul, show m*p+(p+r) = (m+1)*p+r by ring,
    coeff_mul_X_pow', if_pos (by omega), Nat.add_sub_cancel, coeff_expand_mul hp, center] at hg
  change _ = _ + _ * u
  linarith

lemma linearize {a b d : ℤ[X]} (hd : d ∣ a - b) (m : ℕ) :
    d^2 ∣ a^(m+1) + C (m : ℤ) * b^(m+1) - C ((m : ℤ)+1) * b^m * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have h := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2)
        (C ((m : ℤ)+1) * b^m)
    convert dvd_add (dvd_mul_of_dvd_left ih a) h using 1
    simp only [map_add, map_one]
    ring

/-- Only a final block of k digits, the prefix and its predecessor are needed for the lift. -/
theorem lift_digit {p : ℕ} (hp : p.Prime) (k m r : ℕ) (hr : r < p^k) :
    (p : ℤ)^2 ∣ (centralTrinomial ((m+1)*p^k+r) : ℤ) + (m : ℤ) * (centralTrinomial (m+1) * (centralTrinomial r : ℤ)) -
    (m+1 : ℤ) * ((centralTrinomial m : ℤ) * centralTrinomial (p^k+r) +
      ((centralTrinomial (m+1) : ℤ) - centralTrinomial m) * ((1 + X + X ^ 2 : ℤ[X])^(p^k+r)).coeff r) := by
  have h := dvd_mul_of_dvd_left (linearize (frobenius hp k) m) ((1 + X + X ^ 2 : ℤ[X])^r)
  rw [← map_pow, C_dvd_iff_dvd_coeff] at h
  have he := h ((m+1)*p^k+r)
  rw [sub_mul, add_mul, ← pow_mul, ← pow_add, mul_comm (p^k) (m+1),
     mul_assoc (C (m : ℤ)), ← map_pow, mul_assoc (C ((m : ℤ)+1) * _),
     ← pow_add, mul_assoc (C ((m : ℤ)+1)), ← map_pow, coeff_sub, coeff_add, center,
     coeff_C_mul, single_digit _ _ _ (pow_pos hp.pos k) hr, coeff_C_mul,
     double_digit _ _ _ (pow_pos hp.pos k) hr] at he
  exact he

theorem lucas {p : ℕ} (hp : p.Prime) (k m r : ℕ) (hr : r < p^k) :
    (p : ℤ) ∣ (centralTrinomial (m*p^k+r) : ℤ) - (centralTrinomial m : ℤ) * centralTrinomial r := by
  have h := dvd_mul_of_dvd_left (dvd_trans (frobenius hp k)
    (sub_dvd_pow_sub_pow ((1 + X + X ^ 2 : ℤ[X])^(p^k)) (expand ℤ (p^k) (1 + X + X ^ 2 : ℤ[X])) m)) ((1 + X + X ^ 2 : ℤ[X])^r)
  rw [C_dvd_iff_dvd_coeff] at h
  have he := h (m*p^k+r)
  rw [sub_mul, ← pow_mul, ← pow_add, mul_comm (p^k) m, ← map_pow, coeff_sub, center,
    single_digit _ _ _ (pow_pos hp.pos k) hr] at he
  exact he


lemma low {p : ℕ} (hp : p.Prime) (k r : ℕ) (hr : r < p^k) :
    (p : ℤ) ∣ ((1 + X + X ^ 2 : ℤ[X])^(p^k+r)).coeff r - (centralTrinomial r : ℤ) := by
  have h := dvd_mul_of_dvd_left (frobenius hp k) ((1 + X + X ^ 2 : ℤ[X])^r)
  rw [C_dvd_iff_dvd_coeff] at h
  have he := h r
  have aux : (expand ℤ (p^k) (1 + X + X ^ 2 : ℤ[X]) * (1 + X + X ^ 2 : ℤ[X])^r).coeff r = (centralTrinomial r : ℤ) := by
    simp [map_add, expand_X, add_mul, coeff_add, coeff_X_pow_mul', hr.not_ge,
      ← pow_mul, show ¬ p^k * 2 ≤ r by omega, center]
  rw [sub_mul, ← pow_add, coeff_sub, aux] at he
  exact he

theorem separated {p : ℕ} (hp : p.Prime) (k a r : ℕ) (hr : r < p^k)
    (hu : p ∣ a * centralTrinomial a) (hv : p ∣ a * centralTrinomial (a-1)) :
    (p : ℤ)^2 ∣ (centralTrinomial (a*p^k+r) : ℤ) - (centralTrinomial a : ℤ) * centralTrinomial r := by
  cases a with
  | zero => simp [show centralTrinomial 0 = 1 by decide]
  | succ m =>
    have h := lift_digit hp k m r hr
    have h₁ : (p : ℤ) ∣ (m+1 : ℤ) * centralTrinomial (m+1) := by exact_mod_cast hu
    have h₂ : (p : ℤ) ∣ (m+1 : ℤ) * centralTrinomial m := by exact_mod_cast hv
    have h₃ : (p : ℤ) ∣ (centralTrinomial (p^k+r) : ℤ) - centralTrinomial r := by
      simpa [show centralTrinomial 1 = 1 by decide] using lucas hp k 1 r hr
    rw [sq] at h ⊢
    have H := dvd_add h (dvd_add (mul_dvd_mul h₂ h₃)
      (mul_dvd_mul (dvd_sub h₁ h₂) (low hp k r hr)))
    convert H using 1
    · rfl
    · ring


lemma once {p : ℕ} (hp : p.Prime) (k a r : ℕ) (hr : r < p^k)
    (hu : p ∣ a * centralTrinomial a) (hv : p ∣ a * centralTrinomial (a-1)) (h : p ∣ centralTrinomial a * centralTrinomial r)
    (hn : ¬ p^2 ∣ centralTrinomial a * centralTrinomial r) :
    p ∣ centralTrinomial (a*p^k+r) ∧ ¬ p^2 ∣ centralTrinomial (a*p^k+r) := by
  have he := separated hp k a r hr hu hv
  have hm : (p : ℤ) ∣ (p : ℤ)^2 := dvd_pow_self _ (by decide)
  have hc : (p : ℤ) ∣ (centralTrinomial a : ℤ) * centralTrinomial r := by exact_mod_cast h
  constructor
  · have := dvd_add (dvd_trans hm he) hc
    rw [sub_add_cancel] at this
    exact_mod_cast this
  · intro hx
    have hx' : (p : ℤ)^2 ∣ (centralTrinomial (a*p^k+r) : ℤ) := by exact_mod_cast hx
    have := dvd_sub hx' he
    rw [sub_sub_cancel] at this
    exact hn (by exact_mod_cast this)

/-- Place a block between two zero digits. No valuation-one obstruction in
    the block can be hidden by prime-to-p digits on either side. -/
theorem sandwich {p : ℕ} (hp : p.Prime) {m k u l v : ℕ}
    (hu : u < p^k) (hv : v < p^l) (hm : ¬ p ∣ centralTrinomial m) (hs : ¬ p ∣ centralTrinomial v)
    (hd : p ∣ centralTrinomial (u*p)) (hnd : ¬ p^2 ∣ centralTrinomial (u*p)) :
    p ∣ centralTrinomial ((m*p*p^(k+1)+u*p)*p^l+v) ∧ ¬ p^2 ∣ centralTrinomial ((m*p*p^(k+1)+u*p)*p^l+v) := by
  have hm' : ¬ p ∣ centralTrinomial (m*p) := by
    intro ht
    have h := lucas hp 1 m 0 (by simpa using hp.pos)
    rw [pow_one, add_zero, show centralTrinomial 0 = 1 by decide, Nat.cast_one, mul_one] at h
    have := dvd_sub (show (p : ℤ) ∣ (centralTrinomial (m*p) : ℤ) by exact_mod_cast ht) h
    rw [sub_sub_cancel] at this
    exact hm (by exact_mod_cast this)
  have mul' : p ∣ m*p := dvd_mul_left _ _
  have hx := once hp (k+1) (m*p) (u*p) (by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right hu hp.pos)
    (dvd_mul_of_dvd_left mul' _) (dvd_mul_of_dvd_left mul' _) (dvd_mul_of_dvd_right hd _)
    (fun h => hnd (((hp.coprime_iff_not_dvd.mpr hm').pow_left 2).dvd_of_dvd_mul_left h))
  have ma : p ∣ m*p*p^(k+1)+u*p :=
    dvd_add (dvd_mul_of_dvd_left mul' _) (dvd_mul_left _ _)
  exact once hp l _ v hv (dvd_mul_of_dvd_left ma _) (dvd_mul_of_dvd_left ma _)
    (dvd_mul_of_dvd_left hx.1 _)
    (fun h => hx.2 (((hp.coprime_iff_not_dvd.mpr hs).pow_left 2).dvd_of_dvd_mul_right h))

lemma not_power {p n : ℕ} (hp : p.Prime) (h : p ∣ centralTrinomial n ∧ ¬ p^2 ∣ centralTrinomial n)
    (b e : ℕ) (he : 1 < e) : centralTrinomial n ≠ b ^ e := by
  intro hi
  rw [hi] at h
  exact h.2 ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h.1) 2).trans (pow_dvd_pow b he))

/-- Ternary strings built from digits 0 and 1 following 20. -/
theorem ternary (l v : ℕ) (hv : v < 3^l) (hs : ¬ 3 ∣ centralTrinomial v)
    (b e : ℕ) (he : 1 < e) : centralTrinomial (6*3^l+v) ≠ b^e := by
  apply not_power Nat.prime_three _ b e he
  simpa using sandwich Nat.prime_three (m:=0) (k:=1) (u:=2)
    (by decide) hv (by decide) hs (by decide) (by decide)

lemma next_center (n : ℕ) :
    (centralTrinomial (n+1) : ℤ) = centralTrinomial n + 2 * ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff (n+1) := by
  rw [← center, ← center, pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add,
    coeff_mul_X]
  cases n with
  | zero => norm_num [coeff_one, coeff_X_pow]
  | succ n =>
    have h := symmetry (n+1) (n+1+1) (by omega)
    rw [show 2*(n+1)-(n+1+1) = n by omega] at h
    rw [coeff_mul_X_pow, h]
    ring

/-- The order-two recurrence, with the coefficient argument from mo-491563.R1.H2. -/
lemma recurrence (n : ℕ) :
    centralTrinomial (n+2) = ((2*(n+1)+1) * centralTrinomial (n+1) + 3*(n+1) * centralTrinomial n) / (n+2) := by
  have hd : derivative ((1 + X + X ^ 2 : ℤ[X]) ^ (n + 1)) =
      C ((n : ℤ)+1) * ((1 + X + X ^ 2 : ℤ[X]) ^ n + C 2 * ((1 + X + X ^ 2 : ℤ[X]) ^ n * X)) := by
    rw [derivative_pow]
    have h : derivative (1 + X + X ^ 2 : ℤ[X]) = 1 + C 2 * X := by simp
    rw [h, Nat.add_sub_cancel]
    simp only [map_add, C_eq_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring
  have he := congrArg (fun f : ℤ[X] => f.coeff (n+1)) hd
  rw [coeff_derivative, coeff_C_mul, coeff_add, coeff_C_mul, coeff_mul_X, center] at he
  push_cast at he
  have hx : (centralTrinomial (n+2) : ℤ) * (n+2) =
      (2*((n:ℤ)+1)+1) * centralTrinomial (n+1) + 3*((n:ℤ)+1) * centralTrinomial n := by
    linear_combination 2 * he + ((n : ℤ)+2) * next_center (n+1) - ((n : ℤ)+1) * next_center n
  have h : centralTrinomial (n+2) * (n+2) = (2*(n+1)+1) * centralTrinomial (n+1) + 3*(n+1) * centralTrinomial n := by
    exact_mod_cast hx
  rw [← h, Nat.mul_div_cancel _ (by omega)]

/-- Each certificate first supplies a small prime p and its exact valuation v.
    The exponent of a perfect power must divide v. For every remaining exponent,
    the certificate supplies a lower integer root to be checked by inequalities.
    With v=0 a size bound replaces the prime and all exponents are tested. -/
lemma certificates :
    let bounds := fun (z n v k : ℕ) =>
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun i f t =>
          if v % (i+2) = 0 then
            let d := 2 ^ (2*n / (i+2) + 1)
            let a := t % d
            decide (a^(i+2) < z) && decide (z < (a+1)^(i+2)) && f (t / d)
          else f t) k
    let test := fun (n z c : ℕ) =>
      let p := c % 512
      let v := c / 512 % 32
      (if v = 0 then decide (1 < z) && decide (z < 2 ^ (2*n))
       else decide p.Prime && decide (z % p^v = 0) && decide (z % p^(v+1) ≠ 0)) &&
       bounds z n v ((if v = 0 then 2*n else v) - 1) (c / 16384)
    let scan := fun (l : List ℕ) =>
      l.foldr (fun c (f : ℕ → ℕ → ℕ → Bool) i x y =>
        let z := ((2*(i+1)+1) * y + 3*(i+1) * x) / (i+2)
        test (i+2) z c && f (i+1) y z) (fun _ _ _ => true)
    ∀ (cs : List ℕ) (n b e : ℕ), scan cs 0 1 1 = true →
      2 ≤ n → n ≤ cs.length + 1 → 1 < e → centralTrinomial n ≠ b ^ e := by
  intro bounds test scan
  have hb (z n v k t b e : ℕ) (h : bounds z n v k t = true)
      (he : 1 < e) (hmax : e ≤ k+1) (hd : e ∣ v) : z ≠ b^e := by
    induction k generalizing t with
    | zero => omega
    | succ k ih =>
      change (if v % (k+2) = 0 then
        let d := 2 ^ (2*n / (k+2) + 1)
        let a := t % d
        decide (a^(k+2) < z) && decide (z < (a+1)^(k+2)) && bounds z n v k (t / d)
        else bounds z n v k t) = true at h
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hk : e = k+2
        · subst e
          intro eq
          rw [eq] at h
          rcases Nat.lt_or_ge (t % (2 ^ (2*n/(k+2)+1))) b with hl|hl
          · exact (not_lt_of_ge (Nat.pow_le_pow_left hl _)) h.1.2
          · exact (not_lt_of_ge (Nat.pow_le_pow_left hl _)) h.1.1
        exact ih _ h.2 (by omega)
      · rename_i hnd
        have hne : e ≠ k+2 := fun eq => hnd (eq ▸ Nat.dvd_iff_mod_eq_zero.mp hd)
        exact ih _ h (by omega)
  have ht (n z c b e : ℕ) (h : test n z c = true) (he : 1 < e) : z ≠ b^e := by
    let p := c % 512
    let v := c / 512 % 32
    change ((if v = 0 then decide (1 < z) && decide (z < 2 ^ (2*n))
       else decide p.Prime && decide (z % p^v = 0) && decide (z % p^(v+1) ≠ 0)) &&
       bounds z n v ((if v = 0 then 2*n else v) - 1) (c / 16384)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, hx⟩ := h
    intro hpow
    have hh : e ≤ ((if v = 0 then 2*n else v)-1)+1 ∧ e ∣ v := by
      split at hp
      · rename_i hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, hpow] at hp
        have h₁ := (Nat.one_lt_pow_iff (show e ≠ 0 by omega)).mp hp.1
        have h₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (lt_of_le_of_lt (Nat.pow_le_pow_left h₁ e) hp.2)
        rw [if_pos hv]
        exact ⟨by omega, hv.symm ▸ dvd_zero e⟩
      · rename_i hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, ne_eq] at hp
        have hz : z ≠ 0 := by rintro rfl; exact hp.2 (dvd_zero _)
        have hle := (hp.1.1.pow_dvd_iff_le_factorization hz).mp hp.1.2
        have hlt : ¬ v+1 ≤ z.factorization p :=
          fun hs => hp.2 ((hp.1.1.pow_dvd_iff_le_factorization hz).mpr hs)
        have he' : e ∣ v := by
          rw [show v = z.factorization p by omega, hpow, Nat.factorization_pow,
            Finsupp.smul_apply, smul_eq_mul]
          exact dvd_mul_right _ _
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) he'
        rw [if_neg hv]
        exact ⟨by omega, he'⟩
    exact hb _ _ _ _ _ b e hx he hh.1 hh.2 hpow
  have hs (l : List ℕ) (i n : ℕ) (h : scan l i (centralTrinomial i) (centralTrinomial (i+1)) = true)
      (lo : i+2 ≤ n) (hi : n ≤ i+l.length+1) :
      ∃ c, test n (centralTrinomial n) c = true := by
    induction l generalizing i with
    | nil => simp at hi; omega
    | cons c l ih =>
      change (test (i+2) _ c && scan l (i+1) (centralTrinomial (i+1)) _) = true at h
      rw [← recurrence] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := h
      by_cases h0 : i+2 = n
      · exact ⟨c, h0 ▸ h₁⟩
      simp only [List.length_cons] at hi
      exact ih (i+1) h₂ (by omega) (by omega)
  intro cs n b e h lo hi he
  obtain ⟨c,hc⟩ := hs cs 0 n (by simpa [show centralTrinomial 0 = 1 by decide, show centralTrinomial 1 = 1 by decide])
    lo (by omega)
  exact ht _ _ c b e hc he


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem initial (n b e : ℕ) (hl : 2 ≤ n) (hh : n ≤ 2187) (he : 1 < e) : centralTrinomial n ≠ b^e :=
  certificates [
    515,519,531,515,515,515,553,555,519,515,625,585,
    515,0x14e4403,553,519,515,515,0x12f88403,515,515,519,519,519,
    619,519,529,515,0x209837019b6420483822889c5a74aa0629076654491b6da4aaaaaaa955555554000,519,515,515,515,0x9c6d4603,0x1a4a409407047c0a410338077c630cc3d2838551396a41dd9555246db6da4aaaaaaaaa5555555554000,0x5a74c3781426981ae687ff11f0e71d48a5a7cba47b14943b32aa491b6db692aaaaaaaa95555555554000,
    515,529,559,515,531,0xb0e9b0603,691,519,745,621,805,553,
    0x8bfd33c603,705,519,559,515,515,529,515,515,519,913,531,
    529,515,515,553,515,515,0x399c074f0c139c403,0x2211406dbc603,519,519,519,519,
    519,519,519,531,531,529,519,531,531,515,531,529,
    515,515,515,531,529,529,515,529,519,515,529,0x1a0a510d8bcb2b7adec8403,
    529,515,515,519,515,515,0x4acd50a0e47d9e37dde30403,0x81409dec8d6046b04e508403,553,529,519,531,
    515,0x1ae3ab451a6ec5b11453a6000023e6ccb779f9c4b000755594b5bbf002762a2080802fef303202d3edb2056a8200850100470080c0c409ca8124789830acd1a544401711048be91f1bc5791a743014514f0d0b94a44074d985954d240f39cd62d6a525294443bbbb33332aaaaaaa492492491b6db6db6db6db6db692aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555554000,885,515,515,515,0x3799aaa299b93044603,559,531,515,519,519,
    515,519,519,519,951,585,531,519,529,553,585,619,
    559,793,519,531,555,553,0x56521f3f867511de09c603,529,0xb321b1e4459d9f611fc603,519,685,793,
    0x3037c958b70c8bb852c0603,519,519,519,0xcfb1048db478cb77b7b0607,519,519,519,0x34450cf730a7d3ba209f8655567b6fc407,553,531,0x10e4c3a5de1a3165c834d3deeda888b4407,
    529,585,0x575e4c444e4d1d599575128cb7bd06e0407,519,515,515,529,515,515,519,519,519,
    519,515,515,519,515,515,519,519,0x198d2e8b224d916193680efa86ee33ba1fbc407,519,519,519,
    0xe4b1262133dfe5438ebd2cf776e308de66ac407,0x18b90a4e3f17587c70d9ca3ba8b0072dd4294403,795,531,745,529,529,515,515,519,515,515,
    519,519,529,529,515,515,529,515,515,529,531,555,
    519,0x3545a48d9c1d7bb27bd8be52c040603,0x4cc51efa8e2e97c90f9282430ccc603,529,0x9f6f1b9d1509c12cf796ba988ba4603,559,0x5e2476de286a650b11cbb31782ca19655e5cec62d8000001b7181d5a50308ea3f5844803,519,0x2338855c92064726df515c8eaa35ef291a85086bda0000002f7a4954e0f4227b288f70803,529,0x696ad6cca5834434a544d729b31227011d74316afd4403,519,
    519,519,519,519,519,519,555,859,529,519,559,553,
    0x3a232f272151eec6bfaa451597bbb00603,0x5fdecdbdd5f21ee77f11d45c460683b6e34a33bd86067c0000013952a6f6fc2e7e289538de8803,529,0x41229a29a03,519,0x1697f0bbf3ef356c4114397e581ff7f0603,0x2e74082612403bcb5c311e8f4f029e497893ec3754ba45c0000004d1c441411ac30a78e14d964803,553,625,0x1e13c9323a5184b6466a7b32f2f3d4f18ef1586b9e8feabc000000af7f316fc78c825e94219a44803,619,519,
    531,529,705,515,0x15d1e7eae3480686896d9164277fcb058cbe95e334f778e070000000009d68f810d80410bf12bfe204f67c31b00000000957a53842929277b273c3761000001f89ca108235a7f979680000237c80bc8fe16b70a0001fab637ea56dcb800114a535fd11f4000d9b081fd09a002ced589fc0001fca0e08e0010d95bc9400c2ff9e9402d0540c00651a46004287d7c0c796e2053768209906d025eaa41416cc168d80353ea106b40a8680df6c1319035ad1352871c05560414065589fd0ff633a8a9245f1d38c5053a47a3dc35a5dca512320639ccf2eca92648b3f9d4d6632e1549e928a8078706a645e5aa9426488d09f3c74e1a32c2ebacaa8a269248a282079ee739ad6b18c5ad6b5294a4a5294a50888888777777777666666666665555555555555555b249249249249249249246db6db6db6db6db6db6db6db6db6db6db6db6d24aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9555555555555555555555555555555555555555555555555555554000,0x12e0a3e12f4d12ba8f2f44a803041f2a99ccff19bee3a88fd000000000716f882361a5b61058dff72ab45359388000000624fe98d927bb9ad3607d5dc4000013a2d914da1ab344212c0000154d1dd8e4ffd722500012852b80ced7e240009ea4dbdba8b08007af2d02767e00191128e20dc0118f935fba0093b0c0bd80350a4b9900c2c12e501b31531011d005201a9c6c40b169500a21e50280db4152a7c17b49037d84112fc0aff50748609f1e1be9050441d7f161d10e11a32294441e0d502b909003c11950ac09307ec6e0c0152254424761a85f9584e11c823b9b4ca5d2b1412d1904f4e4d8ccc0b55a94e951a1407ce9c366996175955144d249145040f3dce735ad6318b5ad6a5294a4a5294a1111110eeeeeeeeeccccccccccccaaaaaaaaaaaaaab6c92492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db492aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9555555555555555555555555555555555555555555555555555554000,515,515,515,531,0x2499af52b21f0318a71105cb4874ab7e21f8f37b75dae77e90000000000583053dc3d009f34ff09ab59137bef37e000000060cc10dfbb3fcdf6390af9df6000003aca65a28f6e02df60d480000d47dd5a7edb4116c40002888da63f691c500004eb55b788c940000e21a8ef091b0015afdda07540073a22c0fd001d277849f00a1bca7ae01201f78801398a2e40645f690092f57901e12d001b0b48034afe40dbd900f351c237080566401b63611fc4185e421f2860fa236a0d328a0487bb8c1f13441f0465114cc8a63a11890a7c9007cc6c8be14f252420761a85f95a4e920419e4de662f960a44c47433e3b3734312f2c54a13244484f9e3a70d196185d65545134924514103cf739cd6b58c6316b5ad4a529294a52942222221ddddddddd9999999999995555555555555556c9249249249249249249236db6db6db6db6db6db6db6db6db6db6db6db6d24aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa95555555555555555555555555555555555555555555555555555554000,0x1faa5df1065d28fce311a16a9b61d82617e5501deda911f3fe8000000003f8d9f6d49337526b0c7167ee02a366bdc0000003faa2459d4c044a1b8c98336d80000124d5546f6ea34670725000003fc6b612a27ffdbed0000bda315fad8bdb180016916bce92d920003fd9c902265c0060cd5d14f5800ff82e8243003fe3549d6015ff1ea88026f32e1802a2a46380d6fca5813980b003fece10394d4406f50381cf4440ffc141295c02d3700e4ef096140cb0611a6c325b125d86d6052f03ff464289f00ffc3408ab44721dd0c9c56049e3fe37a30c55c9810e1e46c988589424910c7b389a0c059299352110fcf0e0d4c8bcb55284c951a14078e9c366996175955544d349145040f3cf739cd6b58c62d6b5a94a529294a5284444443bbbbbbbbbb333333333332aaaaaaaaaaaaaadb249249249249249249246db6db6db6db6db6db6db6db6db6db6db6db6db492aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555555555555555555555555554000,
    515,519,0x1481c4d298bb9e17f081040437d6406473437030526baf6388c0000000005f249af9758eff5d57329afa0840c4dd16000000121d2372930d5f07320c8a8cea000002356f261cb8a9fdbe76640000372d7c0575f9458b700004bdaa129ae4cfee0004418b6b4582d0000b80e94d8c59000868377a43a0015896de41a00540a457bc00e2a60bf4018a24b7300d205f24021021cb017c713a04cbec40442280083376021dd6812902815716833dba105220aa530e55613da438680a3f43cd016fb11aa0dca15d6230871c17584d62060dac5d04fc44e3be3465c0a292120439cd02f0ab2708e411e0dc662f160a44c47433f3b3834322f2c54a1324468501e3a70d9a6585d65555134d249145040f3dce735ad6318b5ad6a5294a4a5294a508888887777777776666666666666555555555555555b6492492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db6d24aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa955555555555555555555555555555555555555555555555555555554000,515,559,0x1a8fd8208a31025c9e9cd9720fb9516a15a967e549cd1940872c403,529,515,515,955,515,515,
    519,519,519,519,519,519,515,531,531,515,515,515,
    531,531,531,515,531,519,515,559,559,559,559,531,
    519,555,559,559,529,553,559,515,515,531,515,515,
    559,553,519,559,515,515,531,515,515,519,559,559,
    559,519,559,519,519,519,559,519,559,559,559,519,
    515,531,529,515,515,515,519,553,529,515,553,531,
    515,519,553,553,515,515,553,515,515,619,553,0xf6cb4ef9e16c162167ba9efd452832d4472a84e97e2dbcfb80cf2fdad3ff9aaf6676c403,
    553,529,553,515,553,553,515,515,515,553,519,553,
    515,553,519,515,519,519,519,559,519,0x5d4e37affba4c9d2a5158c7061898ca03,933,0x3d82987a28b3ded8076816b022a4b828da6cba50777b99b11605913a91755fb32bc80f1756000000000162ed29fb1fbbf3cafcae8a3cec6effcb49b4c803,
    519,529,529,529,529,529,529,519,529,529,529,529,
    529,529,519,529,529,555,555,553,531,519,529,555,
    555,555,555,553,519,531,555,555,555,555,555,519,
    555,555,555,519,519,519,519,519,519,519,555,555,
    531,519,555,555,553,555,555,555,519,823,531,0x56b1f6e4b32c907f1c9f0fc311c57ce0a77963cd9f25eb4ffa71d7780a099265a0e414047f704189f5f4e8403,
    553,0x103c94bd9e59237d8ab797082fb544c1be97ad820dc76e8ccde37cd79f85b5242d0e0c0583ffb2fed77ee3c403,529,519,531,531,531,531,531,1015,519,531,
    531,529,531,0x899dae735b6103fd3e86ac05e2d71f14cf27addd2c68a171058dd942f5733756fab27e6a5d731180cdc9e0918413,531,519,531,529,531,531,585,0x36c3f89f0bfbf6178a8f71923bf1bdb4cefeca03,
    519,553,531,913,519,519,519,519,519,519,519,933,
    529,0x2053244fdd89af01eef376b3f132c2f3bacf787121f59fd65a58b2c77ad425c603,519,0x89b0d58eb328f643062bcbde5f5ce08d849d66a902b4808f248419f04544d3c62a2108437ff9baac1bbb7c1d9b27300000000000010983938e8410518aaa49cab7b43a739d867fa746535012c803,895,553,529,703,529,519,529,529,
    529,529,529,529,515,515,529,515,515,519,519,559,
    519,515,515,519,515,515,553,519,519,519,519,519,
    519,0x208d132ab867c2c7f39339f2d3420da6df916c1820d3a5b4108a83e4a7314547bda8eb07029c685052f4841607b2d685994c0403,519,519,519,519,519,515,515,519,515,515,
    519,519,519,529,515,515,519,515,515,519,0x32497555f264d39603227f2e9aac54543f569e9e1efd0dba7e3273efba9dfad3a2c69d00027d41959f3d802c1c5bc0de9f71316dc407,519,
    519,519,519,519,519,711,519,519,519,0x97d38b5e701fe3dc76677a58819c274e03,559,553,
    519,745,0x4ff392aa89a951007e686634cf70476a65ed47064bf133063410ac1fc91cd2a2da3f8eddb44e6a8e5f4423ef87f986ac7a123a4342d8403,0x10db4ed8f28619437fdd640f44bd41483b0a7f22072ffc9cea7c79f54d681dd44915f8e4c603,531,685,0x60b15376a5220b4157ab1e011504f3d2c8c7f1d8cd50a03,519,0x868c8246d16e2377d160551ef26a98bd55d3e2626ad97a9e53b84f66bf3519a3eba2965271c43f6bc124139e9540b3b61ffc5d2c86cf0403,0x976f0331c00f0e25792380bdb911e497141f3a6e048d409bd0db6d61eed340acb26c6908c603,625,0x2ba2fd9a2e8d14b7f887cdcd15f5f3f85d2eae44d3419e7e22a198a37d9b12a5e81b9f91b2b471fac612cbb679078f057d9452d2beb748403,
    0x1c5e3e807f7490e1e83a52248b81379d06c807f0ba8e11fb3842a3c8b6f739e96c4a3ba770603,529,519,553,0x7a9846f45786557877ab2e6193d7e6ddfc787d7d43aa6fa64b60e02b7194e6511b61272c8c603,0xb0c276b7aebeb41ad5ee414261f5b80ec3af539a1609e97a118c84c9c00e6bd8382882d25c603,519,519,519,519,519,519,
    519,515,515,0x4566b64b816da67560d53f03fa165dfbd4a9cca3133bc3b68e309c133bc230e209ca24e246baa10cb871de83cd4ebd9f697125094ca160d70403,515,515,529,0x26f84ccf6a840687f4f6466d13ba9d0b0e9a669772116dbe31f2bf1c491ff2f9721d29a6117d59cea936424d4da5fe3b4c0bea955393a818b8403,531,0x74cedba5aa737c02d33630be467d5ce590f3f798f90777a8b19bf373841f2df51564b79dc3dcce54fafeb195af45591e3fee80fce3136c6f9400000000000000159d94eb39ff0ba69311aa50bc045809875e943178af2cff8f67120400803,515,515,
    0x25e29eda9a43d5de41a4bae08de4070a297e6023850fe7db409fd9a9662e175aada5c72ad1707c6debafff7b922fe9e1b66c6ed5ed209d6a990403,515,515,691,553,529,519,0x6e6658a13f66a86756a2fc19388355cf9a71780db54c03aa93d9161658243d2e4673257d14a8290840eb56e9f0b3b40d7b7ebcadc703758a7d70403,1015,559,0x23cebe752192b592bc1eaa547000b1441b1ceb1944fc50ca12cb9ca68a026f9755498c0944d0fddc21fee98161b7403ac10e711a476588e5ef1bc403,529,
    553,519,555,531,515,515,0xb4aa392cdfeee5af9fd3a72490a3e2a4ef8541fba9f1cfa8eeb984a1ae86d26adca329e3a2cf783b5205beeffbcf811abd87e73c1ea73c74e82dbc403,515,515,0x3a995ed4898d1ea70cf1e7a2f37f869894932c96f35876b30340ef0a9ee42801b9429ec6dc6a5c6830293d0548596dac0cc7732e10b1bd1e08bfdb0403,529,0xafa6a599e8182e92a35c4aebd4ecf5565571cc10bbb1d44edaa92f1ab0127dc88683b98bc20d9be9a247f109860cda8eb651e1442c5ed6792b7b224403,
    585,515,515,519,515,515,0x1ffea6b6fef6e5cb111d502f9ae729ba456860e4b62c41a4e65a7ca131414d8bb7fdfb90a73d87dd929a671db3b941ee021c383ddce96a1327162a214403,519,519,519,519,519,
    519,519,0x142e3eeff6733aeecb8a852044e05d904082139a13d437862e7ead6ff5d9c293d723b5da2263d40bd66a26e7bf25d072922ae7a32e8eff60906a1c724c8000000000000000196986ffdfd69fe2e49a34db4b567b1ecb226305f30a32079d7b59bb484f20803,529,0x1b3c95b87a185ba37df3d3c32f6d685983477126de3ad45120a03,519,0x2d55454315ab7bad85f902f26d7507e5c2678115c68095a2349ecc7e4bf23e7a950f092259d14c3b8bbf34ced8ef88896652a88f7b63b9f3808406946b200000000000000004c2ccecd23ce8edc642fe6daa43ac04e223e732f930ca48821f8ac846ff67c00000001174a63d35bce73e0ffe83b64106eb85003,745,531,529,0x36f361fe53af37b4d21f869f43c4f18b6523b7331604b581742a5ee9a9bb996010ac7a94bb376f51f34603,0x4f3b441f9727d3aa9d6e46cfd60ab6a433869e3dea5f288a55aea730861f3987af8ec43c81b84505748603,
    519,531,531,531,531,531,531,519,529,531,531,531,
    585,531,519,531,531,531,531,531,0x31c23eca7f3bbe2cf4f9900347bed0501784a8b60c2375bc6664a03,519,0x199066d1c4ba1d1ee493d2eb9161e34ec11ab3b1c17bec42aed509f02b77889198be8d2fc9df39a91872c531095587f6f3d52c6fb3b85fbb62d2aa3829ab43b1c403,0x2c42dea5fbcbb74e443042939d846e410188467bd8e40921eae98a45634cbc7657daf34dda2a7f52d88fab13542f091b203bdd60d83ac47f03c472c17702f9f24403,
    531,529,745,0x221210bc039e218b94bc703572e4dfe4df36ff909580168d5ec1d0c2ba73f5c0b4aafbdb53a47332fe68bfc603,519,0x46d56341a6481a3cfe781bfaa93614bd2104fe40525090e973a54deb8de1c4986a14e84f483aabc7204aa74603,553,529,519,553,519,519,
    519,529,519,529,529,553,519,529,529,529,529,529,
    529,519,529,529,529,529,553,553,519,553,553,529,
    553,553,531,519,553,529,553,553,553,553,519,555,
    531,585,585,585,529,519,585,553,585,519,529,519,
    519,519,585,519,585,585,585,519,585,529,585,553,
    585,585,519,529,531,585,559,553,0x31100fb6710ab2d6d8267a2a86c9bde5d2033e0b965efc5ca31e3c314fb61acc9a4f4023d3e0ff7f47163b91dbc00e4ae6ca167941b25f77117fbb19846f6daa2817b3d141e85b8ec00000000000000000000000006b372f791b3f0939bc9b8e7863f4bd2a5d2dbe9c4040be06a82e04fb48e87ace6a7196e648cb37cfac016f1569fd8e0a80000000000000000001c04966634a06c49754ccc6b0ded6c7599d7476532a45507037d7fe4b1a811ff28b1d3e700000000000000004bee6823ac5fc330ca439ed20dac829fa39ebde674c9269c1b86e438a40000000000000ea4ba46da6a2e09287e867601974a4fd837338b02e4d2c4700000000000b04c50405a8332e812496fcb7e1f731ed12a838798000000000ef8aedaee0d3eff66fda5d6a639e37f7fcc7000000001e2a2af87b4947a102a8ec92755425a30000000022dafceb4be4518fdf75044975bf34000000327a1fc6410eeb5de2c7d7cd6d80000007a7426332ba184cfa44864f08000005e1e1d8b5c5f48e0fd5bb14000009638698d818ef61c426d200000d719ff440772f0810f2000007bd13cc73490d4260a80001a58f6864f0fbc62f000007c46763e063bc80a8000606ac3e6ade681a40002f3b14af11fd2eb0001c423bacd6d21a4000a0c2ef4a5e2f5000213628c09badc8003e991b43b4e4400211ceb8ae2398004d9c84798c4c0031ce79a8eb78008aaa725b8580067cd5e641d8014bdc853fb4008cb508d29400fbc8581ad003b21a1aa1803a12b4bc10076cc7447001f87ed826011520c182013a3709b002dd92d1b00dbeb3d1808730ec080aa1bcc801b56a908047b967e017f77830104cd1c00b44ee880fd2e3d02d1594c08234f802f9c348119e9540d30a7c09fb0ac0f42180178d210495e1c0e689205b4ae0246f201d4bfc17b9581357201fbc3834646056ffa1228983cf6e0cdb8057320252180fe1d06d2905e2b8518f046e787bbb0d8ac17cb429f184a2b107143a7f0d0ac2ea714ea0966043c01e980dd88647c5b5853384bf445743fa43a686b68c5e16d22a2c4e1090b10ca3e68e863628ca22f38b0c29609b448e224101c7963941b00cc46082db2b429026f2502322171fd1e51cf1ba1a6326604b89612a45109b92a23c44c848ff1ea3b0e336cd3330c52f8b82c4ac298a1270972488e2250a813e9e8ec73381b4d46732188be5d2d160ac5429141393129211d15110904fcf8f4ece8e4e0dcd8d0ccc8c4c4c0bcb96ac56ad52950a13a64c95224468d12242850203e7cf1e3a74e1c386cd9b34d32cb2c30c30baebacb2cb2aaaaaa8a28a269a69a69249249228a28a282082082079e79e7bdee739ce739cd6b5ad6b5ad6318c6318c6316b5ad6b5ad6b5a94a5294a5294a529494a5294a5294a5294a529422222222222222222221ddddddddddddddddddddddddddd9999999999999999999999999999999999955555555555555555555555555555555555555556db6db6c9249249249249249249249249249249249249249249249249249249249236db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d24aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554000,515,703,0x1fd5a4b68138ece788eac56a6a245e1f499ddf8763998c8a3b377e7b5f0ed174ed8e92a08e58c350874bb4c5190665e2897575803fb7424de999b24ba7e516960712add532d0012f000000000000000000000000000a0b6a92b827fd848282d69489a506ccb9c4b563097cd64199476f4b93908e38aa69464991d9826410017fde87bded9d440000000000000000000ff565aa425d8ebbc29fb95740a8ba69d470b015303725674eefb82b4e9aa7eaa91e8da3b00000000000000012575284ae1115c2ab384421d79175db8961659374bec376fbb7a88b0be000000000000195ac4e9a557bec3ce7bff53324947f49efa8cf46da5cd24f000000000008d1d428c0c72cff11d5cd78383abd2638d6c0162f80000000005a64775404eefdff83a22ebdfa02d17ae0cb800000000adfb077bf53bcbdf2c8c362ff60dfc4e00000000c1cf888eccc54ccac2b6c3cbeb2620000000883263706c17e3bc1ebd6667f5c000000a121705306e6ea2f2a1826790000007941d66a08be6e8c99120c800000be1103a61b2c6374f5ed2000010bec0b4d2be79aca2e500000981eb23abf399f3bab00000ffd80b32ab3c4790200004a9d680b9be5bf1f00001caabf339c86980b0000debed581d552a58000843ae7ac10e9e80002eae6d8af2186c000994cf20dfde560008f9cf36993fd8004b8d5c6b6a35000b02fdb3fd9d0007089939381400137f3b3fb7c000e8933d75be002e4beed52600138f6125d70022e28ba1e00082ad0aaa2003ffb01346008285837040228d4d36e012eedfd940156aa7b64031e383fa00eecb67300928001d80b7fc74900ec1e944026a656400ce4b35008c148a4060b2e6008794fd0181c0a0045895f01964ac40962c48070494c054ddee08199500c7d31026ddb607a00d830445c133ebc07bb0606412e051837085a520dc76016dcd84c4b60fff6035f1c16d9609b9384280c1c8cc189d2154e21282e102461c408319d8576a09a7e223c079ba1b20860fe15bb09c3046561fbf0e5c868305eac56384ea847e841dc3c6c6f18cc917942b9050a095611544068efc37d8d0630a8b622aa09fe4b023410947ce3ae1bc8d1c6342ef16395114012f9209129058f90ed8e28d80ce98b2f45a8ad14c27c4c49291a21e4107d8f13a0e0360d0324c22f0b52bcaa2909f268952448c44211007c3c9d4e46f361a4cc6330978b85a2b954a65127a6a625242322a1a1201f9f1e1d9d1c9c1b1a9a199918981797972d58ad5aa52a14274c992a4488d1a244850a0407cf9e3c74e9c3870d9b3669a6596586186175d75965965555555145144d34d34d249249245145145041041040f3cf3cf7bdce739ce739ad6b5ad6b5ac6318c6318c62d6b5ad6b5ad6b5a94a5294a5294a529294a5294a5294a5294a528444444444444444444443bbbbbbbbbbbbbbbbbbbbbbbbbb333333333333333333333333333333333332aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb6db6d9249249249249249249249249249249249249249249249249249249249246db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db492aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554000,
    515,515,515,0x2b6bca55940df63a974859656e6375b2cf088add53a463f959050da36dc80da88aef070e4d7f4b45862216e8ac4c9d2d5c603,519,585,515,913,529,515,0x1a1281890f8adb23330eb6f759ad407ca42680cfe1501a4238270aa47026ce765e8e2890f3728ac98f3b01c7a16d80280e1430dace5c104893672d67b5e19c464992f1b4f30ae8d03988403,519,
    553,515,515,979,515,515,519,529,553,531,519,519,
    515,519,519,515,515,515,531,529,519,515,529,529,
    515,529,529,519,529,529,529,529,529,529,519,529,
    0x37bec435af64910edd58de6ba8eff96735a236cb62def606965900c1d46d9a74763f105ff308591d416d01efef371847aba40917d6363e5d9230b107288536e6b6921185b7fa6c94fd2c4753b84000000000000000000000000000498b044e7eb27ab4fa09f8bc03e8b612f64996e360643ae6f25b55b23c80b4b6ba9fdadde94e53863421336b690777bf67b2aaf80000000000000c20be5a5e7ac1587c4e334e2779ccc555ad074a6ae17deffed4cc03,515,515,0x242c4536bed3354f90c5bc12b0dc5da90231b22a779881d31d373179b49e8490f2ab4a79bec4f2324e13a778fe74591e67b9a90b1cb87d33fc3964c898ce2de65ac4ad313a08fb75220643f169a0403,515,515,0xbbc7ef6d00d7b380b9ab33a7816ac3cbf62f4142102916a913b9cafdb25848cb614ec1e013c373ebf09d13a264f797c29055f26f11d00ae1ec660aabea8ade25c0b608169b5314596afa61f84298403,585,0x232fc7c90905c843b68d676d92b313f2326da2f5f779d0bb5ec17a71d6a2fb5e60d5817f36c4b05aeffe4f8fc14fd43a2aafef1558f5ca03b8667e8ce8acfea12b504710ad7f3b910403c770b67f4403,0x3ced0093fab409dae5e66f865f4112d472fb16e465f68b854681d4c72bab9fb9e6a4ae8a73018fc82dd4c13a4b2dc8956570c5c8143415daa5ea0589ef4ba4e898a86f2ea1d54a0fd62ec839096e4000000000000000000003e71a8a273f9cfbac8b9b505052b8d13cfa4e2d39590afc5544e2752c21b045368df6c985ae4bb8803,515,515,
    519,515,515,0x669e49e4ad95e92f4d511b20f70daad68fe29914abd62de289ad1aff90ff9979f67aebb3d8142f8ad36cd40eea076250987534229df88afa2f1e28c8fb8ffa404fe67b130be9a39defe3cad889b1f0403,531,531,531,519,531,531,529,519,
    519,519,519,519,519,519,515,531,531,515,515,515,
    0x127f54fa05925ff8a4f9d007d0c8e321d56590d25fb8582feafe40a43ff473ebc4f5b1cabc6b6fe5d15feea3f258ff21ad58d944846e4603,0x89c02c2b6526e76784493208dbc2e49b43615320c61c6d9217f83a95f15e59ed8ee979b0dace37e2f1b9ce08788b4665bb546d7bc129c99cf7426112140606797073cc1843b757be2a391c6ce096ee793a00000000000000000000000000001aac23fcb057f4d8189a13c8f627626e296360deb690d88c8f011718c609877d2e8df1fc5a3a8472f485e5571e35fae283cb6b5f6c3ec00000000000000000000084c92e875e974285dab9a26ea8daba8fe0ed3a4d52ece895e0fc297ab85e300120d681dcc823ca8770000000000000000056f7170c8cb793e7ce67ab3dc492545dac21b47c57aab2b93e52be1bbfe0c4602000000000000002950f7d8730e9f56f9886e7f94308d6c08932420d3945ea2d000b28000000000000c23d3892562d3fc072be6b0db9d55ead3b09e536aa3a4d80000000000b85f55956229a50cb8bd3e283325bdc8500e2a8340000000005f9c34d5160d7037bdb638faed888d2f204e0000000012a6a9a8bf667c274c458d8bbb582862180000000b1c30fe77234afff7f290ca4d6f49400000019b60a74091820807bce4c51e63c0000002a403ad3de68a9733653a902a40000013b5b8e6264742061846ed810000011b8c9a167f4c7cc371c1a000000d9410b3dbe1f1b25d05400000408e1f628e6c9d5dbb38000037501f7b379002ecf7c000080fe357ad45787c1f000030dc3e4376f02fa520000b952a43fcc3367f80003554b9d94c5a54500009152c98a0d97f20000e5783be536b1e4000ce4828e167895000340024338ff5300074235a1cefd9800470882e9d606000bc9456d53eb80086b61bae1820019b5bc9e305800a6c2458bde0011d9dc2deae004046e8696d003c8fd7386a0076ff0e7f4001e5f17a04c0100fdb7c040118d8a369804f153fc9002dcd7fd1001b3a06b3c0212958ed00529f2ebc01a4754aa0110c61b3016880d9c01e4be838052ce6ee01cb99bb80a1bc1fc07360d500a6ba7280f3d98902d173d4086d996032ed878136bab00ef2ba00b9b450122c8801caedc02d9c5209219881d73200bf34204e12902011b41a7efc1602e012619c1edaa0340a10582d212c238401fa0dc1782f666147e608e4903df54362442f77429be424d242093439cc866d60b7721481424c2884201dbf86b6818498581027fe1233084c03ca21bbe0cb78bad8abd89e50921086f87ce873c0d6e18f42e705688a1712da23404200f763a08da03338c0e2d68ab6287098c48322310307ac3a41ba0d2063e2f916a15914913a12c11e9121068fb0f08e68dd0d41983105e0b515c29e50c9b92c24245c869041f63cceb38cdc354ce320c22f0b62c4ac29ca227499250902308942a08fc7b3c1d4e46f361a8ce6531180bc5c2d160ac542914139352d29211d15110d0500fcf8f0ece8e4e0dcd8d4d0ccc8c4c4c0bcb8b56ac56ad52952a13a74c992a5488d1a244850a14080f9f3c78f1d3a70e1c366cd9a34d32cb2cb0c30baebaeb2cb2caaaaaaaa8a28a269a69a69a49249248a28a28a28a082082082079e79ef7bdce739ce739cd6b5ad6b5ad6b18c6318c6318c5ad6b5ad6b5ad6b5a94a5294a5294a5294a4a5294a5294a5294a5294a52844444444444444444444443bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb333333333333333333333333333333333333332aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb6db6db249249249249249249249249249249249249249249249249249249249249249249236db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db492aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa955555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554000,0x77425bbf49bc03391edc2cc9922f049bbac06a4e83c41aff59a83dfdc298347bb5d87173c5aaec3f8f4b134e6b2fa8bfb0be19ed54092f191cc236fd520fed1e839e74506d529edb681b14ab7b14840b250000000000000000000000000000133af0c814c2a9c3d3cf42ba4e974a4ce3f49386df83d6e7d7a0c190bef6ef710c55a483947b11dbb8815e677ea133b2543e054797af20000000000000000000002baeae4348fd040881e2e53de43b56f41f8aa157779bde72483c5b22d0fa7d828a3e3cae82c1f52ba000000000000000000d8a4e00b5333d3d0206137108631ebfab3ca2e5acab31493b17ff1f2304505768000000000000006339f639a6d1b325b06b791597a8acc560e6660850c37ad6ed8e9d0000000000001c674001181ec99ad85070f172f6e14f03f57c4688977f100000000000d37f13653de5971e666a285b747df9cd8d6e6a4240000000006c041a1faaff777a49045e0bfe553f759101800000000a6864b3cc54c1be9c4ea8be8a0f34d5dc0000000311afcc337c6857666dafe9983ed8c000000070b2d9546f6b092193c616ae84b8000000b7e5e88494662dfa757bb5a7b00000055458935f932a8f493b3f3c4000004c455a0e4945a529d457a3000003a2bf206e7228a4c1cd22000011372f8d7acb963ec5f900000eb2b20206c6e3c4d0d0000222ab127c0abe82bea0000673c4b51c562c7f3c0001868a6dae1bf5e828000701ed37c88ffdef000130dbcab0c156780001e06c6e0e843560001af165f33f8c800006c7cba7fee934000f1eab3b3c5d200093bf8b3a461c00187b6756885900117775ec4508003546125d729001592902d6310024e8f0a54040084c5f57682007cfbdbab3800f55cfe176003e92902e6802110cdbc880241bb2579005148ae22c01785e0e8e00df952a6e0110274f4c02a5ad24600d76bf9c008bae7d000b88321700f7faf3002a5768380eae70a4052a099603aeb92c0551bf6407c6ded01700000044c291819f58e009e5578079d4e205e912809408480e990701734ce04a505c0ef9c806134a027ae68104bac0d75e60b2dfa0955780faa001a69f82cbf40984842087406fa08180930a63e8482041f66e0db7c0c0640a92b09533083fa0ea221a0802e6e05306094d4216d878681b2a8624816450a1cc499e218f0f5387030336a2f362b6a27fe24e622181f8c1d3c364064d0bba15d828c04c208e510a83e70ea43700cec30a8b762b38a32268923889e4151ef0eac6f834f1930bfc5b45705304f24ba4844524223f43ca3a237c358336628bd96d2be548a293925c48c8c90f20c3f47a8ed394dd358d0324c32f4b72c8ad2a0a32789a254912348a43208fe7c3c1d4e470369a8d06531984bc5c2d160ac54291449e9a9894928e8c888684807e7c7a787472706e6c6a6866666462605e5c5cb562b56a94a950a13a64c952a4488d1a244850a0407cf9f3c78e9d3a70e1c366cd9a69a6596586186175d75d65965955555545145144d34d34d24924924914514514504104104103cf3cf3def7b9ce739ce735ad6b5ad6b5ac6318c6318c6316b5ad6b5ad6b5ad6a5294a5294a5294a529494a5294a5294a5294a5294a5088888888888888888888887777777777777777777777777777766666666666666666666666666666666666666665555555555555555555555555555555555555555555555b6db6db6c9249249249249249249249249249249249249249249249249249249249249249246db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d24aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554000,515,519,705,515,0x1d00fb1dc37e857673f97a9fd1aeb2a027ac858212abd62706f8dc33a04605faa2624e61cd6a73064d3fda84fa35f9ac76b0ac66c91b06a74963dc5f47e20b155f74ad054cf48702a2b6859870be0daae358403,555,529,515,515,
    805,515,515,519,519,519,553,519,519,515,519,519,
    515,515,515,519,519,519,515,519,531,515,519,519,
    519,519,519,585,519,519,519,519,519,519,0xd703a5ee4f40efdf4b5f68e66a84ef2172c63917ab0b5aac371d35e2da31c486bc356c8b51448361105aa247569ecba86fe98a7b34c55f9b1949e646090b0b439dd37f8fd265b2d00d2950bcc95eeb711b5a9258274403,519,
    519,519,519,519,519,0x2732f755f7d3d09187929350a21f0d1ad12fce223f3f15a94ae47ce124ef242ca402b5f68b78bd10cfc1f0be2004999716b0a0113c53514158a36531d4f6b66074b48774490496045a9d67422a53fe11860ec0fff09cc407,519,519,519,519,519,519,
    529,519,519,519,619,0x5c85aae26ae656618fad49d1701d3b71b28f2e9ef4c41a4f9a872ae242241d6226db5c2c76d12a5aad51eaa5a8966fd38efb00fc49c2d41eac610603,0x605034fb9edae8cfe9cb6e1bc167b231617cb2f94b2921571bf2c0dd3e35f9d65647fb72a861213afad5d79d52bff7ca92371e59cf6b736e4adb5dd37f8bb134a086d9873a7c58d4c0f02ca13388c365497454a308c25f2000000000000000000000006f0830b26d9063184cba80035c5e64cc0af7b664bd42873f74f1211ece6e1618339daccd6b005a863268eef4803,519,559,0x3e811fa2290120fb7dbaf4c841bc3f7e6e0de65d77ca0211d34e683a32456e7c9a762cf21c5cccf9c8471f995ca99affeee250370feec45ab566db937e064fe6e001fa47a99b73b27e4a42191fef1c46f8005bcf4e03ce4c00000000000000000000000fcfdb86af9c37fe2ba99086c0e5830cf19b2029b203cdeeea55f6091d34c5597c1e8abb6184805448e6c7348803,531,529,
    933,515,515,553,515,515,781,531,0x667277abbac7d851bc359ca083eee8fec537fb39b6b9fe6e3a87af1d710f9c18ffdf4befcda46f1aacc9895a7e81e48b5909b21724b4ca8d659a78aeecf59d616efa383178c2ef65608d13433e256714d37a2c8f1a8161f274403,519,515,515,
    0x399003267cc6c413e1199985408ac6a5d2964b7c5db77532137f7cc086a1db268e41276e4ea2cca29cb9886cf086dba93dbb14ace2815c6986588671a095bc779f4bcdfcdaaea651185638f2fad71359f93a32995e408263294403,515,515,519,519,519,519,519,553,0x27de8b70d4513dc9bb431e203c1b6937ab26804fa1f0f04b2828b66dd03454582abaf03a3251f64cfd090dbf0f2dd39d02963310d3f62cc18df37cc88603,529,519,
    0x778ade1f2538000b5b6feb8d978c86997ad90fedb80a3fb86f841a279b6fb83b71f498b508538dae441b3d5268d7300d97d97a699a8234a7417818f94603,0xac60eecf483ea5d4b0edbe2511f0be2bed92635e194c079c500fd2797e12998fc88c9aa49cb6322adc559fd1a06f24b4394659ff81732ace05dbc641c603,531,643,515,515,519,515,515,529,643,643,
    531,515,515,529,515,515,643,559,519,531,555,643,
    643,585,529,519,643,643,643,531,529,643,519,585,
    585,553,519,519,519,519,519,519,519,529,529,529,
    519,529,529,529,585,529,529,519,585,585,585,531,
    515,553,519,515,515,515,529,585,585,515,553,553,
    515,553,531,531,515,515,531,515,515,531,531,519,
    531,531,531,515,531,519,515,515,515,519,529,553,
    515,519,553,515,529,553,553,553,519,553,553,531,
    553,553,553,519,515,515,621,515,515,519,643,519,
    519,515,515,519,515,515,519,519,519,519,519,519,
    643,519,519,519,703,0xea35320fd30a61413a378b744a88daac68c27c330805b9d561ab57a1fdf615ecac5b410205b2c2266f71d08c64b593b177af3a7913316eae795e9913521954a855e10f18da66fc6344c177b031e44a7c7080f34e5bc0d8561b4c95352c84e44a31d52c3839ad5384407,0x195903ae51abbf77c7b60b22e9688f36b3877ffdf4a6e7892466e97e1b1fe52f33f76bbd1cec7edcf8f3ba54df381da6b02624aab519f272ecc348277fb5669ad08654d3da4750abcacea83692e1d21b518af154049b3b5f8e433d8e1dfefb8d6e597cf9d857758ec407,823,529,515,529,519,
    515,515,515,519,519,519,515,519,519,515,519,519,
    519,515,515,519,515,515,519,519,531,0x4255147173ae609d8e4b4e8920ba7135119c27e7279804436225990783d6387ee416458f764d91a3741aa04a078e963387c2b5b21164ab404be2c52f672896f36dcdf7757b9ce26469a01e25e53f84f9a582a8fca41a270a87c2bd6c14d27cb1a616873f7ca66438a43a54407,0x72dd48e3ad2bc414a30432656bed7a4404570db507b8b3bafbbe4c6cba8f41d02ced8f1ec8eed221f31260f08d1db7e8a510583a640af8a3d7db081add559dad0e71830ac054d52c8cccd5f84135b9d0bcd5614acdaf6f938a24ef1a82374bdcf69f51c1d174dc18299968407,559,
    515,559,555,515,515,515,559,559,553,515,559,529,
    515,559,559,559,553,529,559,559,559,559,559,559,
    531,559,555,559,529,559,559,559,559,559,529,559,
    559,559,559,559,559,553,559,531,559,519,519,519,
    0x5784ffb73081b689cebd40bbdd31ad3550b8a1fcfdcc8b74ceabb9bce790151b070a7425afc37115e50e78dd2c85812727e94690347569ee3e864cf4197efd9073f9631d19271276817ee3714c6bbc0e4ee214b7360fe316bfd9909c9bda3eae7ad343348058e114951c0d0537720f10407,519,519,519,519,519,519,621,519,519,519,519,
    519,519,529,519,519,519,0x1a2e907971f1ea14a3f4825e29f211a48d3fdbaeaae19ff5f0a2ff45449b858fdc8421ac415c7a8b6876313bc100a0d10b28a7e43ff3557028fea15746dc1c6a39c5494c725a24fee59c28383c0ecbb5cfe3a44f0b77ff9c7e143af19870f0b70986abc0e4e49e40d190828e6e281af8d054407,585,529,555,0xeb6eaa06c8708145f78aaffe54b869895646996ab36e39e2e1c04e467ca07398df1dff9facf14a40b45553ecd06d6451f7f4bbecc780b2ada1d3e3aec622956cfb7fb9cd53444b5ec85b3a66ff4ca8b2aa69b228caf8bd01461b553a4c046151d923afe604c2f9b07aed9b75932968c83804407,0x197b137bbd7250888a5908b7ad9b246647ef28944beb323747ef4405f737d3c99cb0432051d51f5081e69ff00554bee6352cf4eca10c3f957715cb578447c4f3ba1c93b906be67be8c5aa66f486e7b6446ca631559bfeb8218ba0866c4ef27fd10bd7b9cc9ee65eaed10b2dd3c76eb5d6ed8c407,
    531,519,519,519,585,519,519,519,519,519,519,531,
    519,519,519,519,519,519,531,519,519,519,519,519,
    519,0x2686fce3a8deb0aab3b08e38ebd03886a5ed4dee90a2345862ff54025c50dad84d72f9d5ddc8ce70f1073cf2ae60d50f823adfd22ffe1b6cf669ac4b6a2fab7954c58c4f01ce2c5d6a8753650848bef3447a7ac172295073431856b082ce7d807e39c673b052fe9cc12be43be60408cc10dce0f654407,519,519,519,519,519,519,585,519,519,519,
    519,519,519,0x1482afb67f558bf4480f8138e82bb7902ba1bf0cc864b02510f260dfd1236410a09f0f9807af2773fe15132cd20836d8f0de9bf8998a80b8ca51d794a2ef103372b7e974ea920e997ae3ecb29767c2f2ff4ba8df954197420b3efa0e3c719c2b1da9e4d4b5eeb2a4231fd3761a8a712bc9bcffab9a074407,519,519,519,553,559,0x22916e548cd09ac6434b1a53390bdeb9c061018ef1d656103e884608ad5fe4bea8a34ed6d016b4f28cab47bf6d19904dbd387b11b83568b6e474180075fc02c0568d2400d334a0e47a0d5fb3a9712528075a1e649f2fd6ed50361bb54897c52f4b03cb9488a72ba472f0443743be589a1169796c75be5c407,0x3bdc7886e3e3207c3d7ccff62ac5c95aabc2a290c121f868d0aa73359366d8fdd6de733216fda3696229288f8f305a5ae3f118f22ec13c602f18479acd39b84875f0b1dacce7dcfdb9a3974c9da1ee03dc87339658affe92a96f9f79d57229ee64b72222b1c26952f38b90eb926ba5ac335c66c5a424c8407,529,
    0x7f497807df48bd4965e80eb98b37846ef5666bcf478cb451eb788c796888bab10e5120a369f11bbd7571e7e2e7a92350732a2c096a59e4ab4c5be261312c9c03f8525ee6aea3e29c2844b475477c33c607,619,519,519,519,0xaeb5d92630afff82a178320bf658d02c40fde41605b09ad7a77db12e69e456fd4fe589676bc2f5c99d245a9d7523e128897f6f0591fc736be389c9521ac232df7f0cbca8ea5f969cd97f8ec4a10573c82660ad0e01777f61d9d9975301eb0548963a12abd85fa5b2ea684dd25f7156a6eba54818feebd6c407,519,519,519,519,519,519,
    933,519,519,519,519,519,519,553,519,519,519,519,
    519,519,559,519,519,519,519,519,519,529,519,519,
    519,519,519,519,529,519,519,519,529,529,529,529,
    529,529,529,519,519,519,529,519,519,519,519,519,
    519,529,519,519,519,519,519,519,0x28fa7e31548603369b05aff01bfd43613ef8ba31567b7e09ae5dceaded5f85d9cb7cc1766e14c6816da6c7a406b8c7c163a0d655fe30ac1c11b47bd4d8924e763d54ff336dd11cd08c0497264785fc9806f3dd689ceec2c11fabddf3f8343b37e7aa183487e14741d9fb81eba54f5e5fc055bc3677a1e0a009b8a70db4e4407,519,519,519,
    0x170844322f2cc94b1275addce62d026c86bf77bc5f932fe6eeea7553901cc65674ed72ff9460e98c6a7f0118ed84e8900ceafcea61cca76131772692db225fd9635ad463f00cb185a9a5f15725f07f4a87926b97d37e851772f38316728eb2cd6c22fd0b21ebf60198e5cee280b3abf89be5875c14471a19bee93187730c8407,559,0x4511dda42f68c38c36232d8bd2778aaaf74a0b9d9e68c1225dacb218ed44c6751e2d4c997ddd0d556ddbaa5d285f19667af7a9746d08cfbaa35499d745621ad581bdd33880d897a2088be01957f1227c7961761aabeef5995833136d42f773b2fdacf32f66c89bf0f73521d76c5e10e756444a152a3012bf663e2de6316ec407,531,0xcf20d680d283e08caacc551259fc3df3825a523d518fb960ce2a9dd09a5538f419dfdfa0c8408666a3e4d963ec32d66db3856ef117d88a8c384b6ee31213a7e63ad43b83bbb1ed40a336f03237bbc72aade599f93ed5fa481f3db4dfd90a3730ca7fe817a053a22de235a9d9299ef079b25d89c458539b1318048fdf8b68c407,553,529,0x433a3bb1c2963b106dc06365c178dc920bab64b9ef82466b553166860a52cd55bbd2292090592fe798f59e23fce3ee46445dcda3e97e5eed53b690815bf6daeb1b9d72809b6b59f47e2c8ad3b3afc9ab605054af3bcf5c31d427053fb3184e678480f74ed213cede11ba58597e44d6ce4291eb9cbddad4ab8d5c203c4bd390407,0x746b2f6f5ec6d0ff1a07ce0f8d9939469752464d2ec0f9f32656c55d04e14393de078fc370cbd3c1eeebc5796f2ad5431b1319cd163ac66e27fc010cd25d6daa7164db760ac9e8e099a826610baf43fa916db50d3e02e4a89b83d0a91d7fd9936b00d7a18bde5f063912eef49db11c51292bb6e65dba7df1abfd3f335e3a20407,0xc99a9294593c3cce7aea86f6dc41b7dd65da5770e862e4fc886b1b5fa8120633c99f1b8362d135c5c17fe3bd49a72bf8af16f26bf3ad94b5837827572b728ee5b2b6cfd90fcde835d89a4bd178e51ddac28faa50085cfb4789cfa5d2ee5403d1cb01bd0ed606f76c988750863fc90adf43e042b1eca1f93c92eeb6e3edc828407,0x4eb48509c2a26a5d00ba448eb479c33bb9028f04daf7d52f7e2f5388400901164d3d64061f223e6becef3e46cba019cd5a3a64d53d079ff0a7360acf4883f781613dcce325d636916cd5d43479d240a6aab064ffd0607,0x25c93744f2e672a34237bccd2267a505c2ba81098141724f45e9c494afa92333d78baa2cba33b24675bb63fb16dd5b82f2329231f2bf612e62780daebf162ccabec50fcb5a217d17b2388f0b39ebc89963f3ee4c072aa3991fea210fd70da471c2fab7fcc7d63bb377711181e40fcb6d14b823c8eaf9091f07c0054af663600407,
    529,531,0xc43a3803aa94c3ee157474330ee3707134f12d3b7a5ae7046604dbfd2ed12a139c011b07487ff33cd2791733a3bdfedf0214765bbe7d59a60a2fadec1cf5782653ef4936f12f4a787cc04ab3a75eb67474aa4e981ee53260b9ac1725ed87180c4c7aa2315672fe1d8a55b78d6160056307e4dfc25e813c3a725977d9b16e484407,0x153cf5817bcb1ead76b80cbba77f78f30f49858c367f7c109042be773c9c3746bfccb1c200e081ae2f8bd9560898475a4cd8909270c251d63e528e56669d666b64c9208a7eb93bc5186e6b2b48aa723354be6218b0294871199696a9e2e790c1a1c55f2b8f0f5be70e467be90a114690faefbce5b4e4781b8803908ad5c78ff4407,921,0x3fcafeecb43c7adce222ee1cabecc5670db354576113fcca15afb2f094b5aecc6d93dfa85029dc266dac8f2a09cea0b6705d0cb5500fb1ec7606a979bb5f74ff93c6a8d891255277602e454a5f34672d2bec809db3c607,559,0xbefec0fa6ec34ac63981c055b77cbef7ca5123182fab525060b249f3c2dfcbd00ae1344dfb067cbc459f0be08b8415850428d7db6317122ffe0aea38da4a392650de73f4d7292f69ad61e2e63aa010b930c2fda1c2995d24ebaea255426714be13415859af86a8cd450361722da581ae0f2db6f301e849cbb3de0883abb66060407,789,553,531,529,
    0x33b4d705d33f6699677f3d0dbf4ff3e405dc80abc541ff9717cd22b4824117934fcd20d5f58b584d3447783e175e43c1bf9931a17ddd1d253baf6da64e1ce9ec63b44ff770df8b732eb5c45656e699b0e6d6679b2924603,555,585,0x3c56c660b578231a25c6b9f4e9004afcd50f6bf469b9dc741f756bc12199a073c75ae1499f21a53fdd6cbbe749d74c264c3b3d6ba50dc5d2b01e1e01b1db7f8ac8ccd03068475b6833d4fa9a34360031f15c8538d0e79f05c0af2534e57c2e517a66fdd3077a3a2b47c82dc2289f46061f087d93a40bd905a46e3b0a559ea5b318407,643,529,585,703,531,0x65b4795cd554337c22cf3829059e979fcb0194ddac598d3bcdc89973f70a7626d82d38e62206d3ca39711967362ef61d47369348d88a93aaae54a810b4b6a55b38386e5050e190f594b50183cd9d91012a83e14d3f250513e81445b317502a8ed91699b2492b92687362be4a021e796fec32ba0fb1b472d03ac3403bfd9466bfa78407,0xb01fe067cb669c12286f98d8cfbf0117cbf073c6a9b5363490edb459b688c954dee298c1307fd67cb8436af90cb7e77b3ef09909c23ee29e7b36361dd180b464e0b11f236a1b29bfc0abb626edb1c304d4d6290b05758e3eaa6010f765af99fa7172005fe6afad3f1b663190ba8463049fd7c6ac5bc286a11195843944594540b00403,559,
    619,933,0x62fe954f064cd1b0a814368d65ff913928d2e4ff061ff3ab762b0a5bb45eeb4e658e0f3cb42e2c5ea23783803d8f1a89a0e7f724cc4832783ea2aec842800b02d94601ef7d29e04efa0d8226ceb94cf97a8a9c5d48b7eee5062c35580a262da6c6484f730645ddb570fa943806d738f49b135e1bd4ee58423a7cf45f79bb8fe3e644429,553,529,531,553,553,553,553,529,553,
    553,519,519,519,553,519,519,519,519,519,519,553,
    519,519,519,519,519,519,553,519,519,519,529,529,
    529,529,529,529,529,519,519,519,529,519,519,519,
    519,519,519,553,519,519,519,519,519,519,585,519,
    519,519,531,585,585,519,585,553,585,585,585,585,
    519,585,585,553,559,625,529,519,625,531,625,519,
    625,519,519,519,625,519,585,531,553,519,625,529,
    625,625,625,555,519,625,625,625,625,625,529,519,
    553,555,531,555,529,555,519,555,553,555,555,555,
    625,519,555,529,555,555,555,555,519,529,555,555,
    519,519,519,519,519,519,519,529,531,529,519,529,
    529,529,531,529,515,515,529,515,515,529,529,529,
    519,515,515,529,515,515,529,519,529,529,529,529,
    529,529,519,529,529,529,531,515,515,519,515,515,
    531,519,519,519,515,515,519,515,515,529,529,519,
    529,529,529,529,529,531,519,529,529,529,529,531,
    531,519,531,531,531,519,519,519,531,519,519,519,
    519,519,519,531,519,519,519,519,519,519,529,519,
    519,515,515,519,515,515,519,519,519,519,515,515,
    529,515,515,519,519,519,519,529,519,519,519,519,
    519,519,529,519,515,515,529,515,515,519,529,529,
    529,515,515,529,515,515,529,529,529,529,529,519,
    531,529,529,519,519,519,519,519,519,519,529,529,
    529,519,529,529,529,531,529,529,519,529,529,531,
    529,529,529,519,529,529,529,529,529,529,519,529,
    529,529,529,529,531,519,529,529,529,529,529,529,
    519,529,529,531,519,519,519,519,519,519,519,529,
    529,529,519,531,531,531,531,531,531,519,531,819,
    531,531,531,531,519,531,531,531,529,529,529,519,
    529,531,529,529,529,529,519,531,529,529,529,529,
    529,519,529,529,529,519,531,519,519,519,529,519,
    531,529,529,519,529,529,529,515,515,529,515,515,
    529,529,529,529,515,515,529,515,515,529,529,529,
    519,529,529,529,531,529,529,519,529,529,515,515,
    529,515,515,529,531,531,519,515,515,519,515,515,
    519,0x10fc6690d854bd81db38b623bbe29b1c95db0d9f39716409a144f6764909d93abf760047ac0c9e1ea5c85a280b931af3056593fc290929844f7909bc6d2465bf452707e89d7616cdd6981b1ab6ea7960bbc6667e167ff4bcb928d897f62bacc403558ca98bfc6494605173d284466881a9e124f1025f914cd8fbb8545c37545a68aa5e06d0df756f91cda36b911fea197633c11c7ac17253a86f5a613f526beca0e710272548fbf8aeedef3b84413,531,529,519,531,531,531,531,531,789,519,
    531,531,529,531,531,531,519,531,529,531,531,531,
    531,519,531,531,531,553,531,529,519,531,531,531,
    531,529,531,519,515,515,531,515,515,519,519,519,
    519,515,515,531,515,515,529,531,531,531,0x25f3a9d7abbe7407b9a6fa8dcced841f61336a9f1505945a05b988c7986e3a0a4d1f2fd82e096ce530fe209f3c42f4fa1b94493bb54d73be53269505b872722efb6838f9d1581d8b2f8e97c2e7fe41677664f1bf1a23b963a42cc084800fe7f169cc53b88a9cd2834e5384f4918d25e999b3535263df4debdbeff7f8264835c3b7a8ca37edf8b24589c9422f66ee07afc1b5c497ab5190e8d333107226296d6514d8a687189e3f4a25f8bbed3ac7b54391b84403,531,
    519,531,531,621,585,529,0x17fd61dcf206f3ed7c6c373eb782377760bca5533261c4511fc8a1ac0f14a339126dff0b6b58084400bd6ffb51fc4478a2911763dd8f1fffe8197a8686b0b568e6a76c16cab03401ff69e7a307f7b2db7aab2bf3b5378fc340bd2551e819462ccfdc1975150cc128b99f4584618aeab7c8301825399c6ceab6fffb5b31b5b597b58e9f9d13dc546ffc9a3b3baa86d3ad52cbbcb5bf9b27896f74cc64533f733e49fc2a29992dbabb27600d63ad36912697c3ae000000000000000000000000000000000000000000000000000000000000000428b34cd92ad937fd7aee16316a8da3876e00f6a0fcaedee0c08b378f81c4e4254260f4ad0548fead64dd71ab274c751b31a9ea90c8a166e921982581f1752161f9d630a9f843b0bd3c1fed7276b626c866b7dc9dc8f62bc1245e25f1d9fb83586b89ccee4e0df76f4d82f6c69a2fe867af27c9b753d61a00000000000000000000000000000005c4a75e787367ef6d551ddca428eb288cc18646edec5a55a8a54ecd4e1bf4ec4ac46b93f5421c17d45284529ab1fabaf9911a5550571f3edfed3fca0c03,515,515,585,515,515,
    703,555,519,745,515,515,529,515,515,519,529,529,
    529,529,529,529,519,529,529,529,519,519,519,519,
    519,519,519,529,0x1866589aafb4d1d235e3212252c16696b6515afb746dee57ee099885c2002e4138fcc14dd7bb1e0b9939f259a5486b94d5c9966c192b5130c98239b19b054c21693012216611d808a6ca03,585,519,619,0x33aa6b001223210b07849ebfa23fb0fd321bed6da6861a5d019f847bdfa083a83bf01261dd3f967b1bbec6a25fbc7e135609acf5429235b00dfef711da13f6509319456aefe11930e96cdc2fb80fed415a5650a3ca310deead45131a02531514c3d7b5a9c10d241c9698cc9490a0f5c5b7f0737d9b2ed7d528baf2dddcd8948caca5001109f2745043d2d74324868a66af87b50234ddde1700374a2df11f8cdb69050580beac485e40e3e5ba17ac924d21affe7e7635e8000000000000000000000000000000000000000000000000e603280c6bf60a0dbe565d1f8f1a91ee8ef9afde0efc7c56a98020a6de72ea372d81d856d79265a7ed77212af99ff9c6ee995ebd9ddf8bca525b625accf3b5aac8b61d1127e65c3022b8a49e6a503e375cd9fba33ba8dbd2e8e4614803,529,789,0x218b530cbc32b725ed8c3be236df6bc51c75531b43643669ffb64560b850319b0ab974b0e5bbf201310868d17c17425372baa3f1dacf8e9a44a9c33075b79af225f15975e05ce276d9192d7654f315d1f15a87fccaeead3adac8a125732503227aae3dc1256f9eb23a823c5deb540d2863a19234a1b7e831c40467996560d682a1ed88985f45495605da3606587caf4c5ef44c1bc581ed187f12d0116b4b9ebdd6696abb5ddbf168b4baba1d7639fec761e281bfbf19db80000000000000000000000000000000000000000000000020c35559d0f4f5c2db0a543331d270730a16036ac58c6243b79a35c9eb679423d99fb29263da3e9b6532f417630734ec007c6723a3abb332bb95416aa31ee73e4c3f7ac3cca0111046e0f6663dfaaa3c7ee4a6abfa61813367dffa7c803,
    0x8d72479f64bc575a8fcc7089097b7250366769b66c15c8cac6f2474b0619fcec8c60fe6017a2f9826678807c74956a0fe3a0a32ea196f1d721270c312fe9b1027be0b6088c1e51df158a03,519,711,553,0x1548fa94618d940541c8b16c5c1d2b043d65e8801f5dce07ca8765db298d080585ab7e6704e8ac60e098a563793561a24d0abf5ea457bc4bde6a2ce0e206b42071192245860d781d62a4a03,0x1a8398775744fd6bd490acb037266c3cd821c7da49064c4deac58b5a7a999bb159eac3fa3141cd9293b24f111d49a5f9950ddec6282a9251fbd2b0b6bb3abf8a342f13d572c7f3a11e8ca03,559,531,519,0xfe6223dc2857e5989ed1c3b6a2084b85955a95b40507fa39220b83762ab39725fc46b51af43004c762f47a52afa1f85bf46695520d1a9e4799beeb2352531cd38fad3912f8bafe2cad17769547193956c7387cd803ccf295a97f8fc071aa42b2e69cb63224d3660a0671be0ef0c988ed4d5086eb0520d3e4d66cf03633083cbabf6775efb75b8025a91ec3a51b027175c6154cb5c1a37d59bb8335a7b6e474ee5ae0aa102d2d9a78956e3b4ea93206f25a2152c03cc52dd000000000000000000000000000000000000000000000000000000000000000003fbaf356d838b8a4aea559688c61913aabf7c4a2ae9cf815d571791a8a02e402fc1f88c3f844f5ae209919cd6e8543d1cef7c520fb52327033bb099a3a91ae7663433504bebb2f3c38326ea1dea5f9284c79f41e020390b05dfbea78bfc25fb0094baac5052101c73392570a385696e8097ec239f99e3c5d2c131400000000000000000000000000000000ff75c159e33b7e7f4d838d7820459d99573fd73a053297fe3dfdc798a441b479a3f0deddc6b6ff59ca005719f97014f1d6be40d92a5322fbbc2fc0a4924c03,0x6e22ec7634265e107190d04055d91aa59a61721b724d1991830d96299861546d1a40b17ef9d1c202962ad55eec16673c5a950b4d0e3b658f72d84d5abb50081c466b48debcab954f6143d0b3444f3b76c00686456bf0597ecb3134489833551f09dcb4ec2b137407b04cfd036a10c51f5e8dee3dcb62fdd1b802bac88e783aeafb648c3577690965365d35ae05335f8cffa51efc73cb7356a8128f51260efbb68cbcaeed9d617e3790d8ca51d4c8b73eb8f23841cb50527900000000000000000000000000000000000000000000000000000000000000000b7d03e6c664b871e98ba2394dc38f171cde8f47f763eb501f5268f8456207bb7a930b9b17b153097c1e576a5c247c7858a71907e01972974f72202d0dd9b17f8a4177579e182919965350d555b87bc902ec98ca972f7921f221a19370990416adf5e90042e031a57edd50e015dfbd05ec62c8aa21c9ad43ef79ae80000000000000000000000000000000132c70feb859ee66ca6822663f3e63379a407e10cf3b5fe3e6334c3ae58090ff045e4ddeb6d7bb15b342bcf89b6792d3615a7540866f5bf5a59dbc518d24c03,553,
    519,519,519,0x1aced22d655d6b1c826d3eacd1169d1a766ab3280e296bc3dee03693a1f755bc1da9d83872c024e3a7c44cb8d0c961a5316963829cae2db67ca11b079bf60a35d2ddd09ef497155f2a8e195ffd3d3fda3706d365b1531452389916742e7e992cfa531d4cf164f092b79411f99039feba4626d05436b2d46c43d09b0f86482b91dec890efd704505aa2182bcb51936a37f8d41aa5d66513d2a11f05b8869f166027280acf7d2efc0914746d3ef42c9beb4c4da1c613f43af8bc407,519,519,519,519,519,519,0x4e481fd0296c33ba4022bafc71393902cd4122db03d3a843668afae1d1b6875c57ac810ce711cb772f3aa9c8fe0ffa7e0f2c20a4103d0ed5c75f94b7d161eab936b082d6576a40523253bb0b259e8a3a1a0f847bc32bd8ca50515dc61fcd50922a7091fee2afe17251d9eb257871078ac8ee06590c519b24a412ba6476b928916a22232432e444604ec130fd2fc44a95faf250285c1589660e2741d0cf0bfa26b9981bfd8727e4a5c393194c697de4313b798247c65477f6354407,519,
    519,519,519,519,519,585,519,519,519,519,519,519,
    531,519,519,519,519,519,519,531,519,519,519,519,
    519,519,559,519,519,519,519,519,519,559,519,519,
    519,559,559,559,519,529,559,559,553,559,559,519,
    529,529,529,529,529,529,519,529,529,529,519,519,
    519,519,519,519,519,0xa31b287586301ade195c9b1bdf2f8e135ee58c3bf2e545d3ae7327c9d33a07db024c06f4128194d542d29f7b6df15373922f835c4dcce6698a25b82060bb999fdcb03a6c3355c6686880100b04a03,0x23e9e828b15626cf1efb3cbdfa9c9ba294c43b9e5e39fec6b9932c8af6bf751c8177698d8519b998ee40f33ed4067100d6305db529d1b3bfcb20db6993ccb76a560987bc0336720793177efc4977644296af4510b6964a15d339917f9ef4183549e2b66d2bdde24e22c237c81d75e4e37562ef0d9cf5f9f906791be7a158dfc5806f64907b6f8569f1bb0c4c93072471690fa354a8dfcb459d8c7ad5830da4920f3e7658f03a1c75f23d8fe9f8738c469308d110987594dba1c246eff89e220680000000000000000000000000000000000000000000000000000000000000000000db6f098fa736f278ed1891f537a6fcf7a7f1ea44c825f90d8b168af4b0b4decdf067ce32db2e8613be96232c5a6428abafd4738ccd512acca02f80a9c8c3329894ebdc33fadca1b98b2d11704d5ff8fea55849972fc438ce333f8dce7f47cf19911318dcdd26e52ee9f99cc725a39e05a9e79259818480df43b3c76eb1af4c3a00000000000000000000000000000000029e5f8d87cf38b86da0fd854b82a1d018b9bfcdf2aac34e68c09976454755384f9ef7f30fb64b6d9f3873ed73b49bfaf2c3185adfbdb54a374e14157ff91cd418c03,703,519,529,555,0x117bd52b16b965c13c42c60f225aecc4b4b2df4c607e9ec7c58f38c15d2240f7c03815c8392372288b5898c75418524add04d735ee7f444496a58a9f5992bbdb7fbf5ba7b40087775f19e66441a1bf643458847ccf6929a87f831c26ed19598251476019c40bfc5b7c0123b6a8dc1c72a3ff645e7f03c1b4ecb6ee989be21cc1b02825b18605f901ed3aadadfaa9c99bd43e43b1e7a54c2b49a4aa51cafbf2d3743739d2a788cb83bbe02a0ffdd5dbb4da4c57ad7c429203b5e72f8dd1c2285738403,
    0xf6bc67fcc61a2896fab6b1b3b093ff6ac0e6ba91765b0697f8869490e7b00e412ee473aeb94d91358e3ca8f71be8c59018c33cc17aa6777bf9bfa2ec0286d2c5d99cc7bcb6d63aec4414167a146ed0497f3f70a85a73fb98a6cd469ec29a6f5acac7b75f6efb8557181ff00207d70907f2f7dc76b0201d723e3b80bfb116e6c90603,0x34700c9500995e6f23860593bac9d55b3c2bf55d8123bb3b2e40848029844cddae808409cd915c7df0c0653b81639d57c1024621ff5ad99e0dd29ae891ab0cbe8719914e1517a1d8eb91d285aab623540bfc06ede91d126cceb1737b52e5f44bcf6283c1d6e6fa249ddca6fddb816635b06ac42b51efe3577709429f51b0700c702af243a2e4d5ae7671c9b3837bbf0cebbc10f502b07891d5a922b17d335caa98747552189a84eee726fbf9c5334807052e59501f0a8649c6717ae927b52bb5b8403,933,519,559,553,531,0x586baae2ef3bb280f3a5a63b8592c91cc82d14361272c6107001d65d3cdb180150b6c5e1c3811d62c2f902259c5a460be18d9cc53b8d16c0066541746e72eec0521ce90366f854751b6a34c17027ada39304d5ef8426e4d6a9a2506f29468623f243f8dc7c3679c31c58ade2b024f990d9b1fbe1baa75c3f457ddc014182884bcc7def3e1ce60ec90c9d6d8ed1905ecb32a98e25d811304b5597072cb4a02f0c2a380310b79521a7253dcf741f033b695e0a3458ebb1b08da78421eac5a117c2028403,0x99211c2e374c73fda177e389cfdb8cede4e952eb1467c60426b35de86da93b977dca33b8de10d90e7bd212fe1918989832fd4bacd977cb31c11c2434b1183455a2e6b2b1cb8a2f7c6ffa8a9faa9913840980f8ecf0da3d9ffd8670b427045f9888d3fed9efb76d27b702663eeedabc9fa0a4c0528a62ab6c4c9c8713e6284a038711e21eb759a065c035742365a06dabc5e9db80732595718c25c51052a4e1e63ea5832d457e55c5f6f30afde776db238af0c9ba4907b753c473399eb5f873f0854403,0x1a00c02e71b55ec98001625ccd8c0c2c14e3d3621f369bc345b3649674efcc1172cca4a524662307560c2c6ada48f5282debbb259bb367a8fc55f9e2f29edd573c7a1af8272cf9dd6fd6b2921cee039816ffb247d3afdb0ef824a3c85c5c773f48ffbaef98cf67fe86eeaa1ad9d3844a19314a439592fcb07d6f2c1f57ef8d785cc603,519,585,
    0x4dfd2672d2c61aa6ae042a46e69ff287e3b58ab12348bdb7d1be1d3fcb93b746fa07eb6565ed6e048ccb5ee3b319d54b29d8cc2eddf2eb09a66bc9bf5adceb5b848004b52fbc5278082adf7df2b3307d5e8153932aab9f4296158f3fa7319f44c4861dbe419ce2d6a4e4ab26c04919d7c1434f5972c425f9f6de4c926dc2c0c2fe0603,553,529,531,0x15152d0ea562b0597fe7c1de27e85e3f2e5b220b7d4410a80518204a6d28616ec018ef86044438944c7f3c11b02906263331fb2888e6cdc77e7abf5957d7e9c0301d060d610499c22d8e60eeda0a4e66dd44e660e92d402fc97fcaf6175c55cfbe6ba417ffcfbfe78caf176801d86158b73f8241e3287da23962f0b264093583d8d0603,519,819,0x3f3b67fc7ef71ed805019be3e2495c58e387af318d00251530f17d68c81948e06f75ba04d6004cc7891af91fab1024d72e9dbe407e62143744087b682b2754b42dd0844a3a20fb457c6f657d00aa18e4629c00a60bee5d92e1af73b26eea9fe5e4411283a7d6ee4e5e078e068ee43999c079302aa00524ff54c4f6f3257fc072929c603,529,559,555,0x11ab02fe37dede225fb28009cf94ea07dbfbcd0778b33935bef3781aca9f693a2e2306af7c604eaa36ec6a6c4602e8ca70c7102e7738a0d6e4ba710d2d3df7071fecac5d3542cc8ed67d10696fdeb1fd05e114f6f8985e9fddc8513111c36e422c270ec957fcc67348e70b274d4162f83478f418868b9c5388c72a5633427bd1691984585d2d7f2b878023f7c7966e7075f6360b5d5fd12d3326a5aff16a4e2664dd73cae9fc5f269a84cd78fd6b2dd16416ab649b12b576fe7b00ec2b66d584938e2a80000000000000000000000000000000000000000000000000017c713d332a762efd605f252d702f0a4b8d0bbc576155b5ec65629867a9451e6ff5e2f0d85512a2681cc72459b5c6f2f9829f54c377cb47507192f1f3e6cc08459f77cf3e859fc0502fedc9592848c39c0b31642427d08fe20c91bcc3cdb37a9dca8803,
    519,531,643,0x49ef35b405472a7ff20fb1481e5cbc890e7e77901eced168d496e61187e8fdc078484b81f188d9b0e297941e5cee2af4c7f1b96a952bc50caff8e23918aef65f4c86029529af3cd485e3f88ae5b3484e6d1a21dfa89acbfe14acd98b0177ed901e557ffde8eca6b902ff4c52d2ba0271b9c9d2e6a0fc4c38bf2a5b4499df183a632c8603,0x899f0bf326894f9abc84a3b5413ed0e29323bd3225fdfd14583828b66ad94d95bb51f3a80dbbfd056ca978917591f7e64b4961bbb7e37a17bceadd547bb090ad66f723417c2b05c52c6592ebad077d0e176fbb9b304e0ac1fb5938d4328da83996c3a90867154f178ba303c7bc256f5ed5ffbdf5bbc8fc7f0030728f80c8901fc7c71f2d172ba127ac1483156eac6f4f2e66e7d50dd241d0a95f8ee558538f0163a6c9ebcb04cb522111985f7e4768fbbcaf33e6fdae1f60bbfcd390c14b76bed45cdb0403,951,553,519,0x1cd2cbed9056c865c59d8b6da305a27dd3a38f9a72221c37ab8d5ca4b771970bb702d159714d3305895aa8774fc589bf842304a773e7fe22a55576f8d6fcab13a6b41a0c960c610400916b14507e7e50e60f87682095b1fb5d09b2424ea91c73aaeea09dd867f57524341fc1df94cbabd406da65c50faf686bae79aee1e62698e81420603,0x104bb487a9558f2621b54ae56f1684e737e054cc4dea2b6b4b472afe54298ad9b4abfa875c3c93afa235bec21b202741694a9fb82cf11ceda8cbe0ef55b0f40efe57a411b191d8c403b3b078b6b6a4a03,531,519,
    519,519,519,519,519,519,0x92b3d1253d0ed4d5fb7fe3ff517bc8c1aa0fcdbc63260371cf1bfb08db425fadfa672cb06fdb1c8291d0704c39ba4d9811aaacedaadf66d02fb27e8ee5db310ecc87ad8350f1ae056a888f5d678e3d4e39538651244438388c3151b15d09a9cb25903e8527041f97413d799de7c65fbe045a19e1f4708a9f0af19ee42c12d3b5cd4d8956c0b370ad4f1a7295f1338eb445a0d10d6ca4f2ef306d1cfa0311f4d6fefa41f7e4faf54d4ee270424c6d8a816967b6ab54b5fa169a530eca00efcc7255fb84326000000000000000000000000000000000000000000000000000000000000000000000230bb37b4936be5dab507230c9470d1af463db4301b45cbcb8d122ed9464a7c0f0cf655e9dc6a44732e0c5aa692319c6cf198a69248c8e052302815c98a3383a785e5f3cefa33705acc72f5143ed1faafb1a61a936b450a61e374de6125f344bf0715123d69810bb3959b1772ef52554749d626b21a2e4564166f6bcdfa8e27ecbf143e000000000000000000000000000000000042f9fb69e446c221b5ea6b5523fcd2f7ba78cb3ed70685ca8c1f6f5bc40fe79a8579bc063a1ac1d715c5bfd8fd03aeaecda6cf10a003addeedc78017bb818780c0a8c03,585,531,519,553,0x8ed6dc9b5b05c4c50359e2353144202ff7d498593af4cdfecc61ef9dbce1a295a9157baf7671a86e722e2988e7e67b31935283dcfa2eeb1e2b8211ba8bc02e4d674591a140cfacd90b88adfea88a8de41b3a8f2cc060fa41efe7a346e89a0c706f2d14a26679b3eeb66100d0ec87ab2c96ab0a9b4bd7ba4759ad348160b5d18df173eec9c5804dc7bc883a2243a4677825c3418e45d126302c8b14c45f7f3ac2afbb51ecffb7cfbfc226ed09cb18ba145aac353862aa337d4d8cdc70f44fedf97f8e309fb90000000000000000000000000000000000000000000000000000439badab48e084ff64b265b5d13a758422e8812ff624d2b27c9b2817a7e761c7d4ef5c1992ba87253ef4b432e128af73ed33a6febb7c7eba0e01cfc5a10533bb16568f4ddf5a59392a75473fb0e5fc3bb3599ed420281f778ceec34bba43c46075dd88803,
    529,0x223a947dadd2781c1b8fbebb0e9f1fb96b4175f305a810dd7669366158e6db0b35eb55382733fc790480e7964f6cfb14f6021096afc20d90aa93b158121e80f1a327eb480bbc695aac82316546ea914a03,0x2aa3452986f3c9e352ebb769b07fcfd618f778f0151c1c6632fb0ecb7b8029bb94489e96451b217f1d2a7a1385b28463482f83be14629b797e8a0014ee7f3ed34af3fb927d5fb9cc3ee4739ef2620aca03,559,519,531,529,0x1ff3588449813bf17ce99a8b4d78282652c32d58e295dd62f89e71d2b4b5c5ee272bab6db62214057392e044e76265cd70403ea85099e89e47c588e1f027b2faaf65d4f6d960f0f4d098e87c4c8eb7c2d22e4053161002abd426fec8a21a93f74f19e3f69d1114c665e21fc2c30d4e166db6a1dd50cad6ff1de3c7b48d0629ac6be51a0d0603,805,0x10ed51c3b45f49ad96af07eafa400db8234cb0b14bfffb952c1eecebd5029a7e544c14afb12441aa363522553eec2d514abd7e45e3bb20c526c9a48eca8ad33609e82dc83d77da442bb3750f25028cb53d61076e219ea01ca8cdb0e6a8014e98c53c252528db3c6d781378fca1bb6fb19fc163cd14e8984b2f6aa5fddd0eb16317e53ac6142c5570b1f13d2bdf0b02a2456ed662df0346bb56da62edbb29ca778f1825f452d3328eca4666159e82710f57074323a683441f615ed15892ad0465cb54b9b6e1ecc000000000000000000000000000000000000000000000000000041d3f4b9d8bf668b3e16a3275e8481c61b725dee6c068ddd2c97a4ebe6a976a63ea58c8bbb83625ee707ee128da98586858949851420f427a5e68cf987f981ddc2b76dc9128a8883f87e41c62925c029398c02225cd6d8a7d5c47e503834283da0052bc803,0x3aa12fa23d8008cf05d84d725bc86f15472bd1619d019078604da54c6747443f61bfaba1407aa5520d61aea6d6438b44a373cae9405dc3e1d3f396a39bc1d7dc7fe348001b56e4a8c4a86663d72010d0bf27c9589bc8d63b79a84417e0514f2d9636a8b7e25c76c226a21ce346f2abf1a434eba4d9784ef8914e8adb706973742fe3022dac388fa3c224c6bcd637f4b31031dfc9407f9f6137dc365a35c743f4de3fc038aa81faa31655b6e9fec0a93a9fe61e2625cce78f6b793d189ab57d29ded4c038f3718000000000000000000000000000000000000000000000000000056a109b27cd7be3d5594bbdd9d77a417b69fc6a32270ce6733b32a128ea4214f7ca7462592e2bfe0af3070be11d60c43c3100c60b9f1476fc3f29f0496e8ef8f4a25b051f51d91678e43e1e50a0886254803e4d92d8c2303eb70a19a3636a0893cc48e8803,519,
    619,0x11f6964f3263f9a291c4b1a40c139118904f6aa99e4b1d8f01eb5fcb4027d09d67c8ee5239f9df39b4e97cf4959830275f44b2a245d2e2d36a85fd945a11e25e2e3aa58f24e57412553bfb8c1693e8431083f480e200e475ae63f9843591c745cd5da632e9a8a4cb3efa2dad838bf1e73954c318180dc9f96fb4fc479e17051f57e2341c28603,0x19e7c2846f4513e58a3371b07c9c6f504e66bc3d6ffe5b9a2481d5a1cc63700a7d6297a0b835e1e6f72eb943030e6ece77b409a61c2ea70591510e47ea6d4a123481b8dbff394d861706aa8f1ac5ef003d615295c47a57fc4815fd38a99bbd153a1a0448138d2ca3cb8915d79c074d6dae28a3469739d0bcee7eb3394ae4d81210a1327758603,531,553,529,519,553,553,553,553,529,
    531,519,553,553,553,553,553,553,519,553,529,553,
    519,553,519,519,519,553,519,531,553,553,519,553,
    553,553,553,529,553,519,553,553,745,529,979,585,
    519,0x9b876b1766d2b29699d9e22324fa0ad66fd6b0097647b13233a77b807eca4acf63a7418529d03460cb7431eebf969b123de0673993244ea1620abc911f4d5a826f78fc7e6fb5909dad2869e7cca8dfdb8b8476e55b99bb11261e9c88e9e0341feb9b2f25133ad3d7b44b357de087e21c5431d376ba0d60924ab9fe03624c1dfab63e4612b5069f027c4f254f6f2e5f1bb752c1cefd4ef933218bcd5afe550a8b5021d435f2634c0646c2d9f99e63942f5618453a5b7e7695fdfeda2d11a09380586f74515773f9c6adcfdd0403,531,585,553,619,913,519,529,0x35ae33ee62c32ecf16620d1ecacf3e3e7d46a38728a9090205515b9d4ab76ae6293b8a06d1e34691c05640da47b83cfe473f9a8cec9a9a06be9a21cb778e3736daf00a5ad2a7b4b0ddbc369accb2c853d818d8f252b7b3b6e4f03d63007291f0b8aca8cb776e56f81af41d7501eb5b13a4033559c46e9bfb0f39fcf0ce4b6457ca8567cb935d597d4603,0x55244a519bca25a45657ee82bea9210a0aa6cf5f002033ab6cc358bca4d510b813f23b99bd7d871184d48d85a94c2a7588b5e07affb0415ae0a80e9fc20f69ca5ad64a11e7b5cbb9db1adea47b2414f708c378224f15c2ba6915a03401a35c4907c3d97a87cb64ac9a202af36cbfea7697603e7d0f92be59c4085a122b867f16272cc1dacb2f759f65aebd1a110d239bb328b9e6c360c387cd12e7f645c61cd6aafc613b4c5298daa33376792911dbc8a0ac186bfd36734f4d002c3d3d00fd286532e10860e2ff8061d37db70403,913,
    531,0xf16f24fd404cad073e6da655bcece365f06fe73398e8659dc83f0c93e88ee22ec0548764db2677f70da6925abe876fb264290b7a6525ac45bec40fc11898df84346d7fbb14f05d8292df97fd8fba2b0ff3f0a03,519,703,0x1d2ab23211f28265b435b144d7d8c8373394e032336d803071db0a64c84b50e13225332c29c475ae068909fbdd3f917c0ed3ae63211d2e0d0cdda76e0fbfec8507234c9646830a24ea9b3dd979b68dbb9de98a03,531,531,531,531,519,531,531,
    531,519,531,519,519,519,531,519,531,531,531,519,
    0x9383d38a1f4fe67c34fec4fe20a68fe5a9c8c26a29763bd07298faa7989abed08fff8ec4966651ba2bafc7e89544b547ae79c38bf0ae4d6ba69184c9138070d908ff38cfaa9896e40bfef965ad180c479a7548a03,559,0xc18798106cdd9c3a14908fdcfcc33176e4134873d11bb7b7e7451fb6c59f6c216109042eb65f2f878929e4ed0a6b0eb761e433034e75e665d18b1f51f1f02690969f3d8d75890eaadf06d83c1ce3a89cb4a3a5a419c375bcc022714a22a5010e044c46475768f31cfbb31d96ba7f7bf7cf16a965a50b4fd764c7f261aea14ae67e081e84abf052d352c236396d7fffb65468ca4c4632f1d45f8cb2193417412b8bc4f06c68b3278903d79e6f8cfea8a51b9482a040f6c6a109088aae53d5959653c6919c62db1d2613ade8dab620e00000000000000000000000000000000000000000000000000000002758ff624528e358ba368020d9ad7df27fb837c1d0bdf94027fd5794ffafe61a959202dbeeed88542f07f51d65a7f0d5b5c8b822b44b7a516e673e880b272de01baa4d6eb9558bdd75450f85b6300eeaffa61bb2d4b87c2dc623812d61da00ee328e10306b6814e8803,0x11d21e1ce118bbb4d77edd57309292312ad486c5023eed58cb89130f1ad8a71a6373960782bbe249c893a068df3c48ec6a3bc74c8374f3c236f229c2662237c6b845a29b4bd570f8757f4ddd2b5cb81d874e1dca03,531,1015,519,555,585,553,0x52f0045ec22dc3ef60757c80ca57f698c1a2e9cc5a2b8af439589c66552c873067b18e99f5ca9b764e177b3479dbabe8091dfb9fc62af3042cc24fedfe45d4c07e5d0059f870fba686b391634c11d3d6e033b78a03,0x67501f238817e2d216deba0b59820d1c3f51f4b4ff740d1fe186c21e008016078808a0eb1754e2287525b93d480af1428e07ee83ff5b8fb9655b4ccdd4467a9316dca97327fb51aea813947dd17ec001776e6c4a03,
    529,519,531,0xee44431cace09e2a46b9aafb38d879c2fb423ac766d87f8099f4ec0c0b4a6999ad2543044707ba701edcf2e6a98558c9cca5157fd583a340ee7a6baaa18a46d27f3cbc06d9bd5af4cef1eaba4d6790afdd83936900706e0d07161516b84bfa14a0fc636849a72af96fbdd614aca9dc1c834b8d4eb77987e2d196a70367a84e533906211d035252a046253f0d03368521c253735d34894d2b296dabff619118c17bdceebaefc76abf4aa99845893a8f385827590aa46bd14b3fab5c049e999ac4f135105acee6a5a4158f31f9a0da3983000000000000000000000000000000000000000000003e303a1ce84a33b09876553061d128773eca41441e0334c8f693b638e46cfb9f1686c97ee70d4dbffa7590a75322e3c82fcd4e0682490606b843040259a53a5b987724930331ad3bccb4bda151162931f56198000000000000000000000007e2ce5d46a9a40b478ad69e616fca20b156c815aacb4af436adf93d9e556661677bec9010d642494472d403,895,553,529,529,519,529,529,529,
    529,529,529,519,529,529,529,529,529,529,519,789,
    585,711,519,519,519,519,519,519,519,585,529,0x1c8390f284ba80a0e88e662834abb4e8db82f635a81beb6f5cdb1c993845d0b3b1a442754be3cbc2cf5df2637fc134dbf9cf37e340ffbfa2dde5d3290afff2d9132b6e5d72fdf57a6ccd3691c24c7a5de90a5206123b66df42428fd69b5b4c7bea6c001d64e335a7980796428f13350d667d13bfc6709987285e166cbaff355fb0d9278d4919b69b22188d4ec50603,
    519,0xe45624e4ff60d9c6c0345ee4185fff54052ac2ded34ef5b4c533f21f4913f8ba87f8272dd6faf6872d74ced8b8c89497441bf0a5a6b8344bd4135f13712521069a73c0824ea8e1a90a934ea15aefd227d88fcc09620b307b43d3a5241c586453eb6d589caef8952a8b86e49a29ba5cde8fa0cdae931032aa3c6202065f31a7fc6e04346bb10fdf132169af400dadd6b282032d0a7bc3cbdffb52fbd9ffff7669ea8450695e0e31844cf9a3f7de98e1bd0cbe33ba31af79cfb9f782c1de1d61f06df9880a51cefb39b5976e17304e4d12046a7fe00000000000000000000000000000000000000000000000000000000f1c5ddfc9907072c95b778d139de78682b15756a00c26383a661f5681dafea2799474d63f116f658de93354ea3119b242e92ec5a24233ad44be9d370e8abc1b0327eb656637196cb46a45803127d4096ba57f0a587cb2b1ee36536f57aed00fe6e9462628506b673ab08803,553,0x2acd978c72289449b78b59544fc9d77d2f457215fd31eca32102c6a419863a07ae65232a14f9a6cbe599c27c11f2d49384a7545648270bf6675cd9b2a89863261860d025365a0c1fe4805065c9f697e858286e43e5c9233fe6f0d8b981e290d23b0a20d703d0af732f4589347f271f31fe4503cafb4bda3c5e5658e6bdbca36ffd109318c3a8e5651c20d871b8358e620d69abef6ae61d6b7c24473852f8f0a4c5515eb100313624f4cbd421e3be561930a8fc36a4377705269ff438a5636e3293182a99404bd751e40fa90cdb78a3939e2486e2000000000000000000000000000000000000000000000000000000000000000000000000001ed563166a0eb4442433c66749574394070ab2663bc7ca4a5d3b794d14b90d58c328b7b40340e95100c232d45f1cc8d7156db882fb300cf75f035fcef55ac775aa5c5d51ce043251aa18f0d21e391b01c0d7e835265b6265e17e781161c2be4de0246e6328fee70fe7a2f7fa152edaf5ee4bd7eac5c64db7d2a98bf5b4ba164d94001d45e3cebc9de502bcf1b59000000000000000000000000000000000000058d8409939023a9b8a46b71f1f000189ffb6d107912cf1a4cf6869583cc2349e02255d1a3e3b363b0980240fa29892aca1d1ec9155b2a15a2bec32a037432adc715907a9677580c03,531,745,0x6f2ab2660582cf32ab7ccc8b6d20993de5fb2fe4fd58f9b2ad05133b73086c782220a51a18677ef25a2b2dcad6ef6e0e92ad5b07cb0185cb9a843ebb12c455f027e8b47ac420ce52e12bcdf9ee6a9007e71989ab36075119f38f1587ddf1e260c59f9c243e019272cd5f20fc07fec1ffcd2b089dfdb8db4aedc22af92dd602f30b4e719ed934cccff069c906c71a1a1cadd4625160d823dadc48aab386cee8677f579345a9683cfc825533aa1e28d7b64982fcc69f200f2e18942e14658cf3b903b5757a56f51a1965421cac2e769bd7dcf71f10000000000000000000000000000000000000000000000000000000003ba4b6ee5810d2eaf94638b808e9bb77ab5b27a72a2f93edd7a0b67478870fb71b7d361390a78746cb7e4ee7a0d517d68a8b5a369ededff466e5fa963129e5d030753712375a7be7c7799a5802c3bfafd5ab5970332e320aa2c4e13a242879f65c486508003ada2175f18803,519,0x301564f7b448067f850edbfb3a19a6a9b8915d872d71913af604368391686dc63a77b69434a8ffb5d15c41811802e16fe09a042314c2c362c51d2f84753e086d555dc91c52ab7a47e7d7a5855d51e0ef215d8100b1ee299ce3e47279f5560cc3cf763eff1b7c79a87b9d6f493d9f3fd23d50829e173196fd96b3911d81188e5b805b23de3aa64822ceafaf2b5bc4603,529,553,0x240de59dfb2f774c8aa8e26f1e58e7ad1d6b16c783956fa28ff94164206533ab401c51f0a1ff9576bac3de8ad83237347acdc75ee061769d0fefbb6a7b37272d122f06cc437a9f660f1238e0f0176fcc8974fd6f753f1600369be54a8be530d7d629884df3d7cc9f26efb92eec66e7c880a14dce16e70381da3d5a9c1ce406c4dd578a96aec9ef0b90e28fd48a430000000000000000000000000d36df45a4a0786761eea0c0957fd48d3b4f6e2c5f1e79b6fd272b9a429b48cd92eec6ad7ad9b6da17828fe630f5952d203,
    979,0xa2542d11511d9f3d49e056fa69ab7b0a9a8914bbe44123d93715ab1347a5c4775be6a89fdd44f6fcecf02024e72c9f726f0835af2ee11730e90aba7577f3ef18494cd3c520646e5417112d3558a560691eb766f4692c977da2a5fa024cd5441c9fb0eb7ab3a4b253807e514316cd2c53c814f49b0c085963fa886b8e44dab30c28749d36b8bb35324233015bbd4b5ae2e920261f9efbb05ead32d915642cc6ac25f59ec652a27d821d6a37bf89e7bbd51ae3a7b8c03e56fd680ff04fece5cdf632cef3a23cd49cb25e1d4fe24dae92963b69e37228413,519,529,0xb3817b8455c59bc8a513756f571ea467ef3da6ca65e1c02efcae22017ea644d3dd2e5a83717723e11a157d757c2d94efa020415d5bcfba619055b499c105043b9a1ca96a32626e02771f21b76267d449e64a666f5f0a03,559,553,0x88de9e7edeb842586092fea86ed865dfed2568c1f629766d502d3d0e4f17e5f29c451e7d7ae6aca12b375af04e783add9e76287da6f347426bd1093c04398cefa53fc34a0ad9aafe442e3096bb82046a4e332389de8607a53290c2bd59ffa05b8a0efe7beb5ec1df053f76dc4de43206d3a17ff1b3768914e208094423ebb6e973940aa95d793d60472e979849d14d91b155f1e8e6c5c1ce1c0631a87a3d758a6e569861c5e35467c2520117983a47f9d4684ab28b732d02bbdbf014a76c68331aa84619034abc896e93079747aab03ea6f6b891e5c000000000000000000000000000000000000000000000000000000000000000000000000000a8a2eb615f0fbc598df1282deb3c88ef9ce7530a4093caee021d1fa7068d4be6ca1ba628317e194760f7d938d426fec2305d49fce5fed48b49faeb473b88ab32159d2bb8fbe8ab8d8d80cb943b671eb78bd2209ff924908799ebd1a91ec27d7bccb5eaebd16fc6491625d0233eb73a3ee2b710cf69df1b930d55ac375dad53db9a0cce203b6a2144f2b625cf490dc000000000000000000000000000000000000067e3582b52b9ad7a05db0ae3baaa2cb28b9b9b6a6be00a11433ff9cc2de6fcd6f6a14a049d177b8e7b0aaa2b3ea04ad88ee369a2258ffdbd3fa34d8a5e82be78a5a8b7cbdb66134c03,0xed09a34c9a592e63b68a31e8a31fd763e72c91fd783127000df2662a04c6d8da6945f900e9b3d9ec6559381c278857ff79c61ef4f66cfdf50119314e1668e72a3cb8c3b891343f71882a35b533dc1c4109d3868595ecd27641422edd8da19ee54e8cb59e4da9568c9543b76e168e25a45ea566e6292e1892afc8eed2dd4192507b12505ba22d89cd0b1af031b90d0d98bb6f51739d26ec6cd23da8b4f0fcd4314b68af33d68b7e25ddafd8dc4c18bcd7c768a74dd069d446ac63b77f0e7c9ca405ba697f0413158435208e49bcb8d9fb8f49126e922000000000000000000000000000000000000000000000000000000000000000000000000000f3326e64cadede7b11cfd8feee642aa60dbd626068827bdb7edd95a769f28d9ecc8f8f466e2e5ff1427c11a0d975d8459b0dd21c2cb209c380d761b10dd37cf177da7728f057572cbff902f32be8cee22cef6c30eed976163745b8a69ff27839c54901021847c0853e4dd23a93f1a38778641aafd671f62174342a6ac96c5e8118be81d47a5bcbec35336f09e0e0000000000000000000000000000000000000007cc21938bc1f723660c08c822dd082148e57e43d397d1781038547876ac7f774aafa17a63f67bd48f76ad8062193278a0a7d765b64943236a8d1278f3fb756eb210e9bdc222cdd4c03,519,0xb1bcb10b5bf1299560469a8cbb576aba53ea5321d390ad2449d7461b5e6c05ad2f2b74cf119fbbd8e8b552c0decbca73a4a088f58f551fe7ae9f0280b21131ee2560392d7ecdc5d93f622cc32650d3c090a2961a0c15f73d9d21f6d1b6eee3b95972b70977d66267f177e6ae75eab8758d81d69f76d42e8d997868583395a5adcb94668fb4f3828538e554680cde54f94d446acf9a3a9fc5e05614bdee78ee4f994766ed02d907360dd91ab00be2b285bb3417d4e97c72602207399b7b74945fd199a802e9dc51e1053aceb904f8f7cb2c803e003600000000000000000000000000000000000000000000000000000000012daa132d9abd3d8cd2361d296ed894e78a8f64237f68f7b622c235ffe4cd51132855320e12c2b95d64a423bed58fa73f2648f3e3a6f66244eb5cd8d22baec309d36c266c528b0508c93c75c88863c36d8ba914310e7b9e7fc7141679a2b94a9726a1487879a99acdea1788803,531,
    0x410aa9416060446ba02264f0009a0f4bc18aa68289021bbff8aadefd00f869e71bfa3b6f930b6f510f675deb8b7ebe4165c319686366d8e7ec06739d75d475d553c6d930f767853ecb84fc5ae851c72a248b092a6280a03,0x736750abba6d8ee534b866161a8a448966383faab9f8b9510ce18d60cae7fc865c5906da965b43c52079447f2d638dde184014cfbd232f38cd0102b008b74054a43209244d1db2b934a1c66bd665dd3c2577af34ab1ee3a9b553f8be132fbe5b34a0a2473d4d9bd27653ffaf58d4d5f004282ce2c4f841c97c57e8a188082749c7208df133f8a303cdb49b59b85083081381c18f121e70a89b43c5dac1b2b67a16f78f8016201b34623798005f85f4921c39c1cbc7941949d7f14dd79661d264b346407719e25f29539882efb864e47ae2d739f96409000000000000000000000000000000000000000000000000000000002af86d9900e0023491ae06fee6ff8c9e4b46728201dd30a0253990559f86639f5665c46e8b24c23b80aa3fe9f8a41b9e2136c05e81806234eeb9dea8abed8dc925c97d99dde83b970e6ebea8589ba5cb98d48bd43897e0ec10403d5d2514fc15b53aecbc2899eaef8117db8803,529,795,519,0xc31472a77b235d69415a5aabffcbed9bf6c42703d05b2c4d54cdaf84163dbc0dce254b66486c437e59b64dba90b941c8b26e9dcc15965aa845b3b5e8fba6504148fe1007010bb1a791caa4ac26373bed8cbb8dcf64c4a03,559,0x614deb22d1093668e469942fbab13af9e927ee25f01eeb7c50acc64aeea8e5d608256edcf46f8ebddf6f39be7f45b6b6aaf92e9699a99e6001325108b7bac7d7028a86bde00ddd6dae1a0fe1e520030954e049f441746c2eadb70b7fbbd3df2a530aa3537b6a2a786095099e5fba65cb8a7b1ab33dc997c1e883587b8e624d7b035f93f132d2ec1699a4c3dc710da6f6cf4c6dafbcf643baeaafe731dac3cb328de2e947bfd844a09046be0e1c01ed075a17b4e2a20f9b92afab2b1750208237ce0d905c079b6e47b28be8dc92c0776ad813b56047305000000000000000000000000000000000000000000000000000000000df341da75c35bca9a1c6b5d69fad88c46cf3ec0b160723d13dd76e4d319e9345f15c050472be266f6951c95b51dbf69373d0e4e072ce867d9e97cfd816335750e482eb4284db5e5984603de0185bc6cc901f0187741dd75a5100593cba8d5925104f0665261a696c908be10803,529,585,0x7e5bc17d1a1d17b281ef17fdaa1385fc35030478024a2e074fac60b106cfbb4f30a8a1f180af49fc63d75bba4ccb68a9464fca44851c2249ffdad7531496dc685395c8e6ba1b65064dc7e2985fd149939747695dec7c5ba379163212557c6b3b573347c2494da166c7b891c20f8d42671d7e5bc39bc6fa58366186337cea5f4cef50c4b138e277b68941a7036e188d59cbc0cfb83e5b20099b5d5e8597d6cb3ae723f11b8c239badafba6e86f747464a1d479ab77adc467ad7c2d66bf715fb8c51bf2926cda0ef55c19f19f264ee61faeb8084771a2910000000000000000000000000000000000000000000000000000000001fcb4cca76747a0f3d160823b0ae21d8c17be47f867fe1d97e8c843e396493dce5841070509365933dfe3ada01d32983bc570e33882002aa91f9ccc4b55b2d086f421bc07cfecf35eebf28bbb5d7ff4ea7b9b8a113d3d8dea3c7f79aeaea43a775b7d81df308890e39a014b8803,519,
    705,0xa41678f2616df15b171d87dbc77efa103387dd321b42f15647828ca4f68baae7ff68906918be3cb34374de355064b4c68d6e33670e22062c364a9ba52580f563f814b1a96610a18c199c1a5e464fdc7e8b1804879b64cc13ff0526725f39651003ab966fcf4fab97a1463198bb4a17c916928f63c66152cd0ed2b64d3e3178b7d7843074fe80023ad5c429702966350121dbca423e8192d11bcb894e653c4ef164781a4fc7e1fd3bb53560ae749d8b0dc02d0d9a2c37a5fbb68ec6a4375444b8f90479f704dc1512e38e931732b992b25ecff38a3d63d0000000000000000000000000000000000000000000000000000000000000000000000000000077e374111c69a3252cf5a8b6116c382d50ea56e652226720f22deb2ceb1c2d93bcc94dec30c30c611fd1346cb20b33c4d46f8d68159fd6d74c4f981546e00b748b4cfde798f48f4708b39af5066355cc0cc934533d98522b580b4c8bd4a307fe432d69dc6e7932cdcd15a5c21871a50655c28fd81372f360750c3213f83d6a3519580e8517cbc4590526d8ff6fef8ef00000000000000000000000000000000000000af30945e744c902c987c058ca1e285b372aa2771e3db1c3e5fbba0fcc9e8c5dab22148fa171098b9c0f8c60c02425b9c6f3dde967eb8de720178fc5fe4f2c6095509af5a5d28db34c03,585,519,519,519,519,519,519,519,0xb3aa4236ccee6dd6ef5a49ca6c28fcdf83bca86a564229b627570bea58b2ec2995e7e42b66e986e10289e623a70765f54571622b34348a1031847c96b08270a415e46100f4899a034c62a73ce0d37057a0477536ff58818dab9292f13bcb1b67ef827264c184a68d487854ba64d7793d048749d3fedec37a76612f7b172931140f413077a9139165330fa71255a093994960adc97db1b591dba30e1885b0f00d7ca3c8af95cbca8416f3b56b28222cb9e457e1d09de4a19f37c8d1a4ca19eed0ddaeb7010f442c6ee27917b19633da575b491e9f50d0d9b90000000000000000000000000000000000000000000000000000000000000000000000000000651619c028c33cfb0dee3d6ec9584d2a3320a3cbecda7f85a53ebc357a9d53478c96b840effe37db51abc0d6054a45a6a3e9e582db09530f42e360d593b1aaf472b7bf221c7f51cdf4c5d7b93988fb0cf69f91730ff79c978e87487e3ee6c424d7faa09fd9647b17eb09dee1844fdcca74b5ca07830a76a21111488b6b9973fe55d462badef3fb27f070cdbcda1bbca78000000000000000000000000000000000000038dffe3def4ee9c82d3232f8c1f231a98073eb84428f7bfbb6f43f005d9b632d432ab2124ec559a02a9b911ac70fc622d6c8e55cf1e56843fb266bc47bfcf1daafd39e8cfaa2b3288c03,559,
    0x10205c925fcc0762facfbdcfdd35231c027f57401c6b118308388512194626d5837da03,519
    ] n b e (by decide +kernel) hl (by exact hh) he


lemma growth (n : ℕ) : 0 < centralTrinomial n ∧ centralTrinomial n ≤ centralTrinomial (n+1) ∧ centralTrinomial (n+1) < 3^(n+1) ∧ centralTrinomial n ≤ 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [recurrence]
    obtain ⟨hl, hm, hu, ht⟩ := ih
    refine ⟨lt_of_lt_of_le hl hm, (Nat.le_div_iff_mul_le (by omega)).mpr ?_,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_, hu.le⟩
    · nlinarith
    · have h₁ := Nat.mul_le_mul_left (3*(n+1)) ht
      have h₂ := Nat.mul_lt_mul_of_pos_left hu (show 0 < 2*(n+1)+1 by omega)
      rw [pow_succ 3 (n+1), pow_succ 3 n]
      rw [pow_succ 3 n] at h₂
      nlinarith

lemma unit_of_digits {p : ℕ} (hp : p.Prime) (h : ∀ i < p, ¬ p ∣ centralTrinomial i)
    (n : ℕ) : ¬ p ∣ centralTrinomial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · exact h n hn
    have hr := Nat.mod_lt n hp.pos
    have ha := ih (n/p) (Nat.div_lt_self (by omega) hp.one_lt)
    have hx := lucas hp 1 (n/p) (n%p) (by rwa [pow_one])
    rw [pow_one, Nat.div_add_mod'] at hx
    intro ht
    have := dvd_sub (show (p : ℤ) ∣ (centralTrinomial n : ℤ) by exact_mod_cast ht) hx
    rw [sub_sub_cancel] at this
    exact (hp.dvd_mul.mp (show p ∣ centralTrinomial (n/p) * centralTrinomial (n%p) by exact_mod_cast this)).elim ha
      (h _ hr)

theorem power_constraints (n b e : ℕ) (hn : 2 ≤ n) (he : 1 < e) (h : centralTrinomial n = b^e) :
    3 ≤ b ∧ ¬ 2 ∣ b ∧ ¬ 5 ∣ b ∧ e < n := by
  have h₂ : ¬ 2 ∣ b := fun hd =>
    unit_of_digits Nat.prime_two (by decide) n (h.symm ▸ dvd_pow hd (by omega : e ≠ 0))
  have h₅ : ¬ 5 ∣ b := fun hd =>
    unit_of_digits (show Nat.Prime 5 by decide) (by decide) n
      (h.symm ▸ dvd_pow hd (by omega : e ≠ 0))
  have ht := monotone_nat_of_le_succ (f := centralTrinomial) (fun i => (growth i).2.1) hn
  rw [h, show centralTrinomial 2 = 3 by decide] at ht
  have h₁ := (Nat.one_lt_pow_iff (show e ≠ 0 by omega)).mp (show 1 < b^e by omega)
  have hb : 3 ≤ b := by omega
  have hu := (growth (n-1)).2.2.1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), h] at hu
  exact ⟨hb, h₂, h₅, (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    (lt_of_le_of_lt (Nat.pow_le_pow_left hb e) hu)⟩

lemma surviving (n b e : ℕ) (he : 1 < e) (h : centralTrinomial n = b^e) :
    ∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r := by
  intro p k a r hp _ _ _ hr eq hu hv hd
  by_contra hn
  subst n
  exact not_power hp (once hp k a r hr hu hv hd hn) b e he h

/-- Only squares passing the block obstruction remain. -/
def H1 : Prop :=
  ∀ n b : ℕ, 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →
    (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →
    centralTrinomial n ≠ b^2

/-- The remaining exponents are odd primes strictly below the index. -/
def H2 : Prop :=
  ∀ n b e : ℕ, 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →
    3 ≤ e → e.Prime → e < n →
    (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →
    centralTrinomial n ≠ b^e

theorem main : H1 → H2 → OMA.R_mo_491563_R1.H1 := by
  intro h₁ h₂ n b e hn he h
  by_cases hh : n ≤ 2187
  · exact initial n b e hn hh he h
  obtain ⟨d,hd,j,hj⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have heq : centralTrinomial n = (b^j)^d := by rw [h, hj, mul_comm, pow_mul]
  obtain ⟨hb,hb₂,hb₅,hdn⟩ := power_constraints n (b^j) d hn hd.one_lt heq
  have hs := surviving _ _ _ hd.one_lt heq
  rcases hd.eq_two_or_odd with rfl|ho
  · exact h₁ n _ (by omega) hb hb₂ hb₅ hs heq
  · exact h₂ n _ d (by omega) hb hb₂ hb₅ (by have := hd.two_le; omega) hd hdn hs heq

end OMA.R_mo_491563_R1_H1_R2
