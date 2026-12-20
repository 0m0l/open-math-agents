import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1

-- Reused by lts-wiki: OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1.H1 states the same proposition as OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1.H1,
-- solved in proofs/BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H2.R1.H1.R1.H1.lean (LTS 68af920). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/68af9204bc9f3f24e273e91ca8dab8bf823439b8/proofs/BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)

-- Step BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H2.R1.H1.R1
-- Credit: @minimumnz


namespace QuarticTrace

def U : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 7 * U (n+1) - U n

def X (n : ℕ) : ℤ := 2 * U (n+1) - 7 * U n

-- The inverse of the fundamental unit lowers the second coordinate.
lemma param (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (eq : x^2 - 45*y^2 = 4) :
    ∃ n, y = U n ∧ x = X n := by
  by_cases h : y = 0
  · subst y
    refine ⟨0, rfl, ?_⟩
    change x = 2
    nlinarith
  have pos : 1 ≤ y := by omega
  have lo : 5*y < x := by nlinarith
  have hi : x ≤ 7*y := by nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 1) pos]
  let z := (7*y-x)/2
  have z2 : 2*z = 7*y-x := by
    have par : (x-y) % 2 = 0 := by
      have h1 : (x-y)^2 % 2 = 0 := by
        have : (x-y)^2 = 2*(23*y^2-x*y+2) := by linarith
        rw [this]; omega
      rw [sq, Int.mul_emod] at h1
      by_contra hn
      rw [show (x-y)%2 = 1 by omega] at h1
      norm_num at h1
    unfold z
    omega
  have eq' : (2*y-7*z)^2 - 45*z^2 = 4 := by
    rw [show x = 7*y-2*z by omega] at eq
    linarith
  have lo' : 0 ≤ 2*y-7*z := by
    have : 45*y ≤ 7*x := by nlinarith
    omega
  obtain ⟨n,hn,hx'⟩ := param (2*y-7*z) z lo' (by omega) eq'
  unfold X at hx'
  refine ⟨n+1, by omega, ?_⟩
  unfold X
  rw [U]
  omega
termination_by y.toNat
decreasing_by omega

def L : ℕ → ℤ
  | 0 => 7
  | k+1 => L k ^ 2 - 2

lemma shift (k n : ℕ) :
    U (n+2*2^k) + U n = L k * U (n+2^k) := by
  induction k generalizing n with
  | zero =>
    change U (n+2) + U n = 7 * U (n+1)
    rw [U]; ring
  | succ k ih =>
    have h := ih (n+2*2^k)
    have g := ih (n+2^k)
    rw [pow_succ, L]
    rw [show n+2*2^k+2*2^k = n+2*(2^k*2) by omega,
      show n+2*2^k+2^k = n+2^k+2*2^k by omega] at h
    rw [show n+2^k+2^k = n+2*2^k by omega] at g
    rw [show n+2^k*2 = n+2*2^k by omega]
    linear_combination h + ih n + L k * g

lemma evenX (n : ℕ) : X (2*n) % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    unfold X at *
    rw [show 2*n+2+1 = 2*n+1+2 by omega, U, U]
    omega

lemma divisor (n : ℕ) (hn : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨n,hp,hn,dvd_refl _⟩
    obtain ⟨a,b,ha,hb,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    have hor : a%4 = 3 ∨ b%4 = 3 := by
      rw [← eq, Nat.mul_mod] at hn
      generalize hi0 : a%4 = i, hj0 : b%4 = j at hn ⊢
      by_contra! bad
      have hi : i < 4 := by omega
      have hj : j < 4 := by omega
      interval_cases i <;> interval_cases j <;> norm_num at *
    rcases hor with h | h
    · obtain ⟨p,hp,hm,hd⟩ := ih a ha h
      exact ⟨p,hp,hm,eq ▸ dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨p,hp,hm,hd⟩ := ih b hb h
      exact ⟨p,hp,hm,eq ▸ dvd_mul_of_dvd_right hd a⟩

lemma lucasPrime (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (L k : ZMod p) = 0 := by
  have h : 7 ≤ L k ∧ L k % 4 = 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [L]
      constructor
      · nlinarith [ih.1]
      · rw [sq, Int.sub_emod, Int.mul_emod, ih.2]
        decide
  obtain ⟨p,hp,hm,hd⟩ := divisor (L k).toNat (by omega)
  refine ⟨p,hp,hm,?_⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ L k)] at he
  exact he

lemma flip (k p : ℕ) (hp : (L k : ZMod p) = 0) (t i : ℕ) :
    (U (i + 2*2^k*t) : ZMod p) = (-1 : ZMod p)^t * U i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (shift k (i+2*2^k*t))
    simp only [Int.cast_add, Int.cast_mul, hp, zero_mul] at h
    rw [show i + 2*2^k*(t+1) = i+2*2^k*t+2*2^k by ring]
    rw [eq_neg_of_add_eq_zero_left h, ih, pow_succ]
    ring

lemma obstruction (m : ℕ) (hm : m ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ ∀ i, (U (i + 2*m) : ZMod p) = - (U i : ZMod p) := by
  obtain ⟨k,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  obtain ⟨p,hp,hr,hz⟩ := lucasPrime k
  refine ⟨p,hp,hr,fun i => ?_⟩
  rw [← mul_assoc, flip k p hz t i, ht.neg_one_pow, neg_one_mul]

lemma impossible (x a v : ℤ) (hm : x % 3 = 2)
    (eq : x^2 - 45*(v^2)^2 = 4) (hv : v ≠ 0)
    (ha : a^10 = 2*x + 15*v^2) (big : 7 ≤ a) : False := by
  obtain ⟨n,hy,hx⟩ := param |x| (v^2) (abs_nonneg _) (sq_nonneg _) (by rwa [sq_abs])
  rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rw [← two_mul] at hy hx
    have mx := evenX m
    rw [← hx] at mx
    have pos : 0 ≤ x := by
      by_contra! h
      rw [abs_of_neg h] at mx
      omega
    rw [abs_of_nonneg pos] at hx
    have hn : m ≠ 0 := by
      intro h
      subst m
      change v^2 = 0 at hy
      exact hv (sq_eq_zero_iff.mp hy)
    obtain ⟨p, hp, hr, h⟩ := obstruction m hn
    letI : Fact p.Prime := ⟨hp⟩
    have h0 := h 0
    have h1 := h 1
    rw [zero_add, show U 0 = 0 by rfl, Int.cast_zero, neg_zero] at h0
    rw [add_comm 1, show U 1 = 1 by rfl, Int.cast_one] at h1
    rw [hy,hx,X] at ha
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) ha
    push_cast at hh
    rw [h0,h1] at hh
    have two : (2 : ZMod p) ≠ 0 := by
      have hn : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (a : ZMod p)^5 / 2) _ hr
    rw [div_pow, div_eq_iff (pow_ne_zero _ two)]
    linear_combination hh
  · by_cases hn : m = 0
    · subst m
      change v^2 = 1 at hy
      change |x| = 7 at hx
      have h := le_abs_self x
      have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 7) big 10
      linarith
    obtain ⟨p,hp,hr,h⟩ := obstruction m hn
    letI : Fact p.Prime := ⟨hp⟩
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (v : ZMod p)) _ hr
    rw [← Int.cast_pow, hy, add_comm _ 1, h, show U 1 = 1 by rfl, Int.cast_one]

end QuarticTrace

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro a b t u v ha _ _ _ _ hb _ _ _ _ _ _ _ he _ hv _ pell _ _ _
  apply QuarticTrace.impossible (2*(b:ℤ)-9*v^2) a v _ _ hv _ (by exact_mod_cast ha)
  · omega
  · linarith
  · linarith
