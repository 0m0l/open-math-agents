import OMAReductions.R_oeis_a236539_R1_H2_R2

/-!
Harborth, Kemnitz and Robbins, Non-existence of Fibonacci Triangles,
Congr. Numer. 114 (1996), 29–31, exclude gaps 1 through 5. See also
https://www.phfactor.net/hurlburt/FibTriangle.pdf, introduction.

Here is a proof using Cohn's Lucas congruences. Both possible legs of a
primitive Pythagorean triple are considered. In particular when the
half-base is odd, the sum and difference with the hypotenuse are *twice*
squares. The remaining possibilities reduce to a negative square modulo
a Lucas number congruent to 3 modulo 4, by shifting the base index by
0, 3, 6 or 15.
-/

namespace ShortFibGaps

-- Credit to @xor2k for the following Lucas lemmas through coprime_six.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b20d255600ec2b865cab6f8555da62e2273cd3d0/proofs/oeis-a236539.R1.H1.lean
open Real

def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n+2) => luc (n+1) + luc n

theorem luc_add_two (n : ℕ) : luc (n+2) = luc (n+1) + luc n := rfl

theorem luc_real : ∀ n : ℕ, (luc n : ℝ) = goldenRatio ^ n + goldenConj ^ n
  | 0 => by norm_num [luc]
  | 1 => by
    have := goldenRatio_add_goldenConj
    simp only [luc, pow_one, Nat.cast_one]
    linarith
  | (n+2) => by
    rw [luc_add_two, Nat.cast_add, luc_real (n+1), luc_real n]
    linear_combination (-goldenRatio ^ n) * goldenRatio_sq - goldenConj ^ n * goldenConj_sq

theorem luc_T1 (c b : ℕ) (hb : b % 2 = 0) : luc (c + 2*b) + luc c = luc b * luc (c + b) := by
  have h : (goldenRatio * goldenConj) ^ b = 1 := by
    rw [goldenRatio_mul_goldenConj]
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
    rw [pow_mul]
    norm_num
  have : (luc (c + 2*b) : ℝ) + luc c = luc b * luc (c + b) := by
    rw [luc_real, luc_real, luc_real, luc_real]
    generalize goldenRatio = a at h ⊢
    generalize goldenConj = z at h ⊢
    linear_combination (-(a ^ c + z ^ c)) * h
  exact_mod_cast this

theorem luc_fib : ∀ n : ℕ, luc (n+1) = Nat.fib n + Nat.fib (n+2)
  | 0 => by decide
  | 1 => by decide
  | (n+2) => by
    show luc (n+3) = Nat.fib (n+2) + Nat.fib (n+4)
    have a : luc (n+3) = luc (n+2) + luc (n+1) := luc_add_two (n+1)
    have b : luc (n+2) = Nat.fib (n+1) + Nat.fib (n+3) := luc_fib (n+1)
    have c : luc (n+1) = Nat.fib n + Nat.fib (n+2) := luc_fib n
    have f2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    have f3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
    have f4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    omega

theorem luc_step6 (n : ℕ) : luc (n+6) = 5 * luc n + 8 * luc (n+1) := by
  have h2 : luc (n+2) = luc (n+1) + luc n := luc_add_two n
  have h3 : luc (n+3) = luc (n+2) + luc (n+1) := luc_add_two (n+1)
  have h4 : luc (n+4) = luc (n+3) + luc (n+2) := luc_add_two (n+2)
  have h5 : luc (n+5) = luc (n+4) + luc (n+3) := luc_add_two (n+3)
  have h6 : luc (n+6) = luc (n+5) + luc (n+4) := luc_add_two (n+4)
  omega

theorem luc_step8 (n : ℕ) : luc (n+8) = 13 * luc n + 21 * luc (n+1) := by
  have h6 := luc_step6 n
  have h7 : luc (n+7) = 5 * luc (n+1) + 8 * luc (n+2) := luc_step6 (n+1)
  have h2 : luc (n+2) = luc (n+1) + luc n := luc_add_two n
  have h8 : luc (n+8) = luc (n+7) + luc (n+6) := luc_add_two (n+6)
  omega

theorem luc_step12 (n : ℕ) : luc (n+12) = 89 * luc n + 144 * luc (n+1) := by
  have h6 := luc_step6 n
  have h7 : luc (n+7) = 5 * luc (n+1) + 8 * luc (n+2) := luc_step6 (n+1)
  have h2 : luc (n+2) = luc (n+1) + luc n := luc_add_two n
  have a : luc (n+12) = 5 * luc (n+6) + 8 * luc (n+7) := luc_step6 (n+6)
  omega

theorem luc_mod4 (n : ℕ) : luc n % 4 = luc (n % 6) % 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ n)
      rw [Nat.add_comm 6 j, luc_step6, show (j + 6) % 6 = j % 6 by omega, ← ih j (by omega)]
      omega

theorem luc_mod3 (n : ℕ) : luc n % 3 = luc (n % 8) % 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8 ≤ n)
      rw [Nat.add_comm 8 j, luc_step8, show (j + 8) % 8 = j % 8 by omega, ← ih j (by omega)]
      omega

theorem luc_k_mod4 (k : ℕ) (h2 : k % 2 = 0) (h3 : k % 3 ≠ 0) : luc k % 4 = 3 := by
  rw [luc_mod4]
  rcases (by omega : k % 6 = 2 ∨ k % 6 = 4) with h | h <;> rw [h] <;> decide

theorem luc_k_mod3 (k : ℕ) (h : k % 4 = 0) : luc k % 3 ≠ 0 := by
  rw [luc_mod3]
  rcases (by omega : k % 8 = 0 ∨ k % 8 = 4) with e | e <;> rw [e] <;> decide

theorem prime_three_factor : ∀ a : ℕ, a % 4 = 3 →
    ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ a := by
  apply Nat.recOnMul
  · norm_num
  · norm_num
  · exact fun p hp h => ⟨p, hp, h, dvd_rfl⟩
  · intro a b ha hb hh
    have h : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [Nat.mul_mod] at hh
      have aa := Nat.mod_lt a (by decide : 0 < 4)
      have bb := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *
    rcases h with h | h
    · obtain ⟨p, hp, he, hd⟩ := ha h
      exact ⟨p, hp, he, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p, hp, he, hd⟩ := hb h
      exact ⟨p, hp, he, dvd_mul_of_dvd_right hd _⟩

theorem final_contra (M : ℕ) (hM : M % 4 = 3) (x : ℤ) (u : ℕ) (hu : Nat.Coprime u M)
    (h : (M : ℤ) ∣ x ^ 2 + (u : ℤ) ^ 2) : False := by
  obtain ⟨p, hp, hp4, hpM⟩ := prime_three_factor M hM
  have : Fact p.Prime := ⟨hp⟩
  have hpu : ¬ p ∣ u := by
    intro hd
    have hc : Nat.Coprime p u := (Nat.Coprime.coprime_dvd_right hpM hu).symm
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)
  have h0 : ((x ^ 2 + (u : ℤ) ^ 2 : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.mpr hpM).trans h
  push_cast at h0
  have hu0 : (u : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpu
  have hxy : (x : ZMod p) ^ 2 = -(u : ZMod p) ^ 2 := by linear_combination h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hu0 hxy hp4

theorem decomp (d : ℕ) (hd : 0 < d) (h4 : 4 ∣ d) :
    ∃ k t, d = 2*k + 4*k*t ∧ 0 < k ∧ k % 2 = 0 ∧ k % 3 ≠ 0 ∧ (8 ∣ d → k % 4 = 0) := by
  obtain ⟨e, d', h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 3 (by norm_num)
  have hodd : Odd (3 ^ e) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  have hcop : ∀ q, Nat.Coprime q 3 → q ∣ 3 ^ e * d' → q ∣ d' :=
    fun q hq hqd => (Nat.Coprime.pow_right e hq).dvd_of_dvd_mul_left hqd
  obtain ⟨j, rfl⟩ := hcop 4 (by decide) h4
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at hd
    · exact h0
  refine ⟨2 * j, t, ?_, by omega, by omega, by omega, ?_⟩
  · rw [ht]; ring
  · intro h8
    have := hcop 8 (by decide) h8
    omega

theorem cong_step (c k : ℕ) (hk : k % 2 = 0) : (luc k : ℤ) ∣ luc (c + 2*k) + luc c :=
  ⟨luc (c + k), by exact_mod_cast luc_T1 c k hk⟩

theorem cong_period (c k t : ℕ) (hk : k % 2 = 0) :
    (luc k : ℤ) ∣ (luc (c + 4*k*t) : ℤ) - luc c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := cong_step (c + 4*k*t) k hk
    have h2 := cong_step (c + 4*k*t + 2*k) k hk
    have e1 : c + 4*k*(t+1) = c + 4*k*t + 2*k + 2*k := by ring
    rw [e1]
    have key := dvd_add (dvd_sub h2 h1) ih
    rwa [show ∀ a b c d : ℤ, a + b - (b + c) + (c - d) = a - d from
      fun a b c d => by ring] at key

theorem cong_odd (r k t : ℕ) (hk : k % 2 = 0) :
    (luc k : ℤ) ∣ (luc (r + 2*k + 4*k*t) : ℤ) + luc r := by
  have key := dvd_add (cong_period (r + 2*k) k t hk) (cong_step r k hk)
  rwa [show ∀ a b c : ℤ, a - b + (b + c) = a + c from
    fun a b c => by ring] at key

theorem coprime_two (M : ℕ) (h : M % 4 = 3) : Nat.Coprime 2 M :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)

theorem coprime_six (M : ℕ) (h : M % 4 = 3) (h3 : M % 3 ≠ 0) : Nat.Coprime 6 M := by
  have a := coprime_two M h
  have b : Nat.Coprime 3 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  exact Nat.Coprime.mul_left a b


-- Credit to @Aryan-Poonacha for normalize_heron.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b99d7e64378cdeb1c534a372350154b9ec512c40/reductions/oeis-a236539.R1.H2.R1.lean
/-- Extract the primitive half-base, altitude and hypotenuse from Heron's equation. -/
theorem normalize_heron (b u A : ℕ) (hb : 0 < b) (hbu : b < u)
    (h : 16*A^2 = (b+u+u)*(b+u-u)*(b+u-u)*(u+u-b)) :
    ∃ x y z : ℕ, b = 2 * (b.gcd u) * x ∧ u = (b.gcd u) * z ∧
      x.Coprime y ∧ x^2 + y^2 = z^2 := by
  let d := b.gcd u
  let B := b / d
  let z := u / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left u hb
  have hb' : d * B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b u)
  have hu' : d * z = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right b u)
  have hc : B.Coprime z := Nat.coprime_div_gcd_div_gcd hd
  have hB : B < z := by
    apply lt_of_mul_lt_mul_left (a := d)
    · simpa only [hb', hu'] using hbu
    · exact Nat.zero_le _
  let v := 2*z-B
  have hv : v + B = 2*z := Nat.sub_add_cancel (by omega)
  have hs : u+u-b = d*v := by
    dsimp [v]
    rw [Nat.mul_sub, ← hb', ← hu']
    ring_nf
  have he : (4*A)^2 = (b*d)^2 * ((B+2*z)*v) := by
    simp only [Nat.add_sub_cancel] at h
    calc
      (4*A)^2 = 16*A^2 := by ring
      _ = _ := h
      _ = (b*d)^2 * ((B+2*z)*v) := by
        rw [hs, ← hb', ← hu']
        ring
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (b*d)^2 ∣ (4*A)^2 from ⟨_,he⟩)
  have hw' : w^2 = (B+2*z)*v := by
    rw [hw, mul_pow] at he
    exact Nat.mul_left_cancel (by positivity) he
  have hright : w^2 + B^2 = 4*z^2 := by
    calc
      w^2 + B^2 = (B+2*z)*v + B^2 := by rw [hw']
      _ = (2*z)^2 := by rw [← hv]; ring
      _ = 4*z^2 := by ring
  have mods (a : ℕ) : a^2 % 4 = a % 2 := by
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    calc
      a^2 % 4 = (a%4)^2 % 4 := Nat.pow_mod ..
      _ = (a%4) % 2 := by interval_cases a % 4 <;> decide
      _ = a % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have even : w % 2 = 0 ∧ B % 2 = 0 := by
    have hr := congrArg (fun t : ℕ => t % 4) hright
    change (w^2+B^2)%4 = (4*z^2)%4 at hr
    rw [Nat.add_mod, mods, mods, Nat.mul_mod_right] at hr
    omega
  let x := B/2
  let y := w/2
  have hx : 2*x = B := by dsimp [x]; omega
  have hy : 2*y = w := by dsimp [y]; omega
  have ht : x^2 + y^2 = z^2 := by rw [← hx, ← hy] at hright; nlinarith
  have hp : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa [sq] using ht)
  have hdiv : x.gcd y ∣ z := by
    exact Int.natCast_dvd_natCast.mp (by simpa only [Int.gcd_natCast_natCast] using hp.gcd_dvd)
  have hcop : x.Coprime y :=
    Nat.eq_one_of_dvd_coprimes hc ((Nat.gcd_dvd_left x y).trans ⟨2, by omega⟩) hdiv
  refine ⟨x,y,z,?_,hu'.symm,hcop,ht⟩
  change b = 2*d*x
  calc
    b = d*B := hb'.symm
    _ = 2*d*x := by rw [← hx]; ring


private theorem coprime_five (k : ℕ) : Nat.Coprime 5 (luc k) := by
  have step (n : ℕ) : luc (n+4) = 2*luc n + 3*luc (n+1) := by
    simp only [show n+4 = (n+2)+2 by omega, luc_add_two]
    ring
  have h (n : ℕ) : luc n % 5 = luc (n%4) % 5 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · rw [Nat.mod_eq_of_lt hn]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ n)
      rw [Nat.add_comm 4 j, step, show (j + 4) % 4 = j % 4 by omega]
      have ha := ih j (by omega)
      have hb := ih (j+1) (by omega)
      have hj := Nat.mod_lt j (by decide : 0 < 4)
      have h' : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
      rcases h' with h' | h' | h' | h'
      all_goals
        rw [Nat.add_mod j 1 4, h'] at hb
        rw [h'] at ha ⊢
        norm_num [luc] at ha hb ⊢
        omega
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
  rw [Nat.dvd_iff_mod_eq_zero, h]
  have : k%4 < 4 := Nat.mod_lt k (by decide)
  interval_cases k%4 <;> decide

/-- Simultaneous congruences for the two consecutive Fibonacci numbers at d. -/
private theorem shifted_pair (k t d : ℕ) (hk : k % 2 = 0) (e : d = 2*k + 4*k*t) :
    (luc k : ℤ) ∣ 5*(Nat.fib d : ℤ) ∧
    (luc k : ℤ) ∣ 5*((Nat.fib (d+1) : ℤ) + 1) := by
  have h := cong_odd 0 k t hk
  have g := cong_odd 1 k t hk
  rw [show 0+2*k+4*k*t = d by omega] at h
  rw [show 1+2*k+4*k*t = d+1 by omega] at g
  have ld : luc d + Nat.fib d = 2 * Nat.fib (d+1) := by
    have e1 : luc (d+2) = Nat.fib (d+1) + Nat.fib (d+3) := luc_fib (d+1)
    have e2 := luc_fib d
    have h1 := luc_add_two d
    have h2 : Nat.fib (d+2) = Nat.fib d + Nat.fib (d+1) := Nat.fib_add_two
    have h3 : Nat.fib (d+3) = Nat.fib (d+1) + Nat.fib (d+2) := @Nat.fib_add_two (d+1)
    omega
  have ls : luc (d+1) = 2 * Nat.fib d + Nat.fib (d+1) := by
    rw [luc_fib, Nat.fib_add_two]
    ring
  change (luc k : ℤ) ∣ (luc d : ℤ) + 2 at h
  change (luc k : ℤ) ∣ (luc (d+1) : ℤ) + 1 at g
  constructor
  · convert dvd_sub (dvd_mul_of_dvd_right g (2:ℤ)) h using 1
    all_goals first | rfl | omega
  · convert dvd_add g (dvd_mul_of_dvd_right h (2:ℤ)) using 1
    all_goals first | rfl | omega

/-- An expression whose coefficient at F_(d+1) is c times a square
cannot itself be c times a square, for the specified units. -/
private theorem exclude (d c u : ℕ) (z b : ℤ) (hd : 0 < d) (h4 : 4 ∣ d)
    (hc : c ∣ 20 ∨ (c = 6 ∧ 8 ∣ d)) (hu : u ∣ 5)
    (eq : (c : ℤ)*z^2 = b*Nat.fib d + (c : ℤ)*(u : ℤ)^2*Nat.fib (d+1)) : False := by
  obtain ⟨k,t,e,_,hk,h3,h8⟩ := decomp d hd h4
  have hm := luc_k_mod4 k hk h3
  have h5 := coprime_five k
  have hco : c.Coprime (luc k) := by
    rcases hc with hc | ⟨rfl,hd8⟩
    · apply Nat.Coprime.coprime_dvd_left hc
      exact ((coprime_two _ hm).pow_left 2).mul_left h5
    exact coprime_six _ hm (luc_k_mod3 k (h8 hd8))
  have hunit : IsCoprime (luc k : ℤ) (↑(5*c : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using (h5.mul_left hco).symm)
  apply final_contra _ hm z u (Nat.Coprime.coprime_dvd_left hu h5)
  apply hunit.dvd_of_dvd_mul_left
  obtain ⟨h,g⟩ := shifted_pair k t d hk e
  convert dvd_add (dvd_mul_of_dvd_right h b)
    (dvd_mul_of_dvd_right g ((c:ℤ)*(u:ℤ)^2)) using 1
  push_cast
  linear_combination 5*eq

private theorem square_factors (i j A : ℕ) (hi : 0 < Nat.fib i) (hij : Nat.fib i < Nat.fib j)
    (h : 16*A^2 = (Nat.fib i+Nat.fib j+Nat.fib j)*(Nat.fib i+Nat.fib j-Nat.fib j)*
      (Nat.fib i+Nat.fib j-Nat.fib j)*(Nat.fib j+Nat.fib j-Nat.fib i)) :
    ∃ (c : ℕ) (p q : ℤ), (c = 2 * Nat.fib (i.gcd j) ∨ c = 4 * Nat.fib (i.gcd j)) ∧
      2*(Nat.fib j : ℤ) + Nat.fib i = c*p^2 ∧
      2*(Nat.fib j : ℤ) - Nat.fib i = c*q^2 := by
  obtain ⟨x,y,z,hb,hu,hc,ht⟩ := normalize_heron _ _ A hi hij h
  rw [← Nat.fib_gcd] at hb hu
  let g := Nat.fib (i.gcd j)
  have hp : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa [sq] using ht)
  obtain ⟨m,n,legs,hz,_,_⟩ := PythagoreanTriple.coprime_classification.mp
    ⟨hp, by simpa only [Int.gcd_natCast_natCast] using hc⟩
  have hsum : (z : ℤ) = m^2+n^2 := hz.resolve_right (by
    have hzpos : 0 < (z:ℤ) := by
      by_contra! hn
      have : z = 0 := by omega
      rw [this, Nat.mul_zero] at hu
      omega
    nlinarith [sq_nonneg m, sq_nonneg n])
  rw [hb, hu]
  rcases legs with leg | leg
  · refine ⟨4*g, m, n, .inr rfl, ?_, ?_⟩
    all_goals
      unfold g
      push_cast
      rw [hsum, leg.1]
      ring
  · refine ⟨2*g, m+n, m-n, .inl rfl, ?_, ?_⟩
    all_goals
      unfold g
      push_cast
      rw [hsum, leg.1]
      ring

private theorem period16 (i : ℕ) : Nat.fib i % 16 = Nat.fib (i%24) % 16 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 24
    · rw [Nat.mod_eq_of_lt hi]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 24 ≤ i)
    have h : Nat.fib (24+j) = Nat.fib j * 28657 + Nat.fib (j+1) * 46368 := by
      rw [show 24+j = j+23+1 by omega, Nat.fib_add]
      rw [show Nat.fib 23 = 28657 by decide, show Nat.fib (23+1) = 46368 by decide]
    rw [h, show (24+j)%24=j%24 by omega, ← ih j (by omega)]
    omega

private def row (i : ℕ) (a b : ℤ) : Prop :=
    (i%12=0 ∧ a%16=0 ∧ b%8=1) ∨ (i%12=3 ∧ a%16=2 ∧ b%8=3) ∨
    (i%12=6 ∧ a%16=8 ∧ b%8=5) ∨ (i%12=9 ∧ a%16=2 ∧ b%8=7)

private theorem rows (i : ℕ) (he : Nat.fib i % 2 = 0) :
    row i (Nat.fib i) (Nat.fib (i+1)) := by
  have small : ∀ r : Fin 24, Nat.fib r.val%16%2 = 0 →
      (r.val%12=0 ∧ Nat.fib r.val%16=0 ∧ Nat.fib ((r.val+1)%24)%16%8=1) ∨
      (r.val%12=3 ∧ Nat.fib r.val%16=2 ∧ Nat.fib ((r.val+1)%24)%16%8=3) ∨
      (r.val%12=6 ∧ Nat.fib r.val%16=8 ∧ Nat.fib ((r.val+1)%24)%16%8=5) ∨
      (r.val%12=9 ∧ Nat.fib r.val%16=2 ∧ Nat.fib ((r.val+1)%24)%16%8=7) := by
    decide +kernel
  have ha := period16 i
  have hb := period16 (i+1)
  rw [show (i+1)%24 = (i%24+1)%24 by omega] at hb
  have h := small ⟨i%24, Nat.mod_lt i (by decide)⟩ (by dsimp; omega)
  dsimp at h
  unfold row
  omega

private theorem square_mod_eight (z : ℤ) :
    z^2 % 8 = 0 ∨ z^2 % 8 = 1 ∨ z^2 % 8 = 4 := by
  rw [sq, Int.mul_emod]
  have hl : 0 ≤ z % 8 := Int.emod_nonneg _ (by decide)
  have hu : z % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases z % 8 <;> decide

/-- Only the residues of a square modulo eight matter, since c is even. -/
private def allowed (c : ℕ) (w : ℤ) : Prop :=
  w%16 = 0 ∨ w%16 = (c:ℤ)%16 ∨ w%16 = (4*(c:ℤ))%16

private theorem residues (c : ℕ) (z w : ℤ) (he : c%2 = 0) (hw : w = (c:ℤ)*z^2) :
    allowed c w := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (c:ℤ) = 2*t := ⟨(c:ℤ)/2, by omega⟩
  have h : w%16 = ((c:ℤ)*(z^2%8))%16 := by
    have e : w = (c:ℤ)*(z^2%8) + 16*(t*(z^2/8)) := by
      rw [hw, ht, Int.emod_def]
      ring
    rw [e, Int.add_mul_emod_self_left]
  unfold allowed
  rcases square_mod_eight z with hz | hz | hz
  · exact .inl (by rw [h, hz]; norm_num)
  · exact .inr (.inl (by rw [h, hz, mul_one]))
  · exact .inr (.inr (by rw [h, hz, mul_comm (c:ℤ) 4]))

private theorem gcd_row (i k : ℕ) :
    Nat.fib (i.gcd (i+k)) = Nat.fib ((i%k).gcd k) := by
  rw [Nat.add_comm i k, Nat.gcd_add_self_right, Nat.gcd_comm i k, Nat.gcd_rec k i]

private theorem linear_form (i k : ℕ) :
    (Nat.fib (i+(k+1)) : ℤ) = (Nat.fib i:ℤ)*Nat.fib k +
      (Nat.fib (i+1):ℤ)*Nat.fib (k+1) := by
  rw [← Nat.add_assoc, Nat.fib_add]
  push_cast
  rfl

private theorem shifted (i : ℕ) :
    (Nat.fib (i+3):ℤ) = Nat.fib i + 2*(Nat.fib (i+1):ℤ) ∧
    (Nat.fib (i+4):ℤ) = 2*(Nat.fib i:ℤ) + 3*(Nat.fib (i+1):ℤ) ∧
    (Nat.fib (i+6):ℤ) = 5*(Nat.fib i:ℤ) + 8*(Nat.fib (i+1):ℤ) ∧
    (Nat.fib (i+7):ℤ) = 8*(Nat.fib i:ℤ) + 13*(Nat.fib (i+1):ℤ) ∧
    (Nat.fib (i+15):ℤ) = 377*(Nat.fib i:ℤ) + 610*(Nat.fib (i+1):ℤ) ∧
    (Nat.fib (i+16):ℤ) = 610*(Nat.fib i:ℤ) + 987*(Nat.fib (i+1):ℤ) := by
  have h3 := linear_form i 2
  have h4 := linear_form i 3
  have h6 := linear_form i 5
  have h7 := linear_form i 6
  have h15 := linear_form i 14
  have h16 := linear_form i 15
  norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide,
    show Nat.fib 4 = 3 by decide, show Nat.fib 5 = 5 by decide, show Nat.fib 6 = 8 by decide,
    show Nat.fib 7 = 13 by decide, show Nat.fib 14 = 377 by decide,
    show Nat.fib 15 = 610 by decide, show Nat.fib 16 = 987 by decide] at *
  omega

private theorem classify1 (i c : ℕ) (a b : ℤ) (r : row i a b) (h4 : 4 ∣ i+1 → 4 ∣ i)
    (hc : c=2 ∨ c=4) (hp : allowed c (2*b+a)) (hq : allowed c (2*b-a)) :
    c=2 ∧ (i%12=0 ∨ i%12=6) := by
  unfold row at r
  unfold allowed at hp hq
  omega

private theorem classify2 (i c : ℕ) (a b : ℤ) (r : row i a b) (h4 : 4 ∣ i+2 → 4 ∣ i)
    (hc : c=2 ∨ c=4) (hp : allowed c (2*(a+b)+a)) :
    (c=2 ∧ i%12=0) ∨ (c=4 ∧ i%12=9) := by
  unfold row at r
  unfold allowed at hp
  omega

private theorem classify3 (i c : ℕ) (a b : ℤ) (r : row i a b) (h4 : 4 ∣ i+3 → 4 ∣ i)
    (hc : c=4 ∨ c=8) (hp : allowed c (2*(a+2*b)+a)) :
    c=4 ∧ i%12=0 := by
  unfold row at r
  unfold allowed at hp
  omega

private theorem classify4 (i c : ℕ) (a b : ℤ) (r : row i a b) (h8 : 8 ∣ i+4 → 8 ∣ i)
    (hc : (i%4=0 ∧ (c=6 ∨ c=12)) ∨ (i%4≠0 ∧ (c=2 ∨ c=4)))
    (hp : allowed c (2*(2*a+3*b)+a)) :
    (c=6 ∧ i%12=0 ∧ 8 ∣ i) ∨ (c=4 ∧ i%12=9) := by
  unfold row at r
  unfold allowed at hp
  omega

set_option maxHeartbeats 600000 in
private theorem classify5 (i c : ℕ) (a b : ℤ) (r : row i a b) (h4 : 4 ∣ i+5 → 4 ∣ i)
    (hc : c=2 ∨ c=4 ∨ c=10 ∨ c=20)
    (hp : allowed c (2*(3*a+5*b)+a)) :
    (c=10 ∧ i%12=0) ∨ (c=10 ∧ i%12=6) ∨ (c=4 ∧ i%12=9) ∨ (c=20 ∧ i%12=9) := by
  unfold row at r
  unfold allowed at hp
  omega

-- Each surviving row is evaluated by a Fibonacci addition identity at
-- the indicated positive multiple of four.
set_option maxHeartbeats 1200000 in
private theorem finish (i k c : ℕ) (p q : ℤ) (hi : 0 < i) (hk : 1 ≤ k) (hu : k < 6)
    (r : row i (Nat.fib i) (Nat.fib (i+1)))
    (h4 : 4 ∣ i+k → 4 ∣ i) (h8 : 8 ∣ i+k → 8 ∣ i)
    (hc : c = 2 * Nat.fib (i.gcd (i+k)) ∨ c = 4 * Nat.fib (i.gcd (i+k)))
    (ep : 2*(Nat.fib (i+k):ℤ) + Nat.fib i = c*p^2)
    (eq : 2*(Nat.fib (i+k):ℤ) - Nat.fib i = c*q^2) : False := by
  have ce : c%2 = 0 := by omega
  have hp := residues c p _ ce ep
  have hq := residues c q _ ce eq
  rw [gcd_row] at hc
  obtain ⟨h3,h4',h6,h7,h15,h16⟩ := shifted i
  interval_cases k
  · have c1 : c=2 ∨ c=4 := by simpa using hc
    obtain ⟨rfl,h⟩ := classify1 i c _ _ r h4 c1 hp hq
    rcases h with h | h
    · apply exclude i 2 1 p 1 hi (by omega) (.inl (by decide)) (by decide)
      push_cast
      omega
    · apply exclude (i+6) 2 1 p (-3) (by omega) (by omega) (.inl (by decide)) (by decide)
      push_cast
      change _ = _ + _ * (Nat.fib (i+7) : ℤ)
      omega
  · have hg : Nat.fib ((i%2).gcd 2) = 1 := by
      have : i%2<2 := Nat.mod_lt _ (by decide)
      interval_cases i%2 <;> decide
    rw [hg] at hc
    have h2 : (Nat.fib (i+2):ℤ) = (Nat.fib i:ℤ) + Nat.fib (i+1) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    rw [h2] at hp ep
    rcases classify2 i c _ _ r h4 hc hp with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · apply exclude i 2 1 p 3 hi (by omega) (.inl (by decide)) (by decide)
      push_cast
      omega
    · apply exclude (i+3) 4 1 p (-5) (by omega) (by omega) (.inl (by decide)) (by decide)
      push_cast
      change _ = _ + _ * (Nat.fib (i+4) : ℤ)
      omega
  · have hv : i%3=0 := by unfold row at r; omega
    rw [hv, show Nat.fib (Nat.gcd 0 3) = 2 by decide] at hc
    rw [h3] at hp ep
    obtain ⟨rfl,h⟩ := classify3 i c _ _ r h4 hc hp
    apply exclude i 4 1 p 3 hi (by omega) (.inl (by decide)) (by decide)
    push_cast
    omega
  · have hcg : (i%4=0 ∧ (c=6 ∨ c=12)) ∨ (i%4≠0 ∧ (c=2 ∨ c=4)) := by
      have : i%4<4 := Nat.mod_lt _ (by decide)
      interval_cases i%4
      · exact .inl ⟨rfl, hc⟩
      all_goals exact .inr ⟨by decide, hc⟩
    rw [h4'] at hp ep
    rcases classify4 i c _ _ r h8 hcg hp with ⟨rfl,h,h8'⟩ | ⟨rfl,h⟩
    · apply exclude i 6 1 p 5 hi (by omega) (.inr ⟨rfl,h8'⟩) (by decide)
      push_cast
      omega
    · apply exclude (i+3) 4 1 p (-3) (by omega) (by omega) (.inl (by decide)) (by decide)
      push_cast
      change _ = _ + _ * (Nat.fib (i+4) : ℤ)
      omega
  · have gcd5 : Nat.fib ((i%5).gcd 5) = 1 ∨ Nat.fib ((i%5).gcd 5) = 5 := by
      have : i%5<5 := Nat.mod_lt _ (by decide)
      interval_cases i%5 <;> decide
    have hcg : c=2 ∨ c=4 ∨ c=10 ∨ c=20 := by omega
    have h5 : (Nat.fib (i+5):ℤ) = 3*(Nat.fib i:ℤ) + 5*(Nat.fib (i+1):ℤ) := by
      have e := linear_form i 4
      norm_num [show Nat.fib 4 = 3 by decide, show Nat.fib 5 = 5 by decide] at e
      omega
    rw [h5] at hp ep eq
    rcases classify5 i c _ _ r h4 hcg hp with
      ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · apply exclude i 10 1 p 7 hi (by omega) (.inl (by decide)) (by decide)
      push_cast
      omega
    · apply exclude (i+6) 10 1 q (-15) (by omega) (by omega) (.inl (by decide)) (by decide)
      push_cast
      change _ = _ + _ * (Nat.fib (i+7) : ℤ)
      omega
    · apply exclude (i+3) 4 1 p (-1) (by omega) (by omega) (.inl (by decide)) (by decide)
      push_cast
      change _ = _ + _ * (Nat.fib (i+4) : ℤ)
      omega
    · apply exclude (i+15) 20 5 p (-809) (by omega) (by omega) (.inl (by decide)) (by decide)
      push_cast
      change _ = _ + _ * (Nat.fib (i+16) : ℤ)
      omega

end ShortFibGaps

open ShortFibGaps

theorem OMA.solution : OMA.R_oeis_a236539_R1_H2_R2.H1 := by
  intro i j A hgap hi hij _ hd h
  obtain ⟨c,p,q,hc,ep,eq⟩ := square_factors i j A hi hij h
  have he : Nat.fib i % 2 = 0 := by
    have ce : c%2 = 0 := by omega
    obtain ⟨s,hs⟩ : ∃ s : ℤ, (c:ℤ)=2*s := ⟨(c:ℤ)/2, by omega⟩
    rw [hs, mul_assoc] at ep
    omega
  have hlt : i < j := lt_of_not_ge (fun h => (Nat.fib_mono h).not_gt hij)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  exact finish i k c p q (Nat.fib_pos.mp hi) (by omega) (by omega) (rows i he)
    (hd 0) (hd 1) hc ep eq

