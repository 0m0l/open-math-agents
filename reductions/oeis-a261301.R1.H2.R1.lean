import OMAReductions.R_oeis_a261301_R1

-- Credit: @Deldor14. Parent reduction by @goldjoshua81-dev.
namespace OMA.R_oeis_a261301_R1_H2_R1
open OMA.S_oeis_a261301

private theorem positive_step {i x : ℕ} (hi : 0 < i) (state : a i=x) (hx : 0 < x) :
    a (i+1)=x-Nat.gcd x i := by
  rw [a,if_neg hi.ne',state,← Int.ofNat_sub (Nat.le_of_dvd hx (Nat.gcd_dvd_left x i))]
  rfl

private theorem reset {i : ℕ} (hi : 0 < i) (zero : a i=0) : a (i+1)=i := by
  rw [a,if_neg hi.ne',zero]
  simp

private theorem proper_factor_double {m : ℕ} (hm : 2 ≤ m) (composite : ¬m.Prime) :
    2*m.minFac ≤ m := by
  have smaller := (Nat.not_prime_iff_minFac_lt hm).mp composite
  obtain ⟨k,eq⟩ := Nat.minFac_dvd m
  have two : 2 ≤ k := by
    by_contra h
    have alt : k=0 ∨ k=1 := by omega
    rcases alt with z | o
    · simp only [z,Nat.mul_zero] at eq
      omega
    · simp only [o,Nat.mul_one] at eq
      omega
  calc 2*m.minFac ≤ k*m.minFac := Nat.mul_le_mul_right _ two
       _ = m := (Nat.mul_comm ..).trans eq.symm

/-- Along a diagonal i+a(i)=m of composite sum, an ordinary step cannot cross its least
prime divisor. A reset also lands at or above the divisor. -/
private theorem barrier (direct : ∀ i : ℕ, 3000 < i+1 → 1 < a i → a i ∣ i → (i+1).Prime)
    (landing : ∀ i g k : ℕ, 0 < i → 1 < g → 0 < k →
    Nat.gcd (a i) i=g → a i=(k+1)*g →
    3000 < i+1+k*g → k*g < (i+1+k*g).minFac → (i+1+k*g).Prime) {m : ℕ} (hm : 3000 < m)
    (composite : ¬m.Prime) : ∀ i : ℕ, i+a i=m → m.minFac ≤ a i := by
  have prime := Nat.minFac_prime (show m≠1 by omega)
  have pd := Nat.minFac_dvd m
  have large := prime.two_le
  intro i
  induction i with
  | zero =>
    intro h
    have one : a 0=1 := rfl
    omega
  | succ i ih =>
    intro total
    by_cases start : i=0
    · subst i
      change 1 + a 1 = m at total
      have one : a 1=1 := rfl
      omega
    have hi : 0 < i := by omega
    by_cases zero : a i=0
    · have h := reset hi zero
      have limit := proper_factor_double (by omega : 2 ≤ m) composite
      omega
    have hx : 0 < a i := by omega
    let g := Nat.gcd (a i) i
    have pos : 0 < g := Nat.gcd_pos_of_pos_left i hx
    have divx : g ∣ a i := Nat.gcd_dvd_left _ _
    have divi : g ∣ i := Nat.gcd_dvd_right _ _
    have step : a (i+1)=a i-g := positive_step hi rfl hx
    by_cases unit : g=1
    · have diag : i+a i=m := by omega
      have prior := ih diag
      by_contra h
      have eq : a i=m.minFac := by omega
      have di : m.minFac ∣ i := by
        have hsum : i+m.minFac=m := by omega
        have both : m.minFac ∣ i+m.minFac := (congrArg (fun z => m.minFac ∣ z) hsum).mpr pd
        simpa using both
      have gg : g=m.minFac := by
        dsimp [g]
        rw [eq,Nat.gcd_eq_left di]
      omega
    have big : 1 < g := by omega
    obtain ⟨mult,eq⟩ := divx
    cases mult with
    | zero => simp_all
    | succ k =>
      have form : a i=(k+1)*g := eq.trans (Nat.mul_comm ..)
      have rest : a (i+1)=k*g := by
        rw [Nat.add_mul,one_mul] at form
        omega
      by_cases endNow : k=0
      · subst k
        simp only [zero_add,one_mul] at form
        simp only [Nat.zero_mul] at rest
        have dvd : a i ∣ i := form.symm ▸ divi
        have pp := direct i (by omega) (by omega) dvd
        exact False.elim (composite (by simpa only [show m=i+1 by omega] using pp))
      by_contra crossed
      have diagonal : i+1+k*g=m := by omega
      have below : k*g < (i+1+k*g).minFac := by rw [diagonal]; omega
      have pp := landing i g k hi big (by omega) rfl form (by omega) below
      exact composite (diagonal ▸ pp)

/-- An exceptional step directly exhausts its value precisely when that value divides its index. -/
def H1 : Prop := ∀ i : ℕ, 3000 < i+1 → 1 < a i → a i ∣ i → (i+1).Prime

/-- After a nonunit drop, its positive remainder is a multiple of the gcd.
Only drops landing strictly below the least prime divisor of the new index-plus-value matter. -/
def H2 : Prop := ∀ i g k : ℕ, 0 < i → 1 < g → 0 < k →
    Nat.gcd (a i) i=g → a i=(k+1)*g →
    3000 < i+1+k*g → k*g < (i+1+k*g).minFac → (i+1+k*g).Prime

theorem main : H1 → H2 → OMA.R_oeis_a261301_R1.H2 := by
  intro direct landing m hm zero
  by_contra composite
  have h := barrier direct landing hm composite m (by simp [zero])
  rw [zero] at h
  have pos := (Nat.minFac_prime (show m≠1 by omega)).pos
  omega

end OMA.R_oeis_a261301_R1_H2_R1
