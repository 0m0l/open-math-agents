import OMAReductions.R_oeis_a004642_R1_H2_R1

-- Reduction oeis-a004642.R1.H2.R1.H3.R1 of step oeis-a004642.R1.H2.R1.H3
-- Credit: @Deldor14

namespace OMA.R_oeis_a004642_R1_H2_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da08ab19f6e3bce1d135ce246a56454c87b01c93/reductions/oeis-a004642.R2.H2.R1.lean#L25-L75 (via LTS Wiki)
-- Reuse the digit and period lemmas of @LRC07, including the digit argument of @Haruzame0.
private theorem zeroDigit (i : ℕ) : ∀ N : ℕ, 3^i ≤ N → N/3^i%3=0 → 0 ∈ Nat.digits 3 N := by
  induction i with
  | zero =>
    intro N hN hz
    rw [Nat.digits_def' (by decide) (by simp only [pow_zero] at hN; omega)]
    simp only [pow_zero, Nat.div_one] at hz
    rw [hz]
    exact List.mem_cons_self
  | succ i ih =>
    intro N hN hz
    have hn : 0 < N := (Nat.pow_pos (by decide) : 0 < (3:ℕ)^(i+1)).trans_le hN
    rw [pow_succ] at hN hz
    rw [Nat.mul_comm (3^i) 3, ← Nat.div_div_eq_div_mul] at hz
    rw [Nat.digits_def' (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (N/3)
      ((Nat.le_div_iff_mul_le (by decide)).mpr hN) hz)

-- Lifting from 3^k to 3^(k+1) changes the high digit by a unit.
private theorem lift3 (k : ℕ) : ∃ u : ℕ,
    2^(2*3^k) = 1 + 3*3^k*(1+3*u) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+3^k*(1+3*u)^2+(3^k)^2*(1+3*u)^3,?_⟩
    rw [pow_succ,← mul_assoc,pow_mul,hu]
    ring

private theorem many (k t : ℕ) : ∃ v : ℕ,
    2^(2*3^k*t) = 1 + 3*3^k*(t+3*v) := by
  obtain ⟨u,hu⟩ := lift3 k
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+u+3^k*(t+3*v)*(1+3*u),?_⟩
    rw [Nat.mul_succ,pow_add,hv,hu]
    ring

private theorem period (k a t : ℕ) :
    2^(a+2*3^k*t) ≡ 2^a [MOD 3^(k+1)] := by
  obtain ⟨v,hv⟩ := many k t
  rw [pow_add 2 a,hv,pow_succ']
  have small : 1+3*3^k*(t+3*v) ≡ 1 [MOD 3*3^k] := by
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  simpa only [mul_one] using small.mul_left (2^a)

private theorem readDigit {a b k : ℕ} (h : a ≡ b [MOD 3^(k+1)]) :
    a/3^k%3 = b/3^k%3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  rw [pow_succ] at h
  exact congrArg (· / 3^k) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da08ab19f6e3bce1d135ce246a56454c87b01c93/reductions/oeis-a004642.R2.H2.R1.lean#L130-L214 (via LTS Wiki)
-- Adapt the search of @LRC07. Start directly at the selected depth-six roots.
-- Four more levels than lowWindow give a factor of 81 in the exponent bound.
set_option maxHeartbeats 3500000 in
private theorem searchSound (D E : ℕ) (cap : D+6+E ≤ 57) (rows : List ℕ) :
    let scan := Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => false) (fun _ prev z => Nat.beq (z%3) 0 || prev (z/3))
    let run := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun a m x _ => Nat.ble a 1457 || scan E (x/m))
      (fun _ prev a m x u =>
        let U := u*u*u % 3^57
        Nat.beq (x/m%3) 0 ||
          (prev a (m*3) x U &&
           prev (a+2*m) (m*3) (x*u % 3^57) U &&
           prev (a+4*m) (m*3) (x*u*u % 3^57) U))
    (rows.all (fun r => run D r (3^6) (2^r%3^57) (2^(2*3^6)%3^57)) = true) →
      ∀ n : ℕ, 1457 < n → n < 2*3^(D+6) → n%1458 ∈ rows → ∃ i < 57, 2^n/3^i%3 = 0 := by
  intro scan run result n lo hi mem
  by_contra! none
  have skip (k a b : ℕ) (hk : k < 57) (he : n = a+2*3^k*b) :
      Nat.beq (2^a%3^57 / 3^k%3) 0 = false := by
    have hm : 2^n ≡ 2^a%3^57 [MOD 3^(k+1)] := by
      rw [he]
      apply (period k a b).trans
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : k+1 ≤ 57))).symm
    rw [← readDigit hm]
    exact Bool.eq_false_iff.mpr (fun h => none k hk (Nat.beq_eq.mp h))
  have clearTail (e k : ℕ) (h : k+e ≤ 57) :
      scan e (2^n%3^57/3^k) = false := by
    induction e generalizing k with
    | zero => rfl
    | succ e ih =>
      change (Nat.beq (2^n%3^57/3^k%3) 0 || scan e (2^n%3^57/3^k/3)) = false
      rw [skip k n 0 (by omega) (by simp), Nat.div_div_eq_div_mul,← pow_succ,
        ih (k+1) (by omega)]
      rfl
  have prod3 (a b c : ℕ) :
      (a%3^57 * (b%3^57) * (c%3^57))%3^57 = a*b*c%3^57 := by
    rw [Nat.mul_mod_mod,← Nat.mod_mul_mod (a%3^57*(b%3^57)),
      Nat.mul_mod_mod,Nat.mod_mul_mod a b,Nat.mod_mul_mod]
  have go (d k a b : ℕ) (depth : d+k = D+6) (ht : b < 3^d)
      (he : n = a+2*3^k*b)
      (yes : run d a (3^k) (2^a%3^57) (2^(2*3^k)%3^57) = true) : False := by
    induction d generalizing k a b with
    | zero =>
      have hb : b = 0 := by simpa using ht
      rw [hb,mul_zero,add_zero] at he
      have hk : k = D+6 := by omega
      subst a k
      change (Nat.ble n 1457 || scan E (2^n%3^57/3^(D+6))) = true at yes
      rw [clearTail E (D+6) cap, Bool.or_false, Nat.ble_eq] at yes
      omega
    | succ d ih =>
      let m := 3^k
      let x := 2^a%3^57
      let u := 2^(2*3^k)%3^57
      let U := u*u*u%3^57
      change (Nat.beq (x/m%3) 0 ||
        (run d a (m*3) x U && run d (a+2*m) (m*3) (x*u%3^57) U &&
         run d (a+4*m) (m*3) (x*u*u%3^57) U)) = true at yes
      have eu : U = 2^(2*3^(k+1))%3^57 := by
        unfold U u
        rw [prod3,pow_succ 3 k,← mul_assoc 2 (3^k),pow_mul 2 (2*3^k),pow_succ (2^(2*3^k)) 2, pow_two]
      have e1 : x*u%3^57 = 2^(a+2*m)%3^57 := by
        unfold x u m
        rw [Nat.mul_mod_mod,Nat.mod_mul_mod,pow_add]
      have e2 : x*u*u%3^57 = 2^(a+4*m)%3^57 := by
        unfold x u m
        rw [prod3,← pow_add,← pow_add,show a+2*3^k+2*3^k = a+4*3^k by omega]
      have skip' : Nat.beq (x/m%3) 0 = false := skip k a b (by omega) he
      rw [skip',Bool.false_or,Bool.and_eq_true,Bool.and_eq_true,eu,e1,e2] at yes
      dsimp only [x,m] at yes
      rw [← pow_succ] at yes
      rw [pow_succ] at ht
      have eq : b = 3*(b/3) ∨ b = 1+3*(b/3) ∨ b = 2+3*(b/3) := by omega
      rcases eq with h|h|h
      · exact ih (k+1) a (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.1.1
      · exact ih (k+1) (a+2*3^k) (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.1.2
      · exact ih (k+1) (a+4*3^k) (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.2
  have le : n/1458 < 3^D := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1458)).mpr
    rw [pow_add] at hi
    norm_num at hi
    omega
  exact go D 6 (n%1458) (n/1458) rfl le (by norm_num; omega)
    (List.all_eq_true.mp result _ mem)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 65000000 in
theorem window (n : ℕ) (lo : 1457 < n) (hi : n < 2*3^20)
    (row : n%1458 ∈ [755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125]) : 0 ∈ Nat.digits 3 (2^n) := by
  obtain ⟨i,hi',hz⟩ := searchSound 14 37 (by decide) [755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125] (by decide +kernel) n lo hi row
  apply zeroDigit i (2^n) _ hz
  exact (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hi'.le).trans
    ((by decide : (3:ℕ)^57 ≤ 2^100).trans (Nat.pow_le_pow_right (by decide) (by omega)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da08ab19f6e3bce1d135ce246a56454c87b01c93/reductions/oeis-a004642.R2.H2.R1.lean#L222-L233 (via LTS Wiki)
private theorem shiftZero (k x : ℕ) (h : 0 ∈ Nat.digits 3 (x/3^k)) :
    0 ∈ Nat.digits 3 x := by
  induction k generalizing x with
  | zero => simpa only [pow_zero,Nat.div_one] using h
  | succ k ih =>
    have hx : 0 < x := by
      by_contra! he
      rw [show x = 0 by omega, Nat.zero_div,Nat.digits_zero] at h
      simp at h
    rw [pow_succ',← Nat.div_div_eq_div_mul] at h
    rw [Nat.digits_def' (by decide) hx]
    exact List.mem_cons_of_mem _ (ih _ h)

-- The doubling argument is from my disjoint #300995.
/-- If the units digit is two, every nonzero digit propagates a carry
    when the number is doubled, including the most significant digit. -/
lemma carry (m : ℕ) (two : m%3 = 2) (bad : 0 ∉ Nat.digits 3 m)
    (j : ℕ) (hj : 3^j ≤ m) :
    3^(j+1) ≤ m%3^(j+1) + m%3^(j+1) := by
  induction j with
  | zero => norm_num [two]
  | succ j ih =>
    have prev := ih ((Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (Nat.le_succ j)).trans hj)
    have nz : m/3^(j+1)%3 ≠ 0 := fun h => bad (zeroDigit _ m hj h)
    have h := Nat.mod_add_div (m%(3^(j+1)*3)) (3^(j+1))
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h
    have le := Nat.mul_le_mul_left (3^(j+1)) (show 1 ≤ m/3^(j+1)%3 by omega)
    rw [pow_succ 3 (j+1)]
    omega

/-- Even powers forget which side of a multiple the approximation is on. -/
lemma signedEven (u r q s : ℕ) (even : Even s)
    (side : u ≡ r [MOD q] ∨ u+r ≡ 0 [MOD q]) :
    u^s ≡ r^s [MOD q] := by
  rcases side with h | h
  · exact h.pow s
  have sq : u^2 ≡ r^2 [MOD q] := by
    have d := Int.ofNat_dvd.mpr (Nat.modEq_zero_iff_dvd.mp h)
    apply Nat.modEq_iff_dvd.mpr
    push_cast at d ⊢
    rw [show (r:ℤ)^2 - (u:ℤ)^2 = (u+r : ℤ)*(r-u) by ring]
    exact dvd_mul_of_dvd_left d _
  obtain ⟨t,ht⟩ := even
  rw [show s = 2*t by omega, pow_mul, pow_mul]
  exact sq.pow t

/-- Write m = 2u^s. For every scanned modulus q the distance r
    from u to either adjoining multiple of q satisfies q ≤ 4r^s. -/
lemma signedGap (m u s j r : ℕ) (two : m%3 = 2) (bad : 0 ∉ Nat.digits 3 m)
    (even : Even s) (root : m = 2*u^s) (hj : 0 < j) (cap : 3^j ≤ 2*m)
    (side : u ≡ r [MOD 3^j] ∨ u+r ≡ 0 [MOD 3^j]) :
    3^j ≤ 4*r^s := by
  have lower : 3^j ≤ m%3^j + m%3^j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ] at cap
    exact carry m two bad i (by omega)
  have he : m ≡ 2*r^s [MOD 3^j] := by
    rw [root]
    exact (signedEven u r _ s even side).mul_left 2
  unfold Nat.ModEq at he
  have le := Nat.mod_le (2*r^s) (3^j)
  omega

/-- A block of b zeros or b twos, starting at ternary position i,
    puts u within 3^i of a multiple of 3^(i+b). -/
lemma nearMultiple (u i b : ℕ)
    (block : u/3^i%3^b = 0 ∨ u/3^i%3^b + 1 = 3^b) :
    ∃ r ≤ 3^i, u ≡ r [MOD 3^(i+b)] ∨ u+r ≡ 0 [MOD 3^(i+b)] := by
  rw [pow_add]
  have lt := Nat.mod_lt u (by positivity : 0 < (3:ℕ)^i)
  have h := Nat.mod_add_div (u%(3^i*3^b)) (3^i)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h
  rcases block with z | t
  · rw [z,mul_zero,add_zero] at h
    have hu := (Nat.mod_modEq u (3^i*3^b)).symm
    rw [← h] at hu
    exact ⟨u%3^i, lt.le, .inl hu⟩
  · refine ⟨3^i - u%3^i, by omega, .inr ?_⟩
    have e : u%(3^i*3^b) + (3^i - u%3^i) = 3^i*3^b := by
      have f := congrArg (fun a : ℕ => 3^i*a) t
      rw [mul_add,mul_one] at f
      omega
    have hm := (Nat.mod_modEq u (3^i*3^b)).symm.add_right (3^i - u%3^i)
    rw [e] at hm
    exact hm.trans Nat.modulus_modEq_zero

lemma shortBlock (m u s i b : ℕ) (two : m%3 = 2) (bad : 0 ∉ Nat.digits 3 m)
    (even : Even s) (root : m = 2*u^s) (hb : 0 < b) (cap : 3^(i+b) ≤ 2*m)
    (block : u/3^i%3^b = 0 ∨ u/3^i%3^b + 1 = 3^b) :
    i+b ≤ i*s+1 := by
  obtain ⟨r,hr,side⟩ := nearMultiple u i b block
  have le := signedGap m u s (i+b) r two bad even root (by omega) cap side
  have h : 3^(i+b) < (3:ℕ)^(i*s+2) := calc
    _ ≤ 4*r^s := le
    _ ≤ 4*(3^i)^s := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hr _)
    _ < 3^(i*s+2) := by
      rw [pow_add, pow_mul]
      have hp : 0 < ((3:ℕ)^i)^s := by positivity
      norm_num
      omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (3:ℕ))).mp h
  omega


def H1 : Prop := ∀ n : ℕ, 2*3^20 ≤ n →
    n%1458 ∈ [755, 785, 801, 809, 855, 893, 915, 917] →
    (∀ u s : ℕ, 0 < s → Even s → 2^n = 2*u^s →
      (∀ j r : ℕ, 0 < j → 3^j ≤ 2*2^n →
        (u ≡ r [MOD 3^j] ∨ u+r ≡ 0 [MOD 3^j]) → 3^j ≤ 4*r^s) ∧
      (∀ i b : ℕ, 0 < b → 3^(i+b) ≤ 2*2^n →
        (u/3^i%3^b = 0 ∨ u/3^i%3^b + 1 = 3^b) → i+b ≤ i*s+1)) →
    0 ∈ Nat.digits 3 (2^n/3^7)

def H2 : Prop := ∀ n : ℕ, 2*3^20 ≤ n →
    n%1458 ∈ [945, 947, 969, 971, 1061, 1107, 1115, 1125] →
    (∀ u s : ℕ, 0 < s → Even s → 2^n = 2*u^s →
      (∀ j r : ℕ, 0 < j → 3^j ≤ 2*2^n →
        (u ≡ r [MOD 3^j] ∨ u+r ≡ 0 [MOD 3^j]) → 3^j ≤ 4*r^s) ∧
      (∀ i b : ℕ, 0 < b → 3^(i+b) ≤ 2*2^n →
        (u/3^i%3^b = 0 ∨ u/3^i%3^b + 1 = 3^b) → i+b ≤ i*s+1)) →
    0 ∈ Nat.digits 3 (2^n/3^7)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H2_R1.H3 := by
  intro left right n lo row
  by_cases hi : n < 2*3^20
  · exact window n lo hi row
  by_contra bad
  have two : 2^n % 3 = 2 := by
    have h : n%1458%2 = 1 := by
      have check : ∀ a ∈ Finset.range 1458, a ∈ [755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125] → a%2 = 1 := by decide +kernel
      exact check _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) row
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 1458)] at h
    have e : (2:ℕ)^n ≡ 2 [MOD 3] := by
      rw [show n = 2*(n/2)+1 by omega, pow_succ, pow_mul]
      simpa using (((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (n/2)).mul_right 2)
    exact e
  have cond : ∀ u s : ℕ, 0 < s → Even s → 2^n = 2*u^s →
      (∀ j r : ℕ, 0 < j → 3^j ≤ 2*2^n →
        (u ≡ r [MOD 3^j] ∨ u+r ≡ 0 [MOD 3^j]) → 3^j ≤ 4*r^s) ∧
      (∀ i b : ℕ, 0 < b → 3^(i+b) ≤ 2*2^n →
        (u/3^i%3^b = 0 ∨ u/3^i%3^b + 1 = 3^b) → i+b ≤ i*s+1) := by
    intro u s _ even root
    exact ⟨fun j r => signedGap _ _ _ j r two bad even root,
      fun i b => shortBlock _ _ _ i b two bad even root⟩
  change n%1458 ∈ ([755, 785, 801, 809, 855, 893, 915, 917] ++ [945, 947, 969, 971, 1061, 1107, 1115, 1125] : List ℕ) at row
  apply bad
  apply shiftZero 7
  exact (List.mem_append.mp row).elim
    (fun h => left n (by omega) h cond) (fun h => right n (by omega) h cond)

end OMA.R_oeis_a004642_R1_H2_R1_H3_R1
