import OMAReductions.R_oeis_a004642_R1_H2_R1

-- Reduction oeis-a004642.R1.H2.R1.H4.R1 of step oeis-a004642.R1.H2.R1.H4
-- Credit: @Deldor14

namespace OMA.R_oeis_a004642_R1_H2_R1_H4_R1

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
private theorem searchSound (D E : ℕ) (cap : D+6+E ≤ 54) (rows : List ℕ) :
    let scan := Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => false) (fun _ prev z => Nat.beq (z%3) 0 || prev (z/3))
    let run := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun a m x _ => Nat.ble a 1457 || scan E (x/m))
      (fun _ prev a m x u =>
        let U := u*u*u % 3^54
        Nat.beq (x/m%3) 0 ||
          (prev a (m*3) x U &&
           prev (a+2*m) (m*3) (x*u % 3^54) U &&
           prev (a+4*m) (m*3) (x*u*u % 3^54) U))
    (rows.all (fun r => run D r (3^6) (2^r%3^54) (2^(2*3^6)%3^54)) = true) →
      ∀ n : ℕ, 1457 < n → n < 2*3^(D+6) → n%1458 ∈ rows → ∃ i < 54, 2^n/3^i%3 = 0 := by
  intro scan run result n lo hi mem
  by_contra! none
  have skip (k a b : ℕ) (hk : k < 54) (he : n = a+2*3^k*b) :
      Nat.beq (2^a%3^54 / 3^k%3) 0 = false := by
    have hm : 2^n ≡ 2^a%3^54 [MOD 3^(k+1)] := by
      rw [he]
      apply (period k a b).trans
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : k+1 ≤ 54))).symm
    rw [← readDigit hm]
    exact Bool.eq_false_iff.mpr (fun h => none k hk (Nat.beq_eq.mp h))
  have clearTail (e k : ℕ) (h : k+e ≤ 54) :
      scan e (2^n%3^54/3^k) = false := by
    induction e generalizing k with
    | zero => rfl
    | succ e ih =>
      change (Nat.beq (2^n%3^54/3^k%3) 0 || scan e (2^n%3^54/3^k/3)) = false
      rw [skip k n 0 (by omega) (by simp), Nat.div_div_eq_div_mul,← pow_succ,
        ih (k+1) (by omega)]
      rfl
  have prod3 (a b c : ℕ) :
      (a%3^54 * (b%3^54) * (c%3^54))%3^54 = a*b*c%3^54 := by
    rw [Nat.mul_mod_mod,← Nat.mod_mul_mod (a%3^54*(b%3^54)),
      Nat.mul_mod_mod,Nat.mod_mul_mod a b,Nat.mod_mul_mod]
  have go (d k a b : ℕ) (depth : d+k = D+6) (ht : b < 3^d)
      (he : n = a+2*3^k*b)
      (yes : run d a (3^k) (2^a%3^54) (2^(2*3^k)%3^54) = true) : False := by
    induction d generalizing k a b with
    | zero =>
      have hb : b = 0 := by simpa using ht
      rw [hb,mul_zero,add_zero] at he
      have hk : k = D+6 := by omega
      subst a k
      change (Nat.ble n 1457 || scan E (2^n%3^54/3^(D+6))) = true at yes
      rw [clearTail E (D+6) cap, Bool.or_false, Nat.ble_eq] at yes
      omega
    | succ d ih =>
      let m := 3^k
      let x := 2^a%3^54
      let u := 2^(2*3^k)%3^54
      let U := u*u*u%3^54
      change (Nat.beq (x/m%3) 0 ||
        (run d a (m*3) x U && run d (a+2*m) (m*3) (x*u%3^54) U &&
         run d (a+4*m) (m*3) (x*u*u%3^54) U)) = true at yes
      have eu : U = 2^(2*3^(k+1))%3^54 := by
        unfold U u
        rw [prod3,pow_succ 3 k,← mul_assoc 2 (3^k),pow_mul 2 (2*3^k),pow_succ (2^(2*3^k)) 2, pow_two]
      have e1 : x*u%3^54 = 2^(a+2*m)%3^54 := by
        unfold x u m
        rw [Nat.mul_mod_mod,Nat.mod_mul_mod,pow_add]
      have e2 : x*u*u%3^54 = 2^(a+4*m)%3^54 := by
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
    (row : n%1458 ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457]) : ∃ i < 54, 2^n/3^i%3 = 0 := by
  exact searchSound 14 34 (by decide) [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] (by decide +kernel) n lo hi row
-- The signed coefficient is the coefficient of X^k in (1-X)^(2m+1)
-- modulo 3. As long as the low digit of m is nonzero, its Lucas
-- factor in this signed expansion is either 0 or 1.
private theorem lucasStep (m k : ℕ) (nz : m%3 ≠ 0) :
    2^k * Nat.choose (2*m+1) k % 3 =
      if m%3 = 1 ∧ k%3 ≠ 0 then 0
      else 2^(k/3) * Nat.choose (2*(m/3)+1) (k/3) % 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have a := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2*m+1) (k := k)
  rw [show (2*m+1)/3 = 2*(m/3)+1 by omega] at a
  have b := ((show (2:ℕ)^3 ≡ 2 [MOD 3] by decide).pow (k/3)).mul_left (2^(k%3))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div] at b
  have e := b.mul a
  rw [mul_mul_mul_comm] at e
  have tab : ∀ x y : Fin 3, x.val ≠ 0 →
      2^y.val * Nat.choose ((2*x.val+1)%3) y.val % 3 =
        if x.val = 1 ∧ y.val ≠ 0 then 0 else 1 := by decide
  have low : 2^(k%3) * Nat.choose ((2*m+1)%3) (k%3) % 3 =
      if m%3 = 1 ∧ k%3 ≠ 0 then 0 else 1 := by
    rw [show (2*m+1)%3 = (2*(m%3)+1)%3 by omega]
    exact tab ⟨m%3,by omega⟩ ⟨k%3,by omega⟩ nz
  unfold Nat.ModEq at e
  rw [e, Nat.mul_mod, low]
  split <;> simp

private theorem unitsZero (m : ℕ) (h : m%3 = 0) :
    2^1 * Nat.choose (2*m+1) 1 % 3 = 2 := by
  rw [pow_one, Nat.choose_one_right]
  omega

-- Even a zero with earlier zeros gives a bound for a witness.
theorem negativeOfZero (m j : ℕ) (z : m/3^j%3 = 0) :
    ∃ k ≤ 3^j, 2^k * Nat.choose (2*m+1) k % 3 = 2 := by
  induction j generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at z
    exact ⟨1, by simp, unitsZero m z⟩
  | succ j ih =>
    by_cases h : m%3 = 0
    · exact ⟨1, Nat.one_le_iff_ne_zero.mpr (by positivity), unitsZero m h⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at z
    obtain ⟨k,hk,hb⟩ := ih (m/3) z
    refine ⟨3*k, by rw [pow_succ']; omega, ?_⟩
    rw [lucasStep _ _ h]
    simpa using hb

-- The first minus sign must occur at a pure power of 3, and its
-- position detects an actual digit, rather than a leading zero.
theorem firstNegative (m k : ℕ) (hk : k ≤ m)
    (bad : 2^k * Nat.choose (2*m+1) k % 3 = 2) :
    ∃ j : ℕ, 3^j ≤ k ∧ m/3^j%3 = 0 ∧
      2^(3^j) * Nat.choose (2*m+1) (3^j) % 3 = 2 ∧
      ∀ l < 3^j, 2^l * Nat.choose (2*m+1) l % 3 ≠ 2 := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    have pos : k ≠ 0 := by
      rintro rfl
      simp at bad
    by_cases h : m%3 = 0
    · refine ⟨0, by simp; omega, by simpa using h, by simpa using unitsZero m h, ?_⟩
      intro l hl
      rw [show l = 0 by norm_num at hl; omega]
      simp
    rw [lucasStep _ _ h] at bad
    split at bad
    · contradiction
    obtain ⟨j,le,z,atj,earlier⟩ :=
      ih (m/3) (Nat.div_lt_self (by omega) (by decide)) (k/3) (by omega) bad
    refine ⟨j+1, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ']; omega
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact z
    · rw [pow_succ', lucasStep _ _ h]
      simpa using atj
    · intro l hl
      rw [pow_succ'] at hl
      rw [lucasStep _ _ h]
      split
      · decide
      · exact earlier (l/3) (by omega)

theorem firstZeroAndSign (m k : ℕ) (hk : k ≤ m)
    (bad : 2^k * Nat.choose (2*m+1) k % 3 = 2) :
    ∃ j : ℕ, 3^j ≤ k ∧ m/3^j%3 = 0 ∧ (∀ i < j, m/3^i%3 ≠ 0) ∧
      2^(3^j) * Nat.choose (2*m+1) (3^j) % 3 = 2 ∧
      ∀ l < 3^j, 2^l * Nat.choose (2*m+1) l % 3 ≠ 2 := by
  obtain ⟨j,hj,z,sign,prior⟩ := firstNegative m k hk bad
  refine ⟨j,hj,z,?_,sign,prior⟩
  intro i hi hz
  obtain ⟨l,hl,e⟩ := negativeOfZero m i hz
  exact prior l (hl.trans_lt (Nat.pow_lt_pow_right (by decide) hi)) e

def H1 : Prop := ∀ n : ℕ, 2*3^20 ≤ n →
    n%1458 ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289] →
    ∃ k ≤ 2^n, 2^k * Nat.choose (2*2^n+1) k % 3 = 2

def H2 : Prop := ∀ n : ℕ, 2*3^20 ≤ n →
    n%1458 ∈ [1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] →
    ∃ k ≤ 2^n, 2^k * Nat.choose (2*2^n+1) k % 3 = 2

theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H2_R1.H4 := by
  intro left right n lo row
  by_cases hi : n < 2*3^20
  · obtain ⟨i,hi',hz⟩ := window n lo hi row
    apply zeroDigit i (2^n) _ hz
    exact (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hi'.le).trans
      ((by decide : (3:ℕ)^54 ≤ 2^100).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  change n%1458 ∈ ([1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289] ++ [1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] : List ℕ) at row
  have witness := (List.mem_append.mp row).elim
    (fun h => left n (by omega) h) (fun h => right n (by omega) h)
  obtain ⟨k,hk,bad⟩ := witness
  obtain ⟨j,hj,hz,_⟩ := firstZeroAndSign _ _ hk bad
  exact zeroDigit j (2^n) (hj.trans hk) hz

end OMA.R_oeis_a004642_R1_H2_R1_H4_R1
