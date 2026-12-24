import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2

/-!
The prefix bounds the recovered base by the next power of ten. Kernel checks
handle the next two decades, with a zero among the first 117 digits. For any
even base the first eight digits of its fortieth power are determined exactly
by the residue of half the base modulo 5^7. This suffix filter and the remaining
finite range narrow the open cases.
-/

namespace FortiethPowerSieve

open Nat

theorem prefix_upper {j : ℕ} (e : Fin 40) (w : Fin (j+1) → Fin 9) :
    Nat.nthRoot 40 ((Nat.ofDigits 10 (List.ofFn fun i => (w i).val+1)+1) *
      10^(39*j+e.val)-1) < 10^(j+1) := by
  let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val+1)
  let d := 39*j+e.val
  change Nat.nthRoot 40 ((q+1)*10^d-1) < _
  have hq : q < 10^(j+1) := by
    have H := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (l:=List.ofFn fun i => (w i).val+1) (by
        intro a ha
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        have hi := (w i).isLt
        omega)
    simpa [q] using H
  have hd : j+1+d ≤ (j+1)*40 := by dsimp [d]; omega
  have hbound : (q+1)*10^d ≤ 10^((j+1)*40) := by
    have H := Nat.mul_le_mul_right (10^d) (show q+1 ≤ 10^(j+1) by omega)
    rw [← pow_add] at H
    exact H.trans (Nat.pow_le_pow_right (by decide : 0 < 10) hd)
  apply (Nat.nthRoot_lt_iff (by decide : 40 ≠ 0)).2
  rw [← pow_mul]
  have hz : 0 < 10^((j+1)*40) := by positivity
  omega

private theorem fifth_power_lift {a b L : ℕ} (h : a ≡ b [MOD 5*L]) :
    a^5 ≡ b^5 [MOD 25*L] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨t,ht⟩ := h
  push_cast at ht ⊢
  have he : (b : ℤ) = (a : ℤ) + 5*(L : ℤ)*t := by linarith only [ht]
  rw [he]
  refine ⟨(a:ℤ)^4*t + 10*(a:ℤ)^3*L*t^2 + 50*(a:ℤ)^2*(L:ℤ)^2*t^3 +
    125*(a:ℤ)*(L:ℤ)^3*t^4 + 125*(L:ℤ)^4*t^5,?_⟩
  ring

theorem suffix_congruence {b : ℕ} (hb : b % 2 = 0) :
    b^40 ≡ (2*((b/2) % 78125))^40 [MOD 10^8] := by
  let r := 2*((b/2) % 78125)
  change b^40 ≡ r^40 [MOD 10^8]
  have hb2 := Nat.dvd_of_mod_eq_zero hb
  have hd : 2*(b/2) = b := by rw [mul_comm, Nat.div_mul_cancel hb2]
  have h5 : b^40 ≡ r^40 [MOD 5^8] := by
    have he := ((b/2).mod_modEq 78125).mul_left 2
    rw [hd] at he
    change r ≡ b [MOD 5*15625] at he
    have hl := fifth_power_lift he
    simpa [← pow_mul] using (hl.pow 8).symm
  have hdiv {a : ℕ} (ha : 2 ∣ a) : 2^8 ∣ a^40 :=
    (pow_dvd_pow _ (by decide : 8 ≤ 40)).trans (pow_dvd_pow_of_dvd ha 40)
  have hr2 : 2 ∣ r := dvd_mul_right _ _
  have h2 : b^40 ≡ r^40 [MOD 2^8] :=
    (Nat.modEq_zero_iff_dvd.mpr (hdiv hb2)).trans (Nat.modEq_zero_iff_dvd.mpr (hdiv hr2)).symm
  have hc : (2^8 : ℕ).Coprime (5^8) := by decide
  have both := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h2,h5⟩
  simpa [← mul_pow] using both

theorem congruent_digit {a b k i : ℕ} (he : a ≡ b [MOD 10^k]) (hi : i < k) :
    a / 10^i % 10 = b / 10^i % 10 := by
  have hsmall : a ≡ b [MOD 10^(i+1)] := he.of_dvd (pow_dvd_pow _ (by omega))
  change a % 10^(i+1) = b % 10^(i+1) at hsmall
  have h := congrArg (fun x : ℕ => x / 10^i) hsmall
  simpa [pow_succ, Nat.mod_mul_right_div_self] using h


end FortiethPowerSieve

namespace FortiethPowerSieve

theorem tail_scan_correct (fuel n : ℕ) :
    Nat.rec (motive:=fun _ => ℕ → Bool) (fun _ => false)
      (fun _ more x => (x % 10 == 0) || more (x/10)) fuel n = true ↔
    ∃ i < fuel, n / 10^i % 10 = 0 := by
  induction fuel generalizing n with
  | zero => simp
  | succ k ih =>
    change ((n % 10 == 0) || (Nat.rec (motive:=fun _ => ℕ → Bool) (fun _ => false)
      (fun _ more x => (x % 10 == 0) || more (x/10)) k (n/10))) = true ↔ _
    rw [Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨i,hi,hd⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨i+1,by omega,by simpa only [Nat.div_div_eq_div_mul,pow_succ,mul_comm (10:ℕ)] using hd⟩
    · rintro ⟨i,hi,hd⟩
      cases i with
      | zero => exact Or.inl (by simpa using hd)
      | succ i => exact Or.inr ⟨i,by omega,by
          simpa only [Nat.div_div_eq_div_mul,pow_succ,mul_comm (10:ℕ)] using hd⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem grid_scan : ∀ a : Fin 100, ∀ b : Fin 100, ∀ c : Fin 10,
    let x := 1000*(a : ℕ) + 10*(b : ℕ) + c
    x % 2 = 0 → x % 5 ≠ 0 →
      Nat.rec (motive:=fun _ => ℕ → Bool) (fun _ => false)
        (fun _ more v => (v % 10 == 0) || more (v/10)) 117 (x^40) = true := by
  decide +kernel

theorem small_tail_zero {b : ℕ} (hB : b < 100000) (h2 : b % 2 = 0) (h5 : b % 5 ≠ 0) :
    ∃ i < 117, b^40 / 10^i % 10 = 0 := by
  let a : Fin 100 := ⟨b/1000,by omega⟩
  let r : Fin 100 := ⟨(b%1000)/10,by omega⟩
  let c : Fin 10 := ⟨b%10,by omega⟩
  have he : 1000*(a : ℕ)+10*(r : ℕ)+(c : ℕ) = b := by dsimp [a,r,c]; omega
  have checked := grid_scan a r c
  dsimp only at checked
  rw [he] at checked
  exact (tail_scan_correct 117 (b^40)).mp (checked h2 h5)


end FortiethPowerSieve

namespace OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2_H2_R1

open FortiethPowerSieve

/-- The remaining finite range through nine base digits, after the exact suffix sieve. -/
def H1 : Prop :=
  ∀ (j : ℕ) (e : Fin 40) (w : Fin (j+1) → Fin 9), 5 ≤ j → j < 9 →
    let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val+1)
    let d := 39*j+e.val
    let b := Nat.nthRoot 40 ((q+1)*10^d-1)
    let s := 2*((b/2) % 78125)
    b % 2 = 0 → b % 5 ≠ 0 → b ≠ 2 ^ Nat.log 2 b → q*10^d ≤ b^40 →
    (∀ i < 8, s^40 / 10^i % 10 ≠ 0) → ∃ i, 8 ≤ i ∧ i < d ∧ b^40 / 10^i % 10 = 0

/-- Larger surviving bases divisible by four. -/
def H2 : Prop :=
  ∀ (j : ℕ) (e : Fin 40) (w : Fin (j+1) → Fin 9), 9 ≤ j →
    let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val+1)
    let d := 39*j+e.val
    let b := Nat.nthRoot 40 ((q+1)*10^d-1)
    let s := 2*((b/2) % 78125)
    b % 4 = 0 → b % 5 ≠ 0 → b ≠ 2 ^ Nat.log 2 b → q*10^d ≤ b^40 →
    (∀ i < 8, s^40 / 10^i % 10 ≠ 0) → ∃ i, 8 ≤ i ∧ i < d ∧ b^40 / 10^i % 10 = 0

/-- Larger surviving bases with exactly one factor of two. -/
def H3 : Prop :=
  ∀ (j : ℕ) (e : Fin 40) (w : Fin (j+1) → Fin 9), 9 ≤ j →
    let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val+1)
    let d := 39*j+e.val
    let b := Nat.nthRoot 40 ((q+1)*10^d-1)
    let s := 2*((b/2) % 78125)
    b % 4 = 2 → b % 5 ≠ 0 → b ≠ 2 ^ Nat.log 2 b → q*10^d ≤ b^40 →
    (∀ i < 8, s^40 / 10^i % 10 ≠ 0) → ∃ i, 8 ≤ i ∧ i < d ∧ b^40 / 10^i % 10 = 0

theorem main : H1 → H2 → H3 → OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2.H2 := by
  intro hmid hfour htwo j e w hj q d b hb2 hb5 hpure hocc
  have hd : 117 ≤ d := by dsimp [d]; omega
  by_cases hj5 : 5 ≤ j
  · let s := 2*((b/2)%78125)
    have hcong : b^40 ≡ s^40 [MOD 10^8] := suffix_congruence hb2
    by_cases hlow : ∃ i < 8, s^40 / 10^i % 10 = 0
    · obtain ⟨i,hi,hzero⟩ := hlow
      exact ⟨i,by omega,(congruent_digit hcong hi).trans hzero⟩
    · have hsurv (i : ℕ) (hi : i < 8) : s^40 / 10^i % 10 ≠ 0 := fun hz => hlow ⟨i,hi,hz⟩
      have H : ∃ i, 8 ≤ i ∧ i < d ∧ b^40 / 10^i % 10 = 0 := by
        by_cases hj9 : j < 9
        · exact hmid j e w hj5 hj9 hb2 hb5 hpure hocc hsurv
        · by_cases hf : b % 4 = 0
          · exact hfour j e w (by omega) hf hb5 hpure hocc hsurv
          · have hb4 : b % 4 = 2 := by omega
            exact htwo j e w (by omega) hb4 hb5 hpure hocc hsurv
      obtain ⟨i,_,hi,hzero⟩ := H
      exact ⟨i,hi,hzero⟩
  · have hb := prefix_upper e w
    change b < 10^(j+1) at hb
    have hB : b < 100000 := hb.trans_le (Nat.pow_le_pow_right (by decide) (show j+1 ≤ 5 by omega))
    obtain ⟨i,hi,hzero⟩ := small_tail_zero hB hb2 hb5
    exact ⟨i,hi.trans_le hd,hzero⟩

end OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2_H2_R1
