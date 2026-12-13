import OMAReductions.R_Erdos11_erdos_11_R1_H1_R1
import Mathlib

/-! A counting criterion for repeated prime-square hits in shifts of powers of two.
The parent handles ordinary primes. For a Wieferich prime in the i-th interval,
its square order is either below the short Mersenne cutoff or its reciprocal is
at most the reciprocal of that cutoff. We sum the two contributions separately.
The use of the Wieferich counting function is motivated by Granville and
Soundararajan, A Binary Additive Problem of Erdős and the Order of 2 mod p².
-/

-- Credit: @nixhound
open Finset

namespace OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1

/-- Count base-two Wieferich primes in intervals with geometrically increasing logarithms. -/
def H1 : Prop := ∀ (i : ℕ) (S : Finset ℕ),
  (∀ p ∈ S, p.Prime ∧ 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1)) ∧
    2^(p-1) ≡ 1 [MOD p^2]) → S.card ≤ 8^i

/-- In the same intervals count prime squares occurring in the first few Mersenne numbers. -/
def H2 : Prop := ∀ (i : ℕ) (S : Finset ℕ),
  (∀ p ∈ S, p.Prime ∧ 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1)) ∧
    ∃ d : ℕ, 0 < d ∧ d < 240*32^i ∧ p^2 ∣ 2^d-1) → S.card ≤ 2^i



theorem exceptional_square_period (p : ℕ) (hp : p.Prime) (cop : Nat.Coprime 2 p) :
    let r := orderOf (ZMod.unitOfCoprime 2 (cop.pow_right 2))
    0 < r ∧ p^2 ∣ 2^r - 1 := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro r
  have congr : 2^r ≡ 1 [MOD p^2] :=
    (Erdos11Sieve.order_dvd_iff_one (p^2) (cop.pow_right 2) r).mp (dvd_refl _)
  exact ⟨orderOf_pos _, (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := r))).mp congr.symm⟩

theorem square_period_above_power {p r a : ℕ} (hr : 0 < r)
    (hd : p^2 ∣ 2^r - 1) (ha : 2^a ≤ p) : 2*a < r := by
  have one : 1 < 2^r := Nat.one_lt_pow hr.ne' (by decide)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^(2*a) = (2^a)^2 := by rw [←pow_mul, Nat.mul_comm]
    _ ≤ p^2 := Nat.pow_le_pow_left ha 2
    _ ≤ 2^r-1 := Nat.le_of_dvd (by omega) hd
    _ < 2^r := by omega

/- The only possible Wieferich primes from 24 through 4095 have square-modulus
periods at least 364 and 1755. The hypotheses permit any positive periods. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma finite_exceptional_order_mass (S : Finset ℕ) (r : ℕ → ℕ)
    (valid : ∀ p ∈ S, p.Prime ∧ 23 < p ∧ p < 4096 ∧
      2^(p-1) ≡ 1 [MOD p^2] ∧ 0 < r p ∧ p^2 ∣ 2^(r p)-1) :
    ∑ p ∈ S, (1 : ℝ) / (r p : ℝ) ≤ 1 / 180 := by
  have list_ok : ∀ p : Fin 4096, 23 < p.val →
      2^(p.val-1) ≡ 1 [MOD p.val^2] → p.val = 1093 ∨ p.val = 3511 := by
    decide +kernel
  have head1093 : ∀ i : Fin 364, 0 < i.val → ¬ 1093^2 ∣ 2^i.val-1 := by decide +kernel
  have head3511 : ∀ i : Fin 1755, 0 < i.val → ¬ 3511^2 ∣ 2^i.val-1 := by decide +kernel
  let w (p : ℕ) : ℝ := if p = 1093 then 1 / 364 else 1 / 1755
  have head (p : ℕ) (hp : p ∈ S) : p = 1093 ∨ p = 3511 := by
    obtain ⟨_,large,small,wieferich,_,_⟩ := valid p hp
    exact list_ok ⟨p,small⟩ large wieferich
  have term_bound (p : ℕ) (hp : p ∈ S) : (1:ℝ) / (r p:ℝ) ≤ w p := by
    obtain ⟨_,_,_,_,pos,period⟩ := valid p hp
    rcases head p hp with rfl | rfl
    · have h : 364 ≤ r 1093 := le_of_not_gt fun lt => head1093 ⟨_,lt⟩ pos period
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<364) (by exact_mod_cast h)
    · have h : 1755 ≤ r 3511 := le_of_not_gt fun lt => head3511 ⟨_,lt⟩ pos period
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1755) (by exact_mod_cast h)
  have sub : S ⊆ {1093,3511} := by
    intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using head p hp
  calc
    _ ≤ ∑ p ∈ S, w p := Finset.sum_le_sum term_bound
    _ ≤ ∑ p ∈ ({1093,3511} : Finset ℕ), w p := Finset.sum_le_sum_of_subset_of_nonneg sub (by
      intro p _ _
      dsimp [w]
      split <;> positivity)
    _ ≤ _ := by norm_num [w]

theorem exceptional_single_shell (S : Finset ℕ) (r : ℕ → ℕ) (i c A : ℕ)
    (hc : 0 < c) (hA : 0 < A) (card : S.card ≤ c^i)
    (orders : ∀ p ∈ S, A*(4*c)^i ≤ r p) :
    (∑ p ∈ S, 1/(r p : ℝ)) ≤ 1/(A*(4:ℝ)^i) := by
  have Ap : 0 < (A:ℝ) := by exact_mod_cast hA
  have cp : 0 < (c:ℝ) := by exact_mod_cast hc
  have bound (p : ℕ) (hp : p ∈ S) : 1/(r p : ℝ) ≤ 1/(A*((4:ℝ)*c)^i) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast orders p hp
  calc
    _ ≤ S.card • (1/(A*((4:ℝ)*c)^i)) := Finset.sum_le_card_nsmul _ _ _ bound
    _ = (S.card:ℝ) * (1/(A*(4*c)^i)) := nsmul_eq_mul _ _
    _ ≤ (c:ℝ)^i * (1/(A*(4*c)^i)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp

theorem exceptional_shell_sum (S : Finset ℕ) (r : ℕ → ℕ)
    (head : (∑ p ∈ S.filter (· < 4096), 1/(r p : ℝ)) ≤ 1/180)
    (mass : ∀ i : ℕ, (∑ p ∈ S.filter (fun p => 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1))),
        1/(r p : ℝ)) ≤ (11/240:ℝ)/4^i) :
    (∑ p ∈ S, 1/(r p : ℝ)) ≤ 1/15 := by
  classical
  let B (i : ℕ) := 2^(12*8^i)
  let cut (i : ℕ) := S.filter fun p => p < B i
  let sh (i : ℕ) := S.filter fun p => B i ≤ p ∧ p < B (i+1)
  have indexed (i : ℕ) : B i ≤ B (i+1) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [pow_succ]
    omega
  have cumulative (i : ℕ) : (∑ p ∈ cut i, 1/(r p : ℝ)) ≤ 1/15 - 11/(180*4^i) := by
    induction i with
    | zero =>
      change (∑ p ∈ S.filter (· < 4096), 1/(r p : ℝ)) ≤ _
      exact head.trans (by norm_num)
    | succ i ih =>
      have inc : cut i ⊆ cut (i+1) := by
        intro p hp
        obtain ⟨hs,lt⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hs,lt_of_lt_of_le lt (indexed i)⟩
      have diff : cut (i+1) \ cut i = sh i := by
        ext p
        simp [cut,sh]
        aesop
      have split := Finset.sum_sdiff inc (f:=fun p => 1/(r p:ℝ))
      rw [diff] at split
      rw [← split]
      refine (add_le_add (mass i) ih).trans ?_
      rw [pow_succ]
      apply le_of_eq
      field_simp
      ring
  let k := S.sup id
  have full : cut k = S := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have pk : p ≤ k := Finset.le_sup (f:=id) hp
    have a : k < 2^k := Nat.lt_two_pow_self
    have b : 2^k ≤ 8^k := Nat.pow_le_pow_left (by decide) k
    have c : k ≤ 12*8^k := by omega
    exact pk.trans_lt (a.trans_le (Nat.pow_le_pow_right (by decide) c))
  rw [←full]
  exact (cumulative k).trans (sub_le_self _ (by positivity))

theorem shell_mass (wide : H1) (early : H2) (W : Finset ℕ) (r : ℕ → ℕ)
    (pr : ∀ p ∈ W, p.Prime ∧ 2^(p-1) ≡ 1 [MOD p^2])
    (period : ∀ p ∈ W, 0 < r p ∧ p^2 ∣ 2^(r p)-1) (i : ℕ) :
    (∑ p ∈ W.filter (fun p => 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1))), 1/(r p : ℝ))
      ≤ (11/240:ℝ)/4^i := by
  classical
  let S := W.filter (fun p => 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1)))
  let U := S.filter fun p => r p < 240*32^i
  let V := S.filter fun p => ¬r p < 240*32^i
  have low : U.card ≤ 2^i := by
    apply early i U
    intro p hp
    obtain ⟨hs,small⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw,lb,ub⟩ := Finset.mem_filter.mp hs
    exact ⟨(pr p hw).1,lb,ub,r p,(period p hw).1,small,(period p hw).2⟩
  have high : V.card ≤ 8^i := by
    apply wide i V
    intro p hp
    obtain ⟨hs,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw,lb,ub⟩ := Finset.mem_filter.mp hs
    exact ⟨(pr p hw).1,lb,ub,(pr p hw).2⟩
  have lowOrder (p : ℕ) (hp : p ∈ U) : 24*(4*2)^i ≤ r p := by
    obtain ⟨hs,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw,lb,_⟩ := Finset.mem_filter.mp hs
    obtain ⟨pos,dv⟩ := period p hw
    have ord := (square_period_above_power pos dv lb).le
    simpa only [show 4*2 = 8 by decide, ← Nat.mul_assoc] using ord
  have hiOrder (p : ℕ) (hp : p ∈ V) : 240*(4*8)^i ≤ r p :=
    Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have smallMass := exceptional_single_shell U r i 2 24 (by decide) (by decide) low lowOrder
  have bigMass := exceptional_single_shell V r i 8 240 (by decide) (by decide) high hiOrder
  have split := Finset.sum_filter_add_sum_filter_not S (fun p => r p < 240*32^i)
    (fun p => 1/(r p:ℝ))
  change (∑ p ∈ S, _) ≤ _
  rw [←split]
  refine (add_le_add smallMass bigMass).trans ?_
  apply le_of_eq
  push_cast
  field_simp
  ring


theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_R1_H1_R1.H2 := by
  intro wide early
  apply OMA.R_Erdos11_erdos_11_R1_H1_R1.repeat_bound_of_wieferich_orders
  intro W good
  classical
  let r (p : ℕ) := if hp : p ∈ W then
    orderOf (ZMod.unitOfCoprime 2 ((good p hp).2.2.1.pow_right 2)) else 1
  have atW (p : ℕ) (hp : p ∈ W) : r p = orderOf (ZMod.unitOfCoprime 2 ((good p hp).2.2.1.pow_right 2)) :=
    dif_pos hp
  have period (p : ℕ) (hp : p ∈ W) : 0 < r p ∧ p^2 ∣ 2^(r p)-1 := by
    rw [atW p hp]
    exact exceptional_square_period p (good p hp).1 (good p hp).2.2.1
  have head : (∑ p ∈ W.filter (· < 4096), 1/(r p : ℝ)) ≤ 1/180 := by
    apply finite_exceptional_order_mass
    intro p hp
    obtain ⟨h,lt⟩ := Finset.mem_filter.mp hp
    exact ⟨(good p h).1,(good p h).2.1,lt,(good p h).2.2.2,(period p h).1,(period p h).2⟩
  have bound := exceptional_shell_sum W r head (shell_mass wide early W r
    (fun p h => ⟨(good p h).1,(good p h).2.2.2⟩) period)
  calc
    _ = ∑ p ∈ W.attach, 1 / (r p.val : ℝ) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [atW p.val p.property]
    _ = ∑ p ∈ W, 1 / (r p : ℝ) := Finset.sum_attach W (fun p => 1/(r p:ℝ))
    _ ≤ _ := bound


end OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1
