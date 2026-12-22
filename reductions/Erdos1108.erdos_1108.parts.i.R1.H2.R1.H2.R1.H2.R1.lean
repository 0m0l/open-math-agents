import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1
import Mathlib

/-
# Higher prime powers in factorial sums with least index two

Credit: @William7743 with OpenAI Codex.
Parent reduction by @lania980. Source: https://www.erdosproblems.com/1108

Lin's bound for Problem 404 and Kitamura's two-sided certificate give
the extremal valuation 254. See https://www.erdosproblems.com/404 and
https://github.com/KitaKen1/erdos-404-p2-landscape . We reprove the
upper bound with a prefix test that also certifies forced residues.

Theorem small_classification below does not depend on H1 through H4.
For prime p at least 5 and m below 10^15 the only powers are 32 and 128.
Theorem separation excludes p above 251 and gives further bounds on m.
At p at least 127 the residue test forces m to be at least 10^175.

The four remaining questions concern factorial digits of the root's power.
Each small-prime computation lifts residues of half the root. The large-prime
computations recover a unique residue from the odd part of a factorial.
All numerical certificates are checked in the Lean kernel.
-/

namespace FactorialLift
open Finset

theorem below_two {S : Finset ℕ} (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) :
    (∑ j ∈ S.filter (· < 3), j.factorial) = 2 := by
  have hs : S.filter (· < 3) = {2} := by
    ext n
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hn,lt⟩
      have := h n hn
      omega
    · rintro rfl
      exact ⟨h2,by decide⟩
  rw [hs,sum_singleton]
  rfl

theorem advance (S : Finset ℕ) (j : ℕ) :
    (∑ n ∈ S.filter (· < j+1), n.factorial) =
    (∑ n ∈ S.filter (· < j), n.factorial) + if j ∈ S then j.factorial else 0 := by
  by_cases hj : j ∈ S
  · have eq : S.filter (· < j+1) = insert j (S.filter (· < j)) := by
      ext i
      simp only [mem_filter,mem_insert]
      rcases eq_or_ne i j with rfl | ne
      · simp [hj]
      · simp [ne,show i < j+1 ↔ i < j by omega]
    rw [eq, sum_insert (by simp), if_pos hj, add_comm]
  · have eq : S.filter (· < j+1) = S.filter (· < j) := by
      ext i
      simp only [mem_filter]
      by_cases he : i = j
      · simp [he,hj]
      · rw [show i < j+1 ↔ i < j by omega]
    rw [eq, if_neg hj, add_zero]

/-- A target residue modulo D requires agreement with the partial sum
modulo gcd(D,j!) at every cut j. -/
theorem compatible (S : Finset ℕ) {D t : ℕ}
    (hit : (∑ n ∈ S, n.factorial) ≡ t [MOD D]) (j : ℕ) :
    (∑ n ∈ S.filter (· < j), n.factorial) % D.gcd j.factorial =
      t % D.gcd j.factorial := by
  let g := D.gcd j.factorial
  have hv : g ∣ ∑ n ∈ S.filter (fun i => ¬ i < j), n.factorial := by
    apply Finset.dvd_sum
    intro n hn
    exact (Nat.gcd_dvd_right _ _).trans (Nat.factorial_dvd_factorial
      (le_of_not_gt (mem_filter.mp hn).2))
  have r := hit.of_dvd (Nat.gcd_dvd_left D j.factorial)
  change (∑ n ∈ S, n.factorial) % g = t % g at r
  rw [← S.sum_filter_add_sum_filter_not (fun n => n < j) Nat.factorial,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd hv, add_zero, Nat.mod_mod] at r
  exact r

theorem tree (S : Finset ℕ) (D t depth : ℕ) (test : ℕ → Bool)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) :
    let visit := fun (_ : Unit) (next : ℕ → ℕ → ℕ → Bool) (j f s : ℕ) =>
      let g := Nat.gcd D f
      let f' := (j+1) * f
      s % g != t % g || (next (j+1) f' s && next (j+1) f' (s+f))
    (List.replicate depth ()).foldr visit (fun _ _ s => test s) 3 6 2 = true →
      (∑ n ∈ S, n.factorial) ≡ t [MOD D] →
      test (∑ n ∈ S.filter (· < 3+depth), n.factorial) = true := by
  intro visit check hit
  suffices ∀ j : ℕ, (List.replicate depth ()).foldr visit (fun _ _ s => test s)
      j j.factorial (∑ n ∈ S.filter (· < j), n.factorial) = true →
      test (∑ n ∈ S.filter (· < j+depth), n.factorial) = true by
    apply this 3
    rw [below_two h h2]
    exact check
  clear check
  induction depth with
  | zero => intro j; exact fun h => h
  | succ d ih =>
    intro j pass
    rw [List.replicate_succ,List.foldr_cons] at pass
    have r := compatible S hit j
    simp only [visit,r,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at pass
    rw [show j + (d+1) = j+1+d by omega]
    apply ih (j+1)
    rw [advance,Nat.factorial_succ]
    by_cases hj : j ∈ S
    · rw [if_pos hj]; exact pass.2
    · rw [if_neg hj,add_zero]; exact pass.1

theorem reject (S : Finset ℕ) (D t depth : ℕ)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) :
    let visit := fun (_ : Unit) (next : ℕ → ℕ → ℕ → Bool) (j f s : ℕ) =>
      let g := Nat.gcd D f
      let f' := (j+1) * f
      s % g != t % g || (next (j+1) f' s && next (j+1) f' (s+f))
    (List.replicate depth ()).foldr visit (fun _ _ _ => false) 3 6 2 = true →
      ¬ (∑ n ∈ S, n.factorial) ≡ t [MOD D] := by
  intro _ check hit
  exact Bool.false_ne_true (tree S D t depth (fun _ => false) h h2 check hit)

theorem force (S : Finset ℕ) (D d c : ℕ)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) (hit : D ∣ ∑ n ∈ S, n.factorial)
    (div : D ∣ (3+d).factorial) :
    let visit := fun (_ : Unit) (next : ℕ → ℕ → ℕ → Bool) (j f s : ℕ) =>
      let g := Nat.gcd D f
      let f' := (j+1) * f
      s % g != 0 % g || (next (j+1) f' s && next (j+1) f' (s+f))
    (List.replicate d ()).foldr visit (fun _ _ s => s % D != 0 || s == c) 3 6 2 = true →
      (∑ n ∈ S.filter (· < 3+d), n.factorial) = c := by
  intro _ pass
  have hzero := compatible S (Nat.modEq_zero_iff_dvd.mpr hit) (3+d)
  rw [Nat.gcd_eq_left div, Nat.zero_mod] at hzero
  have r := tree S D 0 d (fun s => s % D != 0 || s == c) h h2 pass
    (Nat.modEq_zero_iff_dvd.mpr hit)
  simpa only [hzero,bne_self_eq_false,Bool.false_or,beq_iff_eq] using r

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
/-- Lin's upper bound for the 2-adic valuation of a factorial sum starting at two. -/
theorem upper {S : Finset ℕ} (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) :
    ¬ 2^255 ∣ ∑ n ∈ S, n.factorial := by
  rw [← Nat.modEq_zero_iff_dvd]
  apply reject S (2^255) 0 254 h h2
  decide +kernel

theorem holes {S : Finset ℕ} (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) :
    ∀ j ∈ [2,6,14,21], ¬ (∑ n ∈ S, n.factorial) ≡ 2^j [MOD 2^(j+1)] := by
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact reject S _ _ 2 h h2 (by decide +kernel)
  · exact reject S _ _ 6 h h2 (by decide +kernel)
  · exact reject S _ _ 14 h h2 (by decide +kernel)
  · exact reject S _ _ 22 h h2 (by decide +kernel)

theorem partial_lt (S : Finset ℕ) (h : ∀ n ∈ S, 2 ≤ n) (j : ℕ) (hj : 2 ≤ j) :
    (∑ n ∈ S.filter (· < j), n.factorial) < j.factorial := by
  induction j, hj using Nat.le_induction with
  | base =>
    have em : S.filter (· < 2) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨m,lt⟩ := mem_filter.mp hi
      exact (h _ m).not_gt lt
    rw [em,sum_empty]
    exact Nat.factorial_pos _
  | succ j hj ih =>
    rw [advance, Nat.factorial_succ]
    have hb := Nat.mul_le_mul_right j.factorial (show 2 ≤ j+1 by omega)
    split <;> omega

/-- In base factorial the digit of index j is its membership indicator. -/
theorem digit (S : Finset ℕ) (h : ∀ n ∈ S, 2 ≤ n) (j : ℕ) (hj : 2 ≤ j) :
    (∑ n ∈ S, n.factorial) / j.factorial % (j+1) = if j ∈ S then 1 else 0 := by
  let A := ∑ n ∈ S, n.factorial
  have r := compatible S (D := (j+1).factorial) (t := A) (Nat.ModEq.refl _) (j+1)
  rw [Nat.gcd_self, Nat.mod_eq_of_lt (partial_lt S h _ (by omega)), advance,
      Nat.factorial_succ, Nat.mul_comm (j+1)] at r
  change A / j.factorial % (j+1) = _
  rw [← Nat.mod_mul_right_div_self, ← r]
  have low := partial_lt S h j hj
  split
  · rw [Nat.add_div_right _ (Nat.factorial_pos _), Nat.div_eq_of_lt low]
  · rw [add_zero, Nat.div_eq_of_lt low]

/-- For m = 2z, extend the possible residues of z. An arbitrary list of
radices is sound because each step verifies its precision before branching. -/
theorem root_search (p z B : ℕ) (steps : List ℕ)
    (good : ∀ j : ℕ, 2 ≤ j →
     ((2*z)^p / j.factorial % (j+1) = 1 ∨
       (4 ≤ j ∧ (2*z)^p / j.factorial % (j+1) = 0))) :
    let go := fun (rad : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool) (j f q r : ℕ) =>
      let g := f*(j+1)
      let u := q*rad
      decide (0 < rad ∧ g ∣ 2^p*u) &&
      (List.range (min rad (B / (2*q) + 1))).all fun b =>
        let t := r + q*b
        let a := (2*t)^p / f % (j+1)
        decide (B ≤ 2*t) || (!(a == 1 || (decide (4 ≤ j) && a == 0))) ||
          next (j+1) g u t
    let stop := fun (_ _ q r : ℕ) => decide (2 = 2*r ∧ B ≤ 2*q)
    steps.foldr go stop 2 2 1 0 = true →
    2*z = 2 ∨ B ≤ 2*z := by
  intro go stop tree
  by_cases size : B ≤ 2*z
  · exact Or.inr size
  left
  suffices ∀ j q, 2 ≤ j → 0 < q →
      steps.foldr go stop j j.factorial q (z % q) = true → 2*z = 2 by
    apply this 2 1 (by decide) (by decide)
    rw [Nat.mod_one]
    exact tree
  clear tree
  induction steps with
  | nil =>
    intro j q _ _ pass
    have h : 2 = 2 * (z % q) ∧ B ≤ 2*q := of_decide_eq_true pass
    rw [Nat.mod_eq_of_lt (by omega : z < q)] at h
    exact h.1.symm
  | cons b bs ih =>
    intro j q hj hq pass
    rw [List.foldr_cons] at pass
    obtain ⟨bound,all⟩ := Bool.and_eq_true_iff.mp pass
    have bd : 0 < b ∧ j.factorial * (j+1) ∣ 2^p*(q*b) := of_decide_eq_true bound
    have small : z / q ≤ B / (2*q) := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*q)).mpr
      have hz := Nat.div_mul_le_self z q
      rw [mul_left_comm]
      omega
    have hb : z/q%b < min b (B / (2*q) + 1) :=
      lt_min (Nat.mod_lt _ bd.1) (Nat.lt_succ_of_le ((Nat.mod_le _ _).trans small))
    have ok := List.all_eq_true.mp all (z/q%b) (List.mem_range.mpr hb)
    let r := z % (q*b)
    have he : r = z % q + q * (z/q%b) := Nat.mod_mul
    let a := (2*r)^p / j.factorial % (j+1)
    have ck : ((decide (B ≤ 2*r) || (!(a == 1 || (decide (4 ≤ j) && a == 0)))) ||
        bs.foldr go stop (j+1) (j.factorial*(j+1)) (q*b) r) = true := by
      dsimp only [a]
      rw [he]
      exact ok
    have eqn : (2*z)^p ≡ (2*r)^p [MOD j.factorial*(j+1)] := by
      rw [mul_pow,mul_pow]
      have hz : z ≡ r [MOD q*b] := (Nat.mod_mod _ _).symm
      exact ((hz.pow p).mul_left' (2^p)).of_dvd bd.2
    have eq : (2*z)^p / j.factorial % (j+1) = a := by
      dsimp [a]
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self ((2*r)^p)]
      exact congrArg (· / j.factorial) eqn
    have dg := good j hj
    rw [eq] at dg
    have dg' : (a == 1 || (decide (4 ≤ j) && a == 0)) = true := by simpa using dg
    have ne : ¬ B ≤ 2*r := fun hr => size (hr.trans (Nat.mul_le_mul_left _ (Nat.mod_le z _)))
    simp only [dg',Bool.not_true,decide_eq_false ne,Bool.false_or] at ck
    apply ih (j+1) (q*b) (by omega) (Nat.mul_pos hq bd.1)
    rw [Nat.factorial_succ, Nat.mul_comm (j+1)]
    exact ck

set_option maxHeartbeats 26000000 in
theorem root5 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^5 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^5 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^15 ≤ 2*z := by
  apply root_search 5 z (10^15) [3,1,5,3,7,4,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root7 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^7 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^7 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^15 ≤ 2*z := by
  apply root_search 7 z (10^15) [3,1,5,3,7,1,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root11 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^11 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^11 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^18 ≤ 2*z := by
  apply root_search 11 z (10^18) [3,1,5,3,7,1,9,5,11,3,13,7,15,16,17,18,19,20,21,22,23,24] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root13 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^13 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^13 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^18 ≤ 2*z := by
  apply root_search 13 z (10^18) [3,1,5,3,7,1,9,5,11,3,13,7,15,4,17,18,19,20,21,22,23,24,25,26,27] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root17 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^17 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^17 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^21 ≤ 2*z := by
  apply root_search 17 z (10^21) [3,1,5,3,7,1,9,5,11,3,13,7,15,1,17,9,19,10,21,22,23,24,25,26,27,28] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root19 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^19 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^19 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^21 ≤ 2*z := by
  apply root_search 19 z (10^21) [3,1,5,3,7,1,9,5,11,3,13,7,15,1,17,9,19,5,21,11,23,24,25,26,27,28] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root23 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^23 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^23 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^21 ≤ 2*z := by
  apply root_search 23 z (10^21) [3,1,5,3,7,1,9,5,11,3,13,7,15,1,17,9,19,5,21,11,23,3,25,13,27,28] h
  decide +kernel

set_option maxHeartbeats 26000000 in
theorem root29 (z : ℕ)
    (h : ∀ j : ℕ, 2 ≤ j →
      ((2*z)^29 / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^29 / j.factorial % (j+1) = 0))) :
    2*z = 2 ∨ 10^21 ≤ 2*z := by
  apply root_search 29 z (10^21) [3,1,5,3,7,1,9,5,11,3,13,7,15,1,17,9,19,5,21,11,23,3,25,13,27,7] h
  decide +kernel

/-- All prime divisors of M are at most the exponent. The exponent
itself occurs at most once, so it cannot divide the group order. -/
theorem totient_unit {M p : ℕ} (hp : p.Prime) (fac : M ∣ p.factorial)
    (single : ¬ p^2 ∣ M) : (Nat.totient M).Coprime p := by
  have co : p.Coprime (∏ q ∈ M.primeFactors, (q-1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have lo := (Nat.prime_of_mem_primeFactors hq).two_le
    have hi := (Nat.prime_of_mem_primeFactors hq).dvd_factorial.mp
      ((Nat.dvd_of_mem_primeFactors hq).trans fac)
    exact hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (show 0 < q-1 by omega) h
      omega
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro h
  have hv : p ∣ M * (∏ q ∈ M.primeFactors, (q-1)) := by
    rw [← Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_of_dvd_left h _
  have pm : p ∣ M := co.dvd_of_dvd_mul_right hv
  have pq := Nat.mem_primeFactors.mpr ⟨hp,pm,ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero p) fac⟩
  apply single
  apply (co.pow_left 2).dvd_of_dvd_mul_right
  rw [← Nat.totient_mul_prod_primeFactors, sq]
  exact Nat.mul_dvd_mul h (dvd_prod_of_mem id pq)

/-- Taking a p-th power permutes the units modulo M. -/
theorem unique {M p x y : ℕ} (pos : 0 < M) (hp : p.Prime)
    (fac : M ∣ p.factorial) (single : ¬ p^2 ∣ M) (hy : y.Coprime M)
    (eqn : x^p ≡ y^p [MOD M]) : x ≡ y [MOD M] := by
  have : NeZero M := ⟨pos.ne'⟩
  have hx : x.Coprime M := by
    apply Nat.Coprime.of_dvd_left (dvd_pow_self x hp.pos.ne')
    change (x^p).gcd M = 1
    rw [eqn.gcd_eq]
    exact hy.pow_left p
  have h : (Nat.card (ZMod M)ˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    exact totient_unit hp fac single
  have u : ZMod.unitOfCoprime x hx = ZMod.unitOfCoprime y hy := by
    apply (powCoprime h).injective
    rw [powCoprime_apply,powCoprime_apply]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime]
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr eqn
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa only [ZMod.coe_unitOfCoprime] using congrArg Units.val u)

/-- The binary test fixes the sum through the cut. Its odd part then
determines a unique residue of the root by modular exponentiation. -/
theorem lower (S : Finset ℕ) (m p d c M r : ℕ) (hp : p.Prime)
    (pow : m^p = ∑ n ∈ S, n.factorial)
    (pref : (∑ n ∈ S.filter (· < 3+d), n.factorial) = c)
    (fac : M ∣ p.factorial) (gap : ¬ p^2 ∣ M)
    (cut : M ∣ (3+d).factorial)
    (cert : r < M ∧ r.Coprime M ∧ r^p % M = c % M) :
    m % M = r := by
  have eqn : m^p ≡ c [MOD M] := by
    have h := compatible S (D := M) (t := m^p) (by rw [pow]) (3+d)
    rw [pref, Nat.gcd_eq_left cut] at h
    exact h.symm
  have same := unique (Nat.zero_le _ |>.trans_lt cert.1) hp fac gap cert.2.1
    (eqn.trans (Nat.ModEq.symm cert.2.2))
  exact Eq.trans (show m % M = r % M from same) (Nat.mod_eq_of_lt cert.1)

theorem remainder {m p : ℕ} {S : Finset ℕ} (h : ∀ n ∈ S, 2 ≤ n)
    (pow : m^p = ∑ n ∈ S, n.factorial) (j : ℕ) (hi : 2 ≤ j) :
    m^p % j.factorial = ∑ n ∈ S.filter (· < j), n.factorial := by
  have ht := compatible S (D := j.factorial) (t := m^p) (by rw [pow]) j
  rw [Nat.gcd_self,Nat.mod_eq_of_lt (partial_lt S h j hi)] at ht
  exact ht.symm

theorem first11 (S : Finset ℕ) (p m : ℕ) (lo : 11 ≤ p)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S)
    (pow : m^p = ∑ n ∈ S, n.factorial) (div : 2^p ∣ ∑ n ∈ S, n.factorial) :
    m^p % (12 : ℕ).factorial = 39922688 := by
  rw [remainder h pow _ (by decide)]
  exact force S (2^10) 9 39922688 h h2 ((Nat.pow_dvd_pow 2 (by omega : 10 ≤ p)).trans div)
    (by decide) (by decide +kernel)

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
/-- Precision 31 forces one sum through index 31. The table verifies
a root for each prime in this range, with a zero in composite slots. -/
theorem large31 (S : Finset ℕ) (p m : ℕ) (hp : p.Prime)
    (lo : 31 ≤ p) (hi : p ≤ 126) (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S)
    (pow : m^p = ∑ n ∈ S, n.factorial) (div : 2^p ∣ ∑ n ∈ S, n.factorial) :
    10^24 ≤ m % (122529844256906551386796875) ∧
      m^p % (32 : ℕ).factorial = 8222849559180206894479229780492288 := by
  let M : ℕ := 122529844256906551386796875
  let c : ℕ := 8222849559180206894479229780492288
  have fixed : (∑ n ∈ S.filter (· < 3+29), n.factorial) = c := by
    apply force S (2^31) 29 c h h2 ((Nat.pow_dvd_pow 2 lo).trans div)
      (by decide +kernel)
    decide +kernel
  have table : ∀ i : Fin 96,
      let q := i.val + 31
      let r := ([
      101275054504039030667232062,0,0,0,
      0,0,45871223854240348896000278,0,
      0,0,45410594319423988873824488,0,
      17902318231326859393966967,0,0,0,
      54670847732619092821133897,0,0,0,
      0,0,91644358622138203021559483,0,
      0,0,0,0,
      75972228649121281534864052,0,4007728923748380286036463,0,
      0,0,0,0,
      114885453020166736890495122,0,0,0,
      50969571522435050102848112,0,47576256137097869461224008,0,
      0,0,0,0,
      23976834787305372927786077,0,0,0,
      19278395239710828799556042,0,0,0,
      0,0,54281842412523055460107223,0,
      0,0,0,0,
      0,0,87923235804221310570946478,0,
      0,0,48390468027298482259580288,0,
      30878596687000828910097017,0,0,0,
      28830043428935038066864697,0,18951838272953352301111823,0,
      0,0,82721716762777347976214558,0,
      0,0,0,0,
      0,0,0,0,
      0,0,0,0] : List ℕ).getD i.val 0
      q.Prime → ¬ q^2 ∣ M ∧ (r < M ∧ r.Coprime M ∧ r^q % M = c % M) ∧ 10^24 ≤ r := by
    decide +kernel
  let i : Fin 96 := ⟨p-31,by omega⟩
  specialize table i
  dsimp only at table
  rw [show i.val + 31 = p by dsimp [i];omega] at table
  obtain ⟨gap,cert,bound⟩ := table hp
  have fac : M ∣ p.factorial :=
    (show M ∣ (31 : ℕ).factorial by decide +kernel).trans (Nat.factorial_dvd_factorial lo)
  have eq := lower S m p 29 c M _ hp pow fixed fac gap (by decide +kernel) cert
  exact ⟨le_trans bound eq.ge,(remainder h pow 32 (by decide)).trans fixed⟩

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
/-- Precision 127 forces one sum through index 127. The table verifies
a root for each prime in this range, with a zero in composite slots. -/
theorem large127 (S : Finset ℕ) (p m : ℕ) (hp : p.Prime)
    (lo : 127 ≤ p) (hi : p ≤ 254) (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S)
    (pow : m^p = ∑ n ∈ S, n.factorial) (div : 2^p ∣ ∑ n ∈ S, n.factorial) :
    10^175 ≤ m % (2266473492892894213172669801297728855456125068602158955680618267315816729004826866852861604666771560537596201951474583228930218003442810130412667755516771334223449230194091796875) ∧
      m^p % (128 : ℕ).factorial = 23721744575914266207051015327845140359394843105783518078810393430024642342081550663540664189867351864833446242768835836455649407703368192930100197289197210671701438039447206032247743052568845839630386250580492288 := by
  let M : ℕ := 2266473492892894213172669801297728855456125068602158955680618267315816729004826866852861604666771560537596201951474583228930218003442810130412667755516771334223449230194091796875
  let c : ℕ := 23721744575914266207051015327845140359394843105783518078810393430024642342081550663540664189867351864833446242768835836455649407703368192930100197289197210671701438039447206032247743052568845839630386250580492288
  have fixed : (∑ n ∈ S.filter (· < 3+125), n.factorial) = c := by
    apply force S (2^127) 125 c h h2 ((Nat.pow_dvd_pow 2 lo).trans div)
      (by decide +kernel)
    decide +kernel
  have table : ∀ i : Fin 128,
      let q := i.val + 127
      let r := ([
      2108454044128300298251183366887826547871062386038611030689933045817150349305951334584003658173071780535714956084875951548417501632053313045527453366397689568308531343916459989922,0,0,0,
      76433912467486223726685464084947593577023746853273852402360556622203077635330666735809757225775412011291820646332029230705830558614168988684292689839812045264414760326118783437,0,0,0,
      0,0,125580945643511156513596133771422644325191476656218128609677875735611645571027639203980397605281283224407523021628837220485797893382205956726565338280662806443154127250112149778,0,
      819282202264331078387637578591303573714233348673920830877647985373917787812574130416673105704382897536971467380086138330569636590194944417093956381294840246335072390937372011277,0,0,0,
      0,0,0,0,
      0,0,411869857785708071633156869382095137027832741699638849247149390761057105499579892017048225255798082093235252369434961223428205572864461176881548441178966686721218370706319701773,0,
      2005723151646686275977570987881123830822740275113031715611000217192777504806342201327662438390988399810899191499851683344834491570759128977059052044703850213301135660253360647587,0,0,0,
      0,0,488196990455070231917509046663455796637598228794071127603464407506636349058280853716692003278572185042295860793319491166393407654056046545445132212509577793663031219168645702553,0,
      0,0,0,0,
      199931652137596978786995487520889184018400781843981194560298895096259894531863898839538009639173746320119975797373543071268911867126240704934083523936368447819494225986968847567,0,0,0,
      1133445810045736678362756364822070632959306073526616322195967089513398306386054322085887097481993136806195021895496016165412296041504699419946995385000073592405749979098456343122,0,0,0,
      0,0,567271793104443866344398401452057075228043384638736807044119189853470056678966969617375931358337829263291524918889156194248876862375216797464847279808632817577169127649082797883,0,
      0,0,0,0,
      87904668116249079865806112612215050104756942064333939653245973421779039578073283990740529045096571313020878970324546395862745745087361581715360721726791357597941395105981823702,0,1855773386823889306781902217080381136253014032692391024841335528847906006903260104980101050359789905760663817299072773142859658394284001363960442645627234045135133671768630645563,0,
      0,0,0,0,
      0,0,0,0,
      1448412041671781630038052348340142555143066197900043728656747623631311755829677051093994848323876893435197902957600716928551260634780262346569286977764864487581887940003614319137,0,141376433561593069838760417266089455633649179860080382425067653901652451762750083795312181083702054580960849748654631481255101769513278285251190222835271947933555537845759202283,0,
      0,0,218219236520451564291159464110041123802019651368908220185434598485818288149111573849629028260695469522858992840998828609506029193566022304328009943404051119583761116015913519728,0,
      715848324641035088790714797780744630072893783758489410771967920496527782061496139667542894547538579636775075857671107257073871355235389700046154577869881951085567544693656258602,0,0,0,
      0,0,0,0,
      0,0,0,0,
      1387853737686275716174139818443231549644948605897072492572236933653354477557431459606362786455167827818464266961946076211045341304981175406350094051193644836411564051293661784037,0,0,0,
      0,0,0,0,
      0,0,0,0,
      496332627266274695639634542559080095370542470386021963328742375003103679382288742441966490087630284248518978412810062135527919518325867822917511500259580759013706511120982285492,0,0,0,
      2166583789786334327479279670793696651242437621467929223438930358713164557161274905978129307420656976816690155663790113420414918176090683712910170117066514964442120859871119561047,0,1058119989450117894429072926662955306016286996668978017235095821889136517354966324279037415164866554219115055835560144039856832769088906561137496153578388995212919981186534140298,0,
      0,0,77615661940263551216256096830587519812181055653472312092051423018813674134574909954332820905937687448268051555183008010047820129191264118424048599058141560903706802003496233208,0,
      0,0,0,0,
      1974603213177429410067464489378244167582287858192104128414009474658680163619581206489781403507800960387204170294846517974831968642607284099416038532331544490364655503189451548277,0,2126540034256347895231916755538686431647440211951884983704212495346223063069455444349559275379764456946041548979818016557763704407602872664219757521531836060208722559914463879863,0,
      0,0,0,0,
      0,0,0,0,
      584952559289500045169269957518241035620825518102387638949102174728876226317834109198858407670132135972486829909551777900499932001955579113366933726777922738365834683275146428337,0,0,0] : List ℕ).getD i.val 0
      q.Prime → ¬ q^2 ∣ M ∧ (r < M ∧ r.Coprime M ∧ r^q % M = c % M) ∧ 10^175 ≤ r := by
    decide +kernel
  let i : Fin 128 := ⟨p-127,by omega⟩
  specialize table i
  dsimp only at table
  rw [show i.val + 127 = p by dsimp [i];omega] at table
  obtain ⟨gap,cert,bound⟩ := table hp
  have fac : M ∣ p.factorial :=
    (show M ∣ (127 : ℕ).factorial by decide +kernel).trans (Nat.factorial_dvd_factorial lo)
  have eq := lower S m p 125 c M _ hp pow fixed fac gap (by decide +kernel) cert
  exact ⟨le_trans bound eq.ge,(remainder h pow 128 (by decide)).trans fixed⟩

theorem necessary (S : Finset ℕ) (p m : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) (pow : m^p = ∑ n ∈ S, n.factorial) :
    2 ∣ m ∧ 2^p ∣ ∑ n ∈ S, n.factorial ∧ p ≤ 251 ∧ 3 ∈ S := by
  have d : 2 ∣ m := by
    refine Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ m^p from ?_)
    rw [pow]
    exact Finset.dvd_sum fun i hi => Nat.dvd_factorial (by decide) (h _ hi)
  have D : 2^p ∣ ∑ n ∈ S, n.factorial := by
    rw [← pow]
    exact pow_dvd_pow_of_dvd d _
  have ub : p < 255 := lt_of_not_ge fun wide =>
    upper h h2 ((Nat.pow_dvd_pow 2 wide).trans D)
  refine ⟨d,D,?_,?_⟩
  · have fin : ∀ q : Fin 255, q.val.Prime → q.val ≤ 251 := by decide +kernel
    exact fin ⟨p, ub⟩ hp
  · by_contra hn
    have d4 : 4 ∣ ∑ n ∈ S, n.factorial := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ p)).trans D
    have b := compatible S (Nat.modEq_zero_iff_dvd.mpr d4) (3+1)
    rw [advance,below_two h h2,if_neg hn] at b
    exact absurd b (by decide)

theorem small (S : Finset ℕ) (p m : ℕ) (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 29)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) (pow : m^p = ∑ n ∈ S, n.factorial) :
    ((p=5 ∨ p=7) ∧ (m = 2 ∨ 10^15 ≤ m)) ∨
    (11 ≤ p ∧ 10^18 ≤ m ∧ (17 ≤ p → 10^21 ≤ m)) := by
  obtain ⟨d,D,_,three⟩ := necessary S p m hp lo h h2 pow
  obtain ⟨z,rfl⟩ := d
  have g (j : ℕ) (hj : 2 ≤ j) :
      (2*z)^p / j.factorial % (j+1) = 1 ∨
        (4 ≤ j ∧ (2*z)^p / j.factorial % (j+1) = 0) := by
    rw [pow,digit S h j hj]
    split
    · exact Or.inl rfl
    · next no =>
      have h4 : 4 ≤ j := by
        by_contra! lt
        rcases (show j=2 ∨ j=3 by omega) with rfl|rfl <;> contradiction
      exact Or.inr ⟨h4,rfl⟩
  have list : ∀ i : Fin 30, i.val.Prime → 5 ≤ i.val →
      i.val ∈ [5,7,11,13,17,19,23,29] := by decide +kernel
  have cases' : p ∈ [5,7,11,13,17,19,23,29] := list ⟨p,by omega⟩ hp lo
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases'
  rcases cases' with rfl|rfl|cases'
  · exact Or.inl ⟨Or.inl rfl,root5 z g⟩
  · exact Or.inl ⟨Or.inr rfl,root7 z g⟩
  have p11 : 11 ≤ p := by omega
  have no : 2*z ≠ 2 := by
    intro eq
    have fixed := first11 S p (2*z) p11 h h2 pow D
    rw [eq] at fixed
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact absurd fixed (by decide +kernel)
  refine Or.inr ⟨p11,?_⟩
  rcases cases' with rfl|rfl|cases'
  · exact ⟨(root11 z g).resolve_left no,fun h => by omega⟩
  · exact ⟨(root13 z g).resolve_left no,fun h => by omega⟩
  have bound : 10^21 ≤ 2*z := by
    apply Or.resolve_left _ no
    rcases cases' with rfl|rfl|rfl|rfl
    · exact root17 z g
    · exact root19 z g
    · exact root23 z g
    · exact root29 z g
  exact ⟨le_trans (by decide : (10:ℕ)^18 ≤ 10^21) bound,fun _ => bound⟩

/-- All prime exponents at least five. There are only two possibilities
for small roots. Large exponents require much larger roots. -/
theorem separation (S : Finset ℕ) (p m : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (h : ∀ n ∈ S, 2 ≤ n) (h2 : 2 ∈ S) (pow : m^p = ∑ n ∈ S, n.factorial) :
    p ≤ 251 ∧ ((m = 2 ∧ (p = 5 ∨ p = 7)) ∨
       (10^15 ≤ m ∧ (11 ≤ p → 10^18 ≤ m) ∧ (17 ≤ p → 10^21 ≤ m) ∧
        (31 ≤ p → 10^24 ≤ m) ∧ (127 ≤ p → 10^175 ≤ m))) := by
  obtain ⟨_,D,ub,_⟩ := necessary S p m hp lo h h2 pow
  refine ⟨ub,?_⟩
  by_cases big : 127 ≤ p
  · have b : 10^175 ≤ m := (large127 S p m hp big (by omega) h h2 pow D).1.trans
      (Nat.mod_le _ _)
    right
    norm_num at b ⊢
    omega
  by_cases medium : 31 ≤ p
  · have b : 10^24 ≤ m := (large31 S p m hp medium (by omega) h h2 pow D).1.trans
      (Nat.mod_le _ _)
    right
    norm_num at b ⊢
    omega
  have hi : p ≤ 29 := by
    by_contra! lt
    have : p = 30 := by omega
    exact absurd (this ▸ hp : Nat.Prime 30) (by decide)
  rcases small S p m hp lo hi h h2 pow with ⟨cases',eq|b⟩|⟨p11,b,f⟩
  · exact Or.inl ⟨eq,cases'⟩
  · exact Or.inr ⟨b,by omega,by omega,by omega,by omega⟩
  · exact Or.inr ⟨le_trans (by decide : (10:ℕ)^15 ≤ 10^18) b, fun _ => b, f,
      by omega,by omega⟩

/-- Exact classification below the first root bound. Both witnesses
use positive, distinct factorial indices and have least index two. -/
theorem small_classification (p m : ℕ) (hp : p.Prime) (lo : 5 ≤ p) (size : m < 10^15) :
    (∃ S : Finset ℕ, 2 ∈ S ∧ (∀ n ∈ S, 2 ≤ n) ∧ m^p = ∑ n ∈ S, n.factorial) ↔
    (m = 2 ∧ (p = 5 ∨ p = 7)) := by
  constructor
  · rintro ⟨S,h2,h,pow⟩
    exact (separation S p m hp lo h h2 pow).2.resolve_right fun q => size.not_ge q.1
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ⟨{2,3,4},by decide,by decide,by decide +kernel⟩
    · exact ⟨{2,3,5},by decide,by decide,by decide +kernel⟩

end FactorialLift

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1
open FactorialLift Finset

/-- The two smallest prime exponents. The roots giving 32 and 128 are removed. -/
def H1 : Prop :=
  ∀ p : ℕ, (p = 5 ∨ p = 7) →
    Set.Finite {m : ℕ | 10^15 ≤ m ∧ 2 ∣ m ∧ m^p % 24 = 8 ∧
      ∀ j : ℕ, 4 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

/-- For the next six prime exponents the sum below 12! is forced. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 29 →
    Set.Finite {m : ℕ | 10^18 ≤ m ∧ (17 ≤ p → 10^21 ≤ m) ∧ 2 ∣ m ∧
      m^p % (12 : ℕ).factorial = 39922688 ∧
      ∀ j : ℕ, 12 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

/-- A single possible root class modulo the odd part of 32 factorial. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 31 ≤ p → p ≤ 126 →
    Set.Finite {m : ℕ | 10^24 ≤ m % 122529844256906551386796875 ∧ 2 ∣ m ∧
      m^p % (32 : ℕ).factorial = 8222849559180206894479229780492288 ∧
      ∀ j : ℕ, 32 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

/-- A single possible root class modulo the odd part of 128 factorial. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 127 ≤ p → p ≤ 251 →
    Set.Finite {m : ℕ | 10^175 ≤ m % 2266473492892894213172669801297728855456125068602158955680618267315816729004826866852861604666771560537596201951474583228930218003442810130412667755516771334223449230194091796875 ∧ 2 ∣ m ∧
      m^p % (128 : ℕ).factorial = 23721744575914266207051015327845140359394843105783518078810393430024642342081550663540664189867351864833446242768835836455649407703368192930100197289197210671701438039447206032247743052568845839630386250580492288 ∧
      ∀ j : ℕ, 128 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

/-- It suffices to prove finiteness of roots in the four remaining ranges. -/
theorem finite_roots (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (p : ℕ) (hp : p.Prime) :
    Set.Finite {m : ℕ | 5 ≤ p ∧ ∃ S : Finset ℕ, 2 ∈ S ∧
      (∀ n ∈ S, 2 ≤ n) ∧ m^p = ∑ n ∈ S, n.factorial} := by
  by_cases low : p = 5 ∨ p = 7
  · apply ((h1 p low).insert 2).subset
    rintro m ⟨lo,S,h2S,h,pow⟩
    obtain ⟨d,_,_,three⟩ := necessary S p m hp lo h h2S pow
    rcases (separation S p m hp lo h h2S pow).2 with ⟨rfl,_⟩ | ⟨lb,_⟩
    · exact Set.mem_insert _ _
    right
    refine ⟨lb,d,?_,?_⟩
    · change m^p % (3+1 : ℕ).factorial = 8
      rw [remainder h pow _ (by decide),advance,below_two h h2S,if_pos three]
      rfl
    · intro j hj
      rw [pow,digit S h j (by omega)]
      split <;> decide
  by_cases mid : 11 ≤ p ∧ p ≤ 29
  · apply (h2 p hp mid.1 mid.2).subset
    rintro m ⟨lo,S,h2S,h,pow⟩
    obtain ⟨d,div,_,_⟩ := necessary S p m hp lo h h2S pow
    rcases (separation S p m hp lo h h2S pow).2 with ⟨_,e⟩ | ⟨_,a,b,_⟩
    · exact (low e).elim
    refine ⟨a mid.1,b,d,first11 S p m mid.1 h h2S pow div,?_⟩
    intro j hj
    rw [pow,digit S h j (by omega)]
    split <;> decide
  by_cases next : 31 ≤ p ∧ p ≤ 126
  · apply (h3 p hp next.1 next.2).subset
    rintro m ⟨lo,S,h2S,h,pow⟩
    obtain ⟨d,div,_,_⟩ := necessary S p m hp lo h h2S pow
    obtain ⟨lb,eq⟩ := large31 S p m hp next.1 next.2 h h2S pow div
    refine ⟨lb,d,eq,?_⟩
    intro j hj
    rw [pow,digit S h j (by omega)]
    split <;> decide
  by_cases last : 127 ≤ p ∧ p ≤ 251
  · apply (h4 p hp last.1 last.2).subset
    rintro m ⟨lo,S,h2S,h,pow⟩
    obtain ⟨d,div,_,_⟩ := necessary S p m hp lo h h2S pow
    obtain ⟨lb,eq⟩ := large127 S p m hp last.1 (by omega) h h2S pow div
    refine ⟨lb,d,eq,?_⟩
    intro j hj
    rw [pow,digit S h j (by omega)]
    split <;> decide
  apply (Set.finite_empty (α := ℕ)).subset
  rintro m ⟨lo,S,h2S,h,pow⟩
  have ub := (necessary S p m hp lo h h2S pow).2.2.1
  have classify : ∀ i : Fin 252, i.val.Prime → 5 ≤ i.val →
      i.val = 5 ∨ i.val = 7 ∨ (11 ≤ i.val ∧ i.val ≤ 29) ∨
      (31 ≤ i.val ∧ i.val ≤ 126) ∨ (127 ≤ i.val ∧ i.val ≤ 251) := by decide +kernel
  have q := classify ⟨p,by omega⟩ hp lo
  dsimp only at q
  rcases q with e|e|e|e|e
  · exact (low (Or.inl e)).elim
  · exact (low (Or.inr e)).elim
  · exact (mid e).elim
  · exact (next e).elim
  · exact (last e).elim

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p hp _
  apply ((finite_roots h1 h2 h3 h4 p hp).image (fun m : ℕ => m^p)).subset
  rintro a ⟨S,lo,hw,_⟩
  obtain ⟨h2S,h,_,_,ha,⟨m,hm⟩,_⟩ := hw
  exact ⟨m,⟨lo,S,h2S,h,hm.trans ha⟩,hm⟩

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1
