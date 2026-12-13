import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# The force383 reduction

After the forced primes are removed, a counterexample satisfies one of two
residual balances. A forest of prime successors bounds each Euler product.
Composite terminal costs use two prime factors. Pure terminal costs use a finite
Mersenne list and a convergent tail. A cached additive estimate or a rounded
product closes each leaf. Each branch checks the complete ordered list of
candidates admitted by the divisor and abundance bounds.

The reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2` was read at revision
`f9ea568c5c40573e7a550f4486500563deba3bc2`.
-/

open scoped BigOperators

section

open scoped BigOperators

namespace FleetGapAfter383

theorem prod_id_le_prod_succ (S : Finset ℕ) :
    (∏ s ∈ S, s) ≤ ∏ s ∈ S, (s + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact Nat.mul_le_mul (Nat.le_succ a) ih

theorem scalar_gap (P A B r : ℕ) (hP : 0 < P) (hB : 0 < B) (hBA : B ≤ A)
    (heq : (1048576 * P + 1) * (49152 * (r + 1) * A) =
      P * (51664184073 * r * B)) : 414 ≤ r := by
  have hN : 0 < P * B := Nat.mul_pos hP hB
  have hbound : P * B * (51539607552 * (r + 1)) ≤
      P * B * (51664184073 * r) := by
    calc
      P * B * (51539607552 * (r + 1)) =
          (1048576 * P) * (49152 * (r + 1) * B) := by ring
      _ ≤ (1048576 * P) * (49152 * (r + 1) * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBA)
      _ ≤ (1048576 * P + 1) * (49152 * (r + 1) * A) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = P * B * (51664184073 * r) := by rw [heq]; ring
  by_contra hbad
  have hr : r ≤ 413 := by omega
  have hcoeff : 51664184073 * r < 51539607552 * (r + 1) := by omega
  have hstrict := Nat.mul_lt_mul_of_pos_left hcoeff hN
  omega

theorem gap_after_383 (p : ℕ) (R : Finset ℕ) (hp : 20 ≤ p)
    (hR : ∀ r ∈ R, 0 < r) (h127 : 127 ∈ R) (h383 : 383 ∈ R)
    (heq : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s)) :
    ∀ r ∈ R, r ≠ 127 → r ≠ 383 → 414 ≤ r := by
  classical
  intro r hr hr127 hr383
  let T : Finset ℕ := ((R.erase 127).erase 383).erase r
  let A : ℕ := ∏ s ∈ T, (s + 1)
  let B : ℕ := ∏ s ∈ T, s
  let P : ℕ := 2 ^ (p - 20)
  have h383e : 383 ∈ R.erase 127 := by simp [h383]
  have hre : r ∈ (R.erase 127).erase 383 := by simp [hr, hr127, hr383]
  have hT : T ⊆ R := by
    intro s hs
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have hB : 0 < B := by
    dsimp [B]
    exact Finset.prod_pos (fun s hs => hR s (hT hs))
  have hP : 0 < P := by dsimp [P]; positivity
  have hBA : B ≤ A := prod_id_le_prod_succ T
  have hL : (∏ s ∈ R, (s + 1)) = 49152 * (r + 1) * A := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) h127,
      ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s + 1) h383e,
      ← Finset.mul_prod_erase ((R.erase 127).erase 383) (fun s : ℕ => s + 1) hre]
    dsimp [A, T]
    ring
  have hN : (∏ s ∈ R, s) = 48641 * r * B := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s) h127,
      ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s) h383e,
      ← Finset.mul_prod_erase ((R.erase 127).erase 383) (fun s : ℕ => s) hre]
    dsimp [B, T]
    ring
  have hpow : 2 ^ p = 1048576 * P := by
    calc
      2 ^ p = 2 ^ ((p - 20) + 20) := by congr 1; omega
      _ = 2 ^ (p - 20) * 2 ^ 20 := pow_add _ _ _
      _ = 1048576 * P := by dsimp [P]; ring
  have hscalar : (1048576 * P + 1) * (49152 * (r + 1) * A) =
      P * (51664184073 * r * B) := by
    calc
      (1048576 * P + 1) * (49152 * (r + 1) * A) =
          (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) := by rw [hpow, hL]
      _ = 2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s) := heq
      _ = P * (51664184073 * r * B) := by rw [hN]; dsimp [P]; ring
  exact scalar_gap P A B r hP hB hBA hscalar

end FleetGapAfter383

end

section

open scoped BigOperators

namespace FleetRefinedForest

theorem weighted_erase_cap (E : Finset ℕ) (z : ℕ) (f : ℕ → ℚ) (C : ℚ)
    (nonneg : ∀ r ∈ E, 0 ≤ f r) (one : 1 ≤ C) (cap : f z ≤ C) :
    (∏ r ∈ E, f r) ≤ C * (∏ r ∈ E.erase z, f r) := by
  classical
  by_cases hz : z ∈ E
  · rw [← Finset.mul_prod_erase E f hz]
    exact mul_le_mul_of_nonneg_right cap
      (Finset.prod_nonneg (fun r hr => nonneg r (Finset.mem_of_mem_erase hr)))
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hz (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, f r) = 1 * (∏ r ∈ E, f r) := by ring
      _ ≤ C * (∏ r ∈ E, f r) :=
        mul_le_mul_of_nonneg_right one (Finset.prod_nonneg nonneg)

/-- The refined charge never exceeds the original terminal charge. In particular
    this bounds the reserved large seed's charge by (z+1)/(z-1). -/
theorem refined_charge_le (r g : ℕ) (hr : 1 < r) (growth : 2 * r ≤ g + 1) :
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
      ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gr : 2 * (r : ℚ) ≤ (g : ℚ) + 1 := by exact_mod_cast growth
  have gg : (1 : ℚ) < g := by linarith
  have wbound : ((g : ℚ) + 1) / ((g : ℚ) - 1) ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < (g : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  calc
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
        (((r : ℚ) + 1) / r) * ((r : ℚ) / ((r : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left wbound (by positivity)
    _ = ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
      have nz : (r : ℚ) ≠ 0 := by linarith
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      field_simp


theorem weighted_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (u w : ℕ → ℚ) (positive : ∀ r ∈ T, 0 < u r)
    (available : ∀ r ∈ T, 1 ≤ w r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (step : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → u i * w i ≤ w r) :
    (∏ r ∈ T, u r) ≤ ∏ r ∈ E, (u r * w r) := by
  classical
  let I := T \ E
  let v := fun r => u r * w r
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj same
    exact unique _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1
      _ (Finset.mem_sdiff.mp hj).1 (hf i hi).2 (same ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (hf i hi).1
  have vpos {r : ℕ} (hr : r ∈ T) : 0 < v r :=
    mul_pos (positive r hr) (zero_lt_one.trans_le (available r hr))
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) :=
    step _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1 (hf i hi).2
  have paid : (∏ i ∈ I, v i) ≤ ∏ r ∈ T, w r := by
    calc
      (∏ i ∈ I, v i) ≤ ∏ i ∈ I, w (f i) :=
        Finset.prod_le_prod
          (fun i hi => (vpos (Finset.mem_sdiff.mp hi).1).le) bound
      _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
      _ ≤ ∏ r ∈ T, w r :=
        Finset.prod_le_prod_of_subset_of_one_le inc
          (fun r hr => zero_le_one.trans (available r (inc hr)))
          (fun r hr _ => available r hr)
  have identity : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by dsimp [v]; ring)
  have unonneg : 0 ≤ ∏ r ∈ T, u r :=
    Finset.prod_nonneg (fun r hr => (positive r hr).le)
  have total := mul_le_mul_of_nonneg_right paid unonneg
  rw [identity] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r :=
    Finset.prod_sdiff sub
  rw [← split] at total
  have ipos : 0 < ∏ r ∈ I, v r :=
    Finset.prod_pos (fun r hr => vpos (Finset.mem_sdiff.mp hr).1)
  exact le_of_mul_le_mul_left total ipos

/-- A certified lower bound g(r) for the first possible prime parent gives the
    refined terminal charge ((r+1)/r) * ((g(r)+1)/(g(r)-1)). -/
theorem refined_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (g : ℕ → ℕ)
    (growth : ∀ r ∈ T, 2 * r ≤ g r + 1)
    (first : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → g r ≤ i) :
    (∏ r ∈ T, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ E, ((((r : ℚ) + 1) / r) *
        (((g r : ℚ) + 1) / ((g r : ℚ) - 1))) := by
  let u := fun r : ℕ => ((r : ℚ) + 1) / r
  let w := fun r : ℕ => ((g r : ℚ) + 1) / ((g r : ℚ) - 1)
  have pos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have lower {r : ℕ} (hr : r ∈ T) : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by
    exact_mod_cast growth r hr
  have gpos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < g r := by
    have := pos hr
    have := lower hr
    linarith
  have upos (r : ℕ) (hr : r ∈ T) : 0 < u r := by
    have := pos hr
    dsimp [u]
    apply div_pos <;> linarith
  have wone (r : ℕ) (hr : r ∈ T) : 1 ≤ w r := by
    have := gpos hr
    dsimp [w]
    exact (le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)).mpr (by linarith)
  have wbound {r : ℕ} (hr : r ∈ T) : w r ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    have rr := pos hr
    have gg := gpos hr
    have gr := lower hr
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  have step (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T)
      (edge : r ∣ i + 1) : u i * w i ≤ w r := by
    have ii := pos hi
    have gg := gpos hr
    have gi : (g r : ℚ) ≤ i := by exact_mod_cast first r hr i hi edge
    calc
      u i * w i ≤ u i * ((i : ℚ) / ((i : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left (wbound hi) (upos i hi).le
      _ = ((i : ℚ) + 1) / ((i : ℚ) - 1) := by
        have nz : (i : ℚ) ≠ 0 := by linarith
        have nz1 : (i : ℚ) - 1 ≠ 0 := by linarith
        dsimp [u]
        field_simp
      _ ≤ w r := by
        dsimp [w]
        apply (div_le_div_iff₀ (by linarith : 0 < (i : ℚ) - 1)
          (by linarith : 0 < (g r : ℚ) - 1)).mpr
        nlinarith
  exact weighted_leaf_product T E sub u w upos wone child unique step

end FleetRefinedForest

end

section

open scoped BigOperators

namespace FleetReservedTerminalBudget

/-- Reserving a factor of three from one specified successor is valid even when
    that successor is not terminal. The reserved vertex must be absent from E. -/
theorem reserved_terminal_budget (R E : Finset ℕ) (sub : E ⊆ R)
    (p v c z : ℕ) (hz : z ∈ R) (hzE : z ∉ E)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (terminal : ∀ x ∈ E, ∀ r ∈ R, ¬ r ∣ x + 1)
    (bal : (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    (9 * (∏ x ∈ E, (x + 1))) ∣ 2 ^ (p - v) * c := by
  classical
  have insub : insert z E ⊆ R := Finset.insert_subset hz sub
  have spend : 3 * (∏ x ∈ E, (x + 1)) ∣ ∏ x ∈ R, (x + 1) := by
    have whole := Finset.prod_dvd_prod_of_subset (insert z E) R
      (fun x : ℕ => x + 1) insub
    rw [Finset.prod_insert hzE] at whole
    exact (Nat.mul_dvd_mul reserve (dvd_refl _)).trans whole
  have div0 : (3 * (3 * (∏ x ∈ E, (x + 1)))) ∣
      (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) := Nat.mul_dvd_mul seed spend
  have div : (9 * (∏ x ∈ E, (x + 1))) ∣
      (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) := by
    convert div0 using 1; ring
  rw [bal] at div
  have co : (9 * (∏ x ∈ E, (x + 1))).Coprime (∏ r ∈ R, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have rp := (pr r hr).1
    have rt := (pr r hr).2
    have c3 : (3 : ℕ).Coprime r :=
      (Nat.coprime_primes Nat.prime_three rp).mpr (by omega)
    apply Nat.Coprime.mul_left
    · change (3 ^ 2).Coprime r
      exact c3.pow_left 2
    · apply Nat.Coprime.prod_left
      intro x hx
      exact (rp.coprime_iff_not_dvd.mpr (terminal x hx r hr)).symm
  exact co.dvd_of_dvd_mul_right div

def charge (r : ℕ) : ℚ := ((r : ℚ) + 1) / ((r : ℚ) - 1)

theorem charge_one_le {r : ℕ} (hr : 1 < r) : 1 ≤ charge r := by
  have h : (1 : ℚ) < r := by exact_mod_cast hr
  dsimp [charge]
  exact (le_div_iff₀ (by linarith : 0 < (r : ℚ) - 1)).mpr (by linarith)

theorem charge_nonneg {r : ℕ} (hr : 1 < r) : 0 ≤ charge r :=
  zero_le_one.trans (charge_one_le hr)

theorem charge_antitone {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    charge b ≤ charge a := by
  have haq : (1 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  dsimp [charge]
  apply (div_le_div_iff₀ (by linarith : 0 < (b : ℚ) - 1)
    (by linarith : 0 < (a : ℚ) - 1)).mpr
  nlinarith

theorem terminal_charge_erase_le (E : Finset ℕ) (z : ℕ)
    (large : ∀ r ∈ E, 1 < r) (hz : 1 < z) :
    (∏ r ∈ E, charge r) ≤ charge z * (∏ r ∈ E.erase z, charge r) := by
  classical
  by_cases hzE : z ∈ E
  · exact le_of_eq (Finset.mul_prod_erase E charge hzE).symm
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hzE (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, charge r) = 1 * (∏ r ∈ E, charge r) := by ring
      _ ≤ charge z * (∏ r ∈ E, charge r) :=
        mul_le_mul_of_nonneg_right (charge_one_le hz)
          (Finset.prod_nonneg (fun r hr => charge_nonneg (large r hr)))

end FleetReservedTerminalBudget

end

section

open scoped BigOperators

namespace FleetTerminalTokenCount

theorem cancel_reserved_nine (E : Finset ℕ) (k D : ℕ)
    (budget : 9 * (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * (9 * D)) :
    (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D := by
  apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9)
  convert budget using 1; ring

end FleetTerminalTokenCount

end

section

open scoped BigOperators

namespace FleetPureTerminalTail

theorem reciprocal_charge_loss (M : Finset ℕ) (large : ∀ r ∈ M, 1 < r) :
    1 - (∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))) ≤
      ∑ r ∈ M, 2 / ((r : ℚ) + 1) := by
  classical
  revert large
  induction M using Finset.induction_on with
  | empty => intro _; simp
  | @insert a M ha ih =>
    intro large
    have a1 : (1 : ℚ) < a := by exact_mod_cast large a (Finset.mem_insert_self a M)
    have rest : ∀ r ∈ M, 1 < r := fun r hr => large r (Finset.mem_insert_of_mem hr)
    have ih' := ih rest
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let u := ∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))
    have hu : u ≤ 1 := Finset.prod_le_one
      (fun r hr => by
        have rr : (1 : ℚ) < r := by exact_mod_cast rest r hr
        apply div_nonneg <;> linarith)
      (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have rel : ((a : ℚ) - 1) / (a + 1) = 1 - 2 / (a + 1) := by
      field_simp; ring
    change 1 - ((a : ℚ) - 1) / (a + 1) * u ≤ _
    change 1 - u ≤ _ at ih'
    rw [rel]
    have pos : 0 ≤ 2 / ((a : ℚ) + 1) := by positivity
    nlinarith [mul_nonneg pos (sub_nonneg.mpr hu)]

/-- The exponent map is injective because its power determines r+1. Thus even
    allowing every integer exponent gives a geometric reciprocal bound. -/
theorem pure_reciprocal_tail (M : Finset ℕ) (A : ℕ)
    (powers : ∀ r ∈ M, ∃ e : ℕ, A ≤ e ∧ r + 1 = 2 ^ e) :
    (∑ r ∈ M, 2 / ((r : ℚ) + 1)) ≤ 4 / (2 : ℚ) ^ A := by
  classical
  choose! e he using powers
  let j := fun r => e r - A
  let K := M.image j
  have form {r : ℕ} (hr : r ∈ M) : r + 1 = 2 ^ A * 2 ^ (j r) := by
    have h := (he r hr).2
    have split : e r = A + j r := by dsimp [j]; have := (he r hr).1; omega
    rwa [split, pow_add] at h
  have inj : Set.InjOn j (M : Set ℕ) := by
    intro a ha b hb same
    have f := form ha
    rw [same, ← form hb] at f
    omega
  obtain ⟨N, sub⟩ := K.exists_nat_subset_range
  have geom (n : ℕ) : ∑ x ∈ Finset.range n, (1 / (2 : ℚ) ^ x) = 2 - 2 / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  have g : (∑ x ∈ K, (1 / (2 : ℚ) ^ x)) ≤ 2 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x : ℕ => 1 / (2 : ℚ) ^ x) sub (fun _ _ _ => by positivity)
    rw [geom] at u
    exact u.trans (sub_le_self _ (by positivity))
  have ident : (∑ r ∈ M, 2 / ((r : ℚ) + 1)) =
      (2 / (2 : ℚ) ^ A) * (∑ x ∈ K, 1 / (2 : ℚ) ^ x) := by
    rw [Finset.mul_sum]
    change _ = ∑ x ∈ M.image j, (2 / (2 : ℚ) ^ A) * (1 / (2 : ℚ) ^ x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have f : (r : ℚ) + 1 = (2 : ℚ) ^ A * 2 ^ (j r) := by exact_mod_cast form hr
    rw [f]
    ring
  rw [ident]
  calc
    (2 / (2 : ℚ) ^ A) * (∑ x ∈ K, 1 / (2 : ℚ) ^ x) ≤
        (2 / (2 : ℚ) ^ A) * 2 := mul_le_mul_of_nonneg_left g (by positivity)
    _ = 4 / (2 : ℚ) ^ A := by ring

/-- A universal multiplicative cap for every finite collection of pure terminal
    successors whose exponents are at least A. No primality test is needed. -/
theorem pure_charge_tail (M : Finset ℕ) (A : ℕ) (hA : 3 ≤ A)
    (powers : ∀ r ∈ M, ∃ e : ℕ, A ≤ e ∧ r + 1 = 2 ^ e) :
    (∏ r ∈ M, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
      (2 : ℚ) ^ A / ((2 : ℚ) ^ A - 4) := by
  have large : ∀ r ∈ M, 1 < r := by
    intro r hr
    obtain ⟨e, he, eq⟩ := powers r hr
    have lo := Nat.pow_le_pow_right (by decide : 0 < 2) (hA.trans he)
    norm_num at lo
    omega
  have loss := (reciprocal_charge_loss M large).trans (pure_reciprocal_tail M A powers)
  let P := ∏ r ∈ M, (((r : ℚ) + 1) / ((r : ℚ) - 1))
  have positive : 0 < P := by
    apply Finset.prod_pos
    intro r hr
    have rr : (1 : ℚ) < r := by exact_mod_cast large r hr
    apply div_pos <;> linarith
  have invert : (∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))) * P = 1 := by
    dsimp [P]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ r ∈ M,
        (((r : ℚ) - 1) / (r + 1)) * (((r : ℚ) + 1) / ((r : ℚ) - 1)) = 1 := by
      intro r hr
      have rr : (1 : ℚ) < r := by exact_mod_cast large r hr
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      have nz2 : (r : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl each]
    simp
  have bound : (1 - 4 / (2 : ℚ) ^ A) * P ≤ 1 := by
    have lower : 1 - 4 / (2 : ℚ) ^ A ≤
        ∏ r ∈ M, (((r : ℚ) - 1) / (r + 1)) := by linarith
    have h := mul_le_mul_of_nonneg_right lower positive.le
    rwa [invert] at h
  have lo : (8 : ℚ) ≤ 2 ^ A := by
    calc
      (8 : ℚ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ A := pow_le_pow_right₀ (by norm_num) hA
  have cancel : (2 : ℚ) ^ A * (1 - 4 / (2 : ℚ) ^ A) = (2 : ℚ) ^ A - 4 := by
    field_simp
  have scaled := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℚ) ≤ 2 ^ A)
  rw [← mul_assoc, cancel, mul_one] at scaled
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < 2 ^ A - 4)).mpr
  simpa only [mul_comm] using scaled

end FleetPureTerminalTail

end

section

open scoped BigOperators

namespace FleetResidualStep

/-- Remove a selected support prime while preserving the exact balance.
    The factor d is the selected successor's odd part; no approximation is used. -/
theorem erase_balance (p v a d b r : ℕ) (R : Finset ℕ)
    (hd : 0 < d) (hvp : v + a ≤ p) (hr : r ∈ R)
    (hsucc : r + 1 = 2 ^ a * d)
    (bal : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (d * b) * (∏ s ∈ R, s)) :
    (2 ^ p + 1) * (∏ s ∈ R.erase r, (s + 1)) =
      2 ^ (p - (v + a)) * (b * r) * (∏ s ∈ R.erase r, s) := by
  classical
  have exp : p - v = a + (p - (v + a)) := by omega
  rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) hr,
    ← Finset.mul_prod_erase R (fun s : ℕ => s) hr,
    hsucc, exp, pow_add] at bal
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < 2 ^ a) hd)
  calc
    (2 ^ a * d) * ((2 ^ p + 1) * (∏ s ∈ R.erase r, (s + 1))) =
        (2 ^ p + 1) * ((2 ^ a * d) * (∏ s ∈ R.erase r, (s + 1))) := by ring
    _ = (2 ^ a * 2 ^ (p - (v + a))) * (d * b) *
        (r * (∏ s ∈ R.erase r, s)) := bal
    _ = (2 ^ a * d) * (2 ^ (p - (v + a)) * (b * r) *
        (∏ s ∈ R.erase r, s)) := by ring

theorem ratio_identity (p v c : ℕ) (R : Finset ℕ)
    (hv : v ≤ p) (pos : ∀ r ∈ R, 0 < r)
    (bal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    (∏ r ∈ R, (((r : ℚ) + 1) / r)) =
      ((2 : ℚ) ^ p / (2 ^ p + 1)) * ((c : ℚ) / 2 ^ v) := by
  have power : (2 : ℚ) ^ (p - v) * 2 ^ v = 2 ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have mass : ((2 : ℚ) ^ p + 1) * (∏ r ∈ R, ((r : ℚ) + 1)) =
      (2 : ℚ) ^ (p - v) * c * (∏ r ∈ R, (r : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) bal
    push_cast at h
    exact h
  have live : 0 < ∏ r ∈ R, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast pos r hr)
  rw [Finset.prod_div_distrib]
  calc
    (∏ r ∈ R, ((r : ℚ) + 1)) / (∏ r ∈ R, (r : ℚ)) =
        ((2 : ℚ) ^ (p - v) * c) / (2 ^ p + 1) := by
      apply (div_eq_div_iff live.ne' (by positivity)).mpr
      linarith only [mass]
    _ = ((2 : ℚ) ^ p / (2 ^ p + 1)) * ((c : ℚ) / 2 ^ v) := by
      rw [← power]
      field_simp

theorem ratio_lower (K p v c : ℕ) (R : Finset ℕ)
    (hp : K < p) (hv : v ≤ p) (hc : 0 < c)
    (pos : ∀ r ∈ R, 0 < r)
    (bal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    ((2 : ℚ) ^ K / (2 ^ K + 1)) * ((c : ℚ) / 2 ^ v) <
      ∏ r ∈ R, (((r : ℚ) + 1) / r) := by
  rw [ratio_identity p v c R hv pos bal]
  have powers : (2 : ℚ) ^ K < 2 ^ p := pow_lt_pow_right₀ (by norm_num) hp
  have frac : (2 : ℚ) ^ K / (2 ^ K + 1) < 2 ^ p / (2 ^ p + 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  exact mul_lt_mul_of_pos_right frac (by positivity)

end FleetResidualStep

end

section

open scoped BigOperators

namespace FleetOddTerminalCost

def oddCost (r : ℕ) : ℕ := (r + 1) / 2 ^ (r + 1).factorization 2

theorem oddCost_pos (r : ℕ) : 0 < oddCost r :=
  Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)

theorem oddCost_dvd (r : ℕ) : oddCost r ∣ r + 1 :=
  Nat.ordCompl_dvd (r + 1) 2

theorem oddCost_coprime_two (r : ℕ) : (oddCost r).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero r)).symm

theorem oddCost_eq_one_iff (r : ℕ) : oddCost r = 1 ↔ ∃ e : ℕ, r + 1 = 2 ^ e := by
  constructor
  · intro h
    refine ⟨(r + 1).factorization 2, ?_⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    change 2 ^ (r + 1).factorization 2 * oddCost r = r + 1 at eq
    simpa only [h, mul_one] using eq.symm
  · rintro ⟨e, he⟩
    dsimp [oddCost]
    rw [he]
    exact Nat.ordCompl_self_pow Nat.prime_two

theorem oddCost_gt_one (r : ℕ) (nonpure : ¬ ∃ e : ℕ, r + 1 = 2 ^ e) :
    1 < oddCost r := by
  have pos := oddCost_pos r
  have ne : oddCost r ≠ 1 := fun h => nonpure ((oddCost_eq_one_iff r).mp h)
  omega

theorem dyadic_spacing (r0 r a b d : ℕ) (lt : r0 < r)
    (form0 : r0 + 1 = 2 ^ a * d) (form : r + 1 = 2 ^ b * d) :
    2 * r0 + 1 ≤ r := by
  have ab : a < b := by
    by_contra bad
    have ba : b ≤ a := by omega
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) ba
    have products := Nat.mul_le_mul_right d powers
    rw [← form, ← form0] at products
    omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ab)
  have twice : 2 * (r0 + 1) ≤ r + 1 := by
    calc
      2 * (r0 + 1) = 2 ^ (a + 1) * d := by rw [form0, pow_succ]; ring
      _ ≤ 2 ^ b * d := Nat.mul_le_mul_right d powers
      _ = r + 1 := form.symm
  omega


theorem odd_cost_product_dvd (E : Finset ℕ) (k D : ℕ)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    (∏ r ∈ E, oddCost r) ∣ D := by
  have co : (∏ r ∈ E, oddCost r).Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro r _
    exact oddCost_coprime_two r
  have pointwise : ∀ F : Finset ℕ,
      (∏ r ∈ F, oddCost r) ∣ ∏ r ∈ F, (r + 1) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_dvd_mul (oddCost_dvd a) ih
  have div : (∏ r ∈ E, oddCost r) ∣ 2 ^ k * D :=
    (pointwise E).trans budget
  exact (co.pow_right k).dvd_of_dvd_mul_left div

end FleetOddTerminalCost

end

section

open scoped BigOperators

namespace FleetPrimeTokenCount

theorem prime_product_pos (ps : List ℕ) :
    (∀ p ∈ ps, p.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons p ps ih =>
    intro primes
    have hp := (primes p (by simp)).pos
    have rest := ih (fun q hq => primes q (by simp [hq]))
    exact Nat.mul_pos hp rest

theorem card_le_primeFactors_product (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 1 < cost r) →
      E.card ≤ (∏ r ∈ E, cost r).primeFactorsList.length := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp
  | @insert a E ha ih =>
    intro big
    have a1 : 1 < cost a := big a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 1 < cost r := fun r hr => big r (Finset.mem_insert_of_mem hr)
    have ep : 0 < ∏ r ∈ E, cost r :=
      Finset.prod_pos (fun r hr => lt_trans Nat.zero_lt_one (rest r hr))
    have ap : 0 < cost a := by omega
    have alen : 0 < (cost a).primeFactorsList.length := by
      by_contra! zero
      have nil := List.length_eq_zero_iff.mp
        (show (cost a).primeFactorsList.length = 0 by omega)
      exact ((Nat.primeFactorsList_ne_nil (cost a)).mpr a1) nil
    have split := (Nat.perm_primeFactorsList_mul ap.ne' ep.ne').length_eq
    rw [List.length_append] at split
    have er := ih rest
    have total : E.card + 1 ≤ (cost a * (∏ r ∈ E, cost r)).primeFactorsList.length := by
      omega
    simpa [ha] using total

theorem card_le_prime_token_count (E : Finset ℕ) (cost : ℕ → ℕ) (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) (big : ∀ r ∈ E, 1 < cost r)
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) : E.card ≤ ps.length := by
  have nonzero : ps.prod ≠ 0 := (prime_product_pos ps primes).ne'
  have sub := Nat.primeFactorsList_sublist_of_dvd budget nonzero
  have length := (Nat.primeFactorsList_unique (n := ps.prod) rfl primes).length_eq
  calc
    E.card ≤ (∏ r ∈ E, cost r).primeFactorsList.length :=
      card_le_primeFactors_product E cost big
    _ ≤ ps.prod.primeFactorsList.length := sub.length_le
    _ = ps.length := length.symm

end FleetPrimeTokenCount

end

section

namespace FleetDivisorEnumeration


theorem exists_two_pow_mul_odd (n : ℕ) :
    0 < n → ∃ a d : ℕ, 0 < d ∧ Odd d ∧ n = 2 ^ a * d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases even : 2 ∣ n
    · obtain ⟨m, rfl⟩ := even
      have hm : 0 < m := by omega
      have smaller : m < 2 * m := by omega
      obtain ⟨a, d, hd, odd, eq⟩ := ih m smaller hm
      refine ⟨a + 1, d, hd, odd, ?_⟩
      rw [eq, pow_succ]
      ring
    · refine ⟨0, n, hn, ?_, by simp⟩
      exact Nat.odd_iff.mpr (by omega)

theorem odd_component_dvd {a d k D n : ℕ}
    (odd : Odd d) (form : n = 2 ^ a * d) (budget : n ∣ 2 ^ k * D) : d ∣ D := by
  have dn : d ∣ n := by rw [form]; exact dvd_mul_left d (2 ^ a)
  have total : d ∣ 2 ^ k * D := dn.trans budget
  exact ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left total

end FleetDivisorEnumeration

end

section

namespace FleetSuccessorCertificates

theorem parent_lower (r K : ℕ) (rp : r.Prime) (r3 : 3 < r)
    (_K2 : 2 ≤ K)
    (excluded : ∀ k : ℕ, 2 ≤ k → k < K → Even k → ¬ (k * r - 1).Prime) :
    ∀ i : ℕ, i.Prime → 3 < i → r ∣ i + 1 → K * r ≤ i + 1 := by
  intro i ip i3 edge
  obtain ⟨k, eq⟩ := edge
  have rodd := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have iodd := Nat.odd_iff.mp (ip.odd_of_ne_two (by omega))
  have k2 : 2 ≤ k := by
    by_contra small
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl
    · simp at eq
    · simp at eq
      omega
  have even : Even k := by
    apply Nat.even_iff.mpr
    have mods := congrArg (fun t : ℕ => t % 2) eq
    rw [Nat.mul_mod, rodd] at mods
    omega
  by_contra bad
  have eq' : i + 1 = k * r := by simpa [Nat.mul_comm] using eq
  have kK : k < K := by
    exact Nat.lt_of_mul_lt_mul_right (show k * r < K * r by omega)
  have repr : i = k * r - 1 := by omega
  exact excluded k k2 kK even (repr ▸ ip)

end FleetSuccessorCertificates

end

section

open scoped BigOperators
open scoped Classical

namespace FleetCoarseCutoff

theorem pure_reciprocal_bound (E : Finset ℕ) (N : ℕ)
    (lower : ∀ r ∈ E, N ≤ r)
    (powers : ∀ r ∈ E, ∃ a : ℕ, r + 1 = 2 ^ a) :
    (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤ 4 / ((N : ℚ) + 1) := by
  classical
  by_cases nonempty : E.Nonempty
  · let r0 := E.min' nonempty
    have member : r0 ∈ E := E.min'_mem nonempty
    obtain ⟨A, hA⟩ := powers r0 member
    have bounded : ∀ r ∈ E, ∃ a : ℕ, A ≤ a ∧ r + 1 = 2 ^ a := by
      intro r hr
      obtain ⟨a, ha⟩ := powers r hr
      have min : r0 ≤ r := E.min'_le r hr
      have powle : 2 ^ A ≤ 2 ^ a := by omega
      exact ⟨a, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powle, ha⟩
    have tail := FleetPureTerminalTail.pure_reciprocal_tail E A bounded
    have base : (N : ℚ) + 1 ≤ (2 : ℚ) ^ A := by
      have h : N + 1 ≤ 2 ^ A := by have := lower r0 member; omega
      exact_mod_cast h
    calc
      (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤ 4 / (2 : ℚ) ^ A := tail
      _ ≤ 4 / ((N : ℚ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · have empty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp only [empty, Finset.sum_empty]
    positivity

/-- A coarse charge bound used only to make the next prime range finite.
    The sharper knapsack bound is used to close leaves of the search. -/
theorem terminal_product_bound (E : Finset ℕ) (N M : ℕ)
    (cutoff : 2 * M + 3 < N)
    (lower : ∀ r ∈ E, N ≤ r)
    (card : (E.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)).card ≤ M) :
    (∏ r ∈ E, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
      ((N : ℚ) + 1) / ((N : ℚ) - (2 * (M : ℚ) + 3)) := by
  classical
  let P := E.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := E \ P
  have sub : P ⊆ E := Finset.filter_subset _ _
  have Qeq : Q = E.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have Qcard : Q.card ≤ M := by simpa only [Qeq] using card
  have pure : (∑ r ∈ P, 2 / ((r : ℚ) + 1)) ≤ 4 / ((N : ℚ) + 1) :=
    pure_reciprocal_bound P N (fun r hr => lower r (sub hr))
      (fun r hr => (Finset.mem_filter.mp hr).2)
  have other : (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) ≤
      2 * (M : ℚ) / ((N : ℚ) + 1) := by
    calc
      (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) ≤ ∑ _r ∈ Q, 2 / ((N : ℚ) + 1) := by
        apply Finset.sum_le_sum
        intro r hr
        have h : (N : ℚ) ≤ r := by
          exact_mod_cast lower r (Finset.mem_sdiff.mp hr).1
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith
      _ = (Q.card : ℚ) * (2 / ((N : ℚ) + 1)) := by simp
      _ ≤ (M : ℚ) * (2 / ((N : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Qcard) (by positivity)
      _ = 2 * (M : ℚ) / ((N : ℚ) + 1) := by ring
  have split : (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) +
      (∑ r ∈ P, 2 / ((r : ℚ) + 1)) = ∑ r ∈ E, 2 / ((r : ℚ) + 1) :=
    Finset.sum_sdiff sub
  have total : (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤
      (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) := by
    calc
      (∑ r ∈ E, 2 / ((r : ℚ) + 1)) =
          (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) +
            (∑ r ∈ P, 2 / ((r : ℚ) + 1)) := split.symm
      _ ≤ 2 * (M : ℚ) / ((N : ℚ) + 1) + 4 / ((N : ℚ) + 1) :=
        add_le_add other pure
      _ = (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) := by ring
  have large : ∀ r ∈ E, 1 < r := by
    intro r hr
    have := lower r hr
    omega
  let product := ∏ r ∈ E, (((r : ℚ) + 1) / ((r : ℚ) - 1))
  have positive : 0 < product := by
    apply Finset.prod_pos
    intro r hr
    have h : (1 : ℚ) < r := by exact_mod_cast large r hr
    apply div_pos <;> linarith
  have invert : (∏ r ∈ E, (((r : ℚ) - 1) / (r + 1))) * product = 1 := by
    dsimp [product]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ r ∈ E, (((r : ℚ) - 1) / (r + 1)) *
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) = 1 := by
      intro r hr
      have h : (1 : ℚ) < r := by exact_mod_cast large r hr
      have nz : (r : ℚ) - 1 ≠ 0 := by linarith
      have nz' : (r : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl each]
    simp
  have loss := (FleetPureTerminalTail.reciprocal_charge_loss E large).trans total
  have bounded : (1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1)) * product ≤ 1 := by
    have low : 1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) ≤
        ∏ r ∈ E, (((r : ℚ) - 1) / (r + 1)) := by linarith
    have h := mul_le_mul_of_nonneg_right low positive.le
    rwa [invert] at h
  have cancel : ((N : ℚ) + 1) *
      (1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1)) =
      (N : ℚ) - (2 * (M : ℚ) + 3) := by
    field_simp
    ring
  have scaled := mul_le_mul_of_nonneg_left bounded (by positivity : (0 : ℚ) ≤ (N : ℚ) + 1)
  rw [← mul_assoc, cancel, mul_one] at scaled
  have cut : 2 * (M : ℚ) + 3 < N := by exact_mod_cast cutoff
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < (N : ℚ) - (2 * (M : ℚ) + 3))).mpr
  simpa only [mul_comm] using scaled

end FleetCoarseCutoff

end

section

open scoped BigOperators

namespace FleetMinimumTerminal

/-- Odd prime successors grow by at least a factor of two along a divisor edge.
    This is the same elementary argument as the canonical ancestor's growth lemma. -/
theorem prime_successor_growth {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (q3 : 3 < q) (r3 : 3 < r) (divisor : q ∣ r + 1) : 2 * q ≤ r + 1 := by
  obtain ⟨t, eq⟩ := divisor
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  have two : 2 ≤ t := by
    by_contra! small
    obtain ⟨a, ha⟩ := qo
    obtain ⟨b, hb⟩ := ro
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst t <;> simp at eq
    omega
  simpa [eq, Nat.mul_comm] using Nat.mul_le_mul_right q two

theorem minimum_is_terminal (R : Finset ℕ) (r : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s) (member : r ∈ R)
    (minimum : ∀ s ∈ R, r ≤ s) : ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro q hq edge
  have growth := prime_successor_growth (primes q hq).1 (primes r member).1
    (primes q hq).2 (primes r member).2 edge
  have lower := minimum q hq
  have large := (primes r member).2
  omega

/-- The successor of the least remaining support prime spends only the current
    odd budget and powers of two after reserving a three from Q and from z+1. -/
theorem minimum_terminal_budget (p v D : ℕ) (R : Finset ℕ) (r z : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (member : r ∈ R) (minimum : ∀ s ∈ R, r ≤ s)
    (seed_member : z ∈ R) (distinct : z ≠ r)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    r + 1 ∣ 2 ^ (p - v) * D := by
  classical
  have sub : ({r} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr member
  have no_seed : z ∉ ({r} : Finset ℕ) := by simpa using distinct
  have terminal : ∀ x ∈ ({r} : Finset ℕ), ∀ q ∈ R, ¬ q ∣ x + 1 := by
    intro x hx
    have eq : x = r := Finset.mem_singleton.mp hx
    subst x
    exact minimum_is_terminal R r primes member minimum
  have reserved := FleetReservedTerminalBudget.reserved_terminal_budget
    R {r} sub p v (9 * D) z seed_member no_seed seed reserve primes terminal balance
  have cancelled := FleetTerminalTokenCount.cancel_reserved_nine {r} (p - v) D reserved
  simpa using cancelled

/-- A minimum support prime has a fully enumerated dyadic successor: a positive
    exponent and a positive odd divisor of the current scalar budget. -/
theorem minimum_dyadic_extraction (p v D : ℕ) (R : Finset ℕ) (r z : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (member : r ∈ R) (minimum : ∀ s ∈ R, r ≤ s)
    (seed_member : z ∈ R) (distinct : z ≠ r)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ Odd d ∧ r + 1 = 2 ^ a * d ∧ d ∣ D := by
  have budget := minimum_terminal_budget p v D R r z primes member minimum
    seed_member distinct seed reserve balance
  obtain ⟨a, d, positive, odd, form⟩ :=
    FleetDivisorEnumeration.exists_two_pow_mul_odd (r + 1) (by omega)
  have divisor : d ∣ D := FleetDivisorEnumeration.odd_component_dvd odd form budget
  have rodd := Nat.odd_iff.mp ((primes r member).1.odd_of_ne_two (by have := (primes r member).2; omega))
  have dodd := Nat.odd_iff.mp odd
  have exponent : 1 ≤ a := by
    by_contra small
    have zero : a = 0 := by omega
    rw [zero, pow_zero, one_mul] at form
    omega
  exact ⟨a, d, exponent, positive, odd, form, divisor⟩

end FleetMinimumTerminal

end

section

open scoped BigOperators

namespace FleetRoundedProduct

theorem scaled_list_prod_nonneg (S : ℕ) (C : ℕ → ℕ) (xs : List ℕ) :
    0 ≤ (xs.map (fun x => (C x : ℚ) / S)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (by positivity) ih

theorem rounding_step (S : ℕ) (up : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) (b c : ℕ) :
    ((b : ℚ) / S) * ((c : ℚ) / S) ≤ (up (b * c) : ℚ) / S := by
  have hs : (0 : ℚ) < S := by exact_mod_cast positive
  have hs0 : (S : ℚ) ≠ 0 := ne_of_gt hs
  have rounded : (b : ℚ) * c ≤ (up (b * c) : ℚ) * S := by exact_mod_cast cover (b * c)
  calc
    ((b : ℚ) / S) * ((c : ℚ) / S) = ((b : ℚ) * c) / ((S : ℚ) * S) := by ring
    _ ≤ ((up (b * c) : ℚ) * S) / ((S : ℚ) * S) :=
      div_le_div_of_nonneg_right rounded (by positivity)
    _ = (up (b * c) : ℚ) / S := by field_simp

theorem rounded_fold_ratio_bound (S : ℕ) (up C : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) :
    ∀ (xs : List ℕ) (b : ℕ),
      ((b : ℚ) / S) * (xs.map (fun x => (C x : ℚ) / S)).prod ≤
        ((xs.foldl (fun (v : ℕ) x => up (v * C x)) b : ℕ) : ℚ) / S := by
  intro xs
  induction xs with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    calc
      ((b : ℚ) / S) * (((C x : ℚ) / S) *
          (xs.map (fun y => (C y : ℚ) / S)).prod) =
        (((b : ℚ) / S) * ((C x : ℚ) / S)) *
          (xs.map (fun y => (C y : ℚ) / S)).prod := by ring
      _ ≤ ((up (b * C x) : ℚ) / S) *
          (xs.map (fun y => (C y : ℚ) / S)).prod :=
        mul_le_mul_of_nonneg_right (rounding_step S up positive cover b (C x))
          (scaled_list_prod_nonneg S C xs)
      _ ≤ ((xs.foldl (fun (v : ℕ) y => up (v * C y)) (up (b * C x)) : ℕ) : ℚ) / S :=
        ih (up (b * C x))

theorem rounded_product_bound (S : ℕ) (up C : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) (xs : List ℕ) :
    (xs.map (fun x => (C x : ℚ) / S)).prod ≤
      ((xs.foldl (fun (v : ℕ) x => up (v * C x)) S : ℕ) : ℚ) / S := by
  have hs : (S : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  simpa [hs] using rounded_fold_ratio_bound S up C positive cover xs S

theorem subset_product_le (A B : Finset ℕ) (S : ℕ) (C : ℕ → ℕ)
    (sub : A ⊆ B) (one : ∀ x ∈ B, (1 : ℚ) ≤ (C x : ℚ) / S) :
    (∏ x ∈ A, (C x : ℚ) / S) ≤ ∏ x ∈ B, (C x : ℚ) / S := by
  exact Finset.prod_le_prod_of_subset_of_one_le sub
    (fun _ _ => by positivity) (fun x hx _ => one x hx)

end FleetRoundedProduct

end

section

open scoped BigOperators

namespace FleetSeparableTokenBound

def primeWeight (weight : ℕ → ℚ) (n : ℕ) : ℚ :=
  (n.primeFactorsList.map weight).prod

theorem list_prod_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (ps : List ℕ) : 1 ≤ (ps.map weight).prod := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      1 ≤ (ps.map weight).prod := ih
      _ = 1 * (ps.map weight).prod := (one_mul _).symm
      _ ≤ weight q * (ps.map weight).prod :=
        mul_le_mul_of_nonneg_right (one q) (le_trans (by norm_num) ih)

theorem primeWeight_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (n : ℕ) : 1 ≤ primeWeight weight n :=
  list_prod_one_le weight one n.primeFactorsList

theorem primeWeight_mul (weight : ℕ → ℚ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight weight (a * b) = primeWeight weight a * primeWeight weight b := by
  unfold primeWeight
  calc
    ((a * b).primeFactorsList.map weight).prod =
        ((a.primeFactorsList ++ b.primeFactorsList).map weight).prod :=
      ((Nat.perm_primeFactorsList_mul ha hb).map weight).prod_eq
    _ = (a.primeFactorsList.map weight).prod * (b.primeFactorsList.map weight).prod := by
      rw [List.map_append, List.prod_append]

theorem primeWeight_eq_of_prime_tokens (weight : ℕ → ℚ) (ps : List ℕ) (n : ℕ)
    (product : ps.prod = n) (primes : ∀ q ∈ ps, q.Prime) :
    primeWeight weight n = (ps.map weight).prod := by
  exact ((Nat.primeFactorsList_unique product primes).map weight).prod_eq.symm

theorem primeWeight_mono_of_dvd (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    {a b : ℕ} (divides : a ∣ b) (positive : 0 < b) :
    primeWeight weight a ≤ primeWeight weight b := by
  obtain ⟨c, rfl⟩ := divides
  have az : a ≠ 0 := by
    intro zero
    simp [zero] at positive
  have cz : c ≠ 0 := by
    intro zero
    simp [zero] at positive
  rw [primeWeight_mul weight az cz]
  have nonnegative : 0 ≤ primeWeight weight a :=
    le_trans (by norm_num) (primeWeight_one_le weight one a)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (primeWeight_one_le weight one c) nonnegative

theorem primeWeight_prod (weight : ℕ → ℚ) (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 0 < cost r) →
      primeWeight weight (∏ r ∈ E, cost r) = ∏ r ∈ E, primeWeight weight (cost r) := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp [primeWeight]
  | @insert a E absent ih =>
    intro positive
    have apos : 0 < cost a := positive a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 0 < cost r :=
      fun r hr => positive r (Finset.mem_insert_of_mem hr)
    have product_pos : 0 < ∏ r ∈ E, cost r := Finset.prod_pos rest
    simp only [Finset.prod_insert absent]
    rw [primeWeight_mul weight apos.ne' product_pos.ne', ih rest]

theorem prime_tokens_prod_pos (ps : List ℕ) :
    (∀ q ∈ ps, q.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons q ps ih =>
    intro primes
    exact Nat.mul_pos (primes q (by simp)).pos
      (ih (fun r hr => primes r (by simp [hr])))

/-- Each terminal charge can be paid by the weights of its prime-factor tokens.
    Divisibility of the total cost prevents any token from being overspent. -/
theorem prod_le_token_product (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime)
    (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (E : Finset ℕ) (cost : ℕ → ℕ) (charge : ℕ → ℚ)
    (large : ∀ r ∈ E, 1 < cost r)
    (nonnegative : ∀ r ∈ E, 0 ≤ charge r)
    (covered : ∀ r ∈ E, charge r ≤ primeWeight weight (cost r))
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) :
    (∏ r ∈ E, charge r) ≤ (ps.map weight).prod := by
  calc
    (∏ r ∈ E, charge r) ≤ ∏ r ∈ E, primeWeight weight (cost r) :=
      Finset.prod_le_prod nonnegative covered
    _ = primeWeight weight (∏ r ∈ E, cost r) :=
      (primeWeight_prod weight E cost (fun r hr => Nat.zero_lt_one.trans (large r hr))).symm
    _ ≤ primeWeight weight ps.prod :=
      primeWeight_mono_of_dvd weight one budget (prime_tokens_prod_pos ps primes)
    _ = (ps.map weight).prod := primeWeight_eq_of_prime_tokens weight ps ps.prod rfl primes

theorem list_sum_nonneg {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) : 0 ≤ (xs.map x).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (nonnegative q) ih

theorem one_add_sum_le_prod {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) :
    1 + (xs.map x).sum ≤ (xs.map (fun q => 1 + x q)).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have cross : 0 ≤ x q * (xs.map x).sum :=
      mul_nonneg (nonnegative q) (list_sum_nonneg x nonnegative xs)
    calc
      1 + (x q + (xs.map x).sum) ≤
          1 + (x q + (xs.map x).sum) + x q * (xs.map x).sum :=
        le_add_of_nonneg_right cross
      _ = (1 + x q) * (1 + (xs.map x).sum) := by ring
      _ ≤ (1 + x q) * (xs.map (fun r => 1 + x r)).prod :=
        mul_le_mul_of_nonneg_left ih (add_nonneg (by norm_num) (nonnegative q))

end FleetSeparableTokenBound

end

section

namespace FleetCertificate

/-- Numeric state carried by the finite certificate.  The semantic predicate
    also carries the remaining prime support and the reserved large prime. -/
structure State where
  tokens : List ℕ
  exponent : ℕ
  lower : ℕ
  deriving DecidableEq, Repr

def huge : ℕ := 2 ^ 200
def scale : ℕ := 2 ^ 80
def State.budget (s : State) : ℕ := s.tokens.prod
def State.needNum (s : State) : ℕ :=
  9 * s.budget * huge * (huge - 1)
def State.needDen (s : State) : ℕ :=
  2 ^ s.exponent * (huge + 1) ^ 2

theorem all_true_of_mem {α : Type*} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) {x : α} (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

end FleetCertificate

end

section

namespace FleetCertificate

def scan (excluded : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => start
  | fuel + 1, start =>
      if excluded start then scan excluded fuel (start + 1) else start

theorem scan_ge (excluded : ℕ → Bool) (fuel start : ℕ) :
    start ≤ scan excluded fuel start := by
  induction fuel generalizing start with
  | zero => simp [scan]
  | succ fuel ih =>
    by_cases h : excluded start = true
    · simpa [scan, h] using (Nat.le_succ start).trans (ih (start + 1))
    · simp [scan, h]

theorem scan_le (excluded : ℕ → Bool) (fuel start actual : ℕ)
    (lower : start ≤ actual) (live : excluded actual = false) :
    scan excluded fuel start ≤ actual := by
  induction fuel generalizing start with
  | zero => simpa [scan] using lower
  | succ fuel ih =>
    by_cases h : excluded start = true
    · have different : start ≠ actual := by
        intro eq
        subst actual
        simp [h] at live
      have next : start + 1 ≤ actual := by omega
      simpa [scan, h] using ih (start + 1) next
    · simpa [scan, h] using lower

theorem scan_excludes_below (excluded : ℕ → Bool) (fuel start n : ℕ)
    (lower : start ≤ n) (upper : n < scan excluded fuel start) :
    excluded n = true := by
  induction fuel generalizing start with
  | zero => simp [scan] at upper; omega
  | succ fuel ih =>
    by_cases h : excluded start = true
    · by_cases eq : n = start
      · simpa [eq] using h
      · apply ih (start + 1) (by omega)
        simpa [scan, h] using upper
    · simp [scan, h] at upper
      omega

def scanLimit : ℕ := 2 ^ 50
def exponentLimit : ℕ := 60

def dyadicIndex (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  scan (fun a => decide (d * 2 ^ a - 1 < N) ||
    (decide (d * 2 ^ a - 1 < scanLimit) && composite (d * 2 ^ a - 1))) 100 1

def dyadicFloor (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  d * 2 ^ dyadicIndex composite d N - 1

def parentIndex (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  scan (fun k => decide (2 * k * r - 1 < scanLimit) &&
    composite (2 * k * r - 1)) 40 1

def parentFloor (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  2 * parentIndex composite r * r - 1

theorem composite_false_of_prime (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r : ℕ) (prime : r.Prime) :
    composite r = false := by
  cases h : composite r with
  | false => rfl
  | true => exact False.elim (sound r h prime)

theorem dyadicIndex_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) : dyadicIndex composite d N ≤ a := by
  have live := composite_false_of_prime composite sound (d * 2 ^ a - 1) prime
  apply scan_le _ 100 1 a positive
  simp [live, not_lt.mpr large]

theorem dyadicFloor_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) :
    dyadicFloor composite d N ≤ d * 2 ^ a - 1 := by
  have index := dyadicIndex_le composite sound d N a positive large prime
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) index
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1

theorem parentIndex_ge (composite : ℕ → Bool) (r : ℕ) :
    1 ≤ parentIndex composite r := scan_ge _ 40 1

theorem parentIndex_excludes (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r k : ℕ)
    (positive : 1 ≤ k) (before : k < parentIndex composite r) :
    ¬ (2 * k * r - 1).Prime := by
  have excluded := scan_excludes_below
    (fun j => decide (2 * j * r - 1 < scanLimit) && composite (2 * j * r - 1))
    40 1 k positive before
  simp only [Bool.and_eq_true] at excluded
  exact sound _ excluded.2

def divisorList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divisorList ps ++ (divisorList ps).map (fun d => p * d)

theorem divisorList_complete (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) {d : ℕ} (hd : d ∣ ps.prod) :
    d ∈ divisorList ps := by
  induction ps generalizing d with
  | nil =>
    have one : d = 1 := Nat.dvd_one.mp hd
    simp [divisorList, one]
  | cons p ps ih =>
    have pp := primes p (by simp)
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => primes q (by simp [hq])
    change d ∣ p * ps.prod at hd
    by_cases hpd : p ∣ d
    · obtain ⟨a, rfl⟩ := hpd
      have ha : a ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ih rest ha, rfl⟩))
    · have co : d.Coprime p := (pp.coprime_iff_not_dvd.mpr hpd).symm
      have smaller : d ∣ ps.prod := co.dvd_of_dvd_mul_left hd
      exact List.mem_append.mpr (Or.inl (ih rest smaller))

def removeCost : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then removeCost (d / p) ps
      else p :: removeCost d ps

structure Choice where
  oddPart : ℕ
  dyadicExponent : ℕ
  deriving DecidableEq, Repr

def Choice.value (c : Choice) : ℕ := c.oddPart * 2 ^ c.dyadicExponent - 1
def Choice.rest (c : Choice) (s : State) : List ℕ := removeCost c.oddPart s.tokens
def Choice.child (c : Choice) (s : State) : State :=
  { tokens := c.value :: c.rest s
    exponent := s.exponent + c.dyadicExponent
    lower := c.value + 1 }

def cutoff (s : State) : ℕ :=
  ((2 * s.tokens.length + 4) * s.needDen) / (s.needNum - s.needDen) +
    2 * s.tokens.length + 4

def choiceRange (d N U : ℕ) : ℕ → ℕ → List Choice
  | 0, _ => []
  | fuel + 1, a =>
      if d * 2 ^ a - 1 ≤ U then
        let rest := choiceRange d N U fuel (a + 1)
        if N ≤ d * 2 ^ a - 1 then ⟨d, a⟩ :: rest else rest
      else []

theorem choiceRange_complete (d N U fuel start a : ℕ)
    (starts : start ≤ a) (ends : a < start + fuel)
    (lower : N ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ U) :
    (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel start := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) starts
    have smaller := Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1
    have in_upper : d * 2 ^ start - 1 ≤ U := smaller.trans upper
    by_cases same : a = start
    · subst a
      simp [choiceRange, in_upper, lower]
    · have tail : (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel (start + 1) :=
        ih (start + 1) (by omega) (by omega)
      by_cases in_lower : N ≤ d * 2 ^ start - 1
      · simp [choiceRange, in_upper, in_lower, tail]
      · simpa [choiceRange, in_upper, in_lower] using tail

def rawChoices (s : State) : List Choice :=
  (divisorList s.tokens).eraseDups.flatMap (fun d =>
    choiceRange d s.lower (cutoff s) exponentLimit 1)

theorem rawChoices_complete (s : State) (d a : ℕ)
    (hd : d ∈ divisorList s.tokens) (ha : 0 < a) (hb : a ≤ exponentLimit)
    (lower : s.lower ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ cutoff s) :
    (⟨d, a⟩ : Choice) ∈ rawChoices s := by
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · simpa using hd
  · exact choiceRange_complete d s.lower (cutoff s) exponentLimit 1 a
      (by omega) (by omega) lower upper

def choiceActive (composite : ℕ → Bool) (s : State) (c : Choice) : Bool :=
  decide (s.lower ≤ c.value ∧ c.value ≤ cutoff s ∧ composite c.value = false ∧
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value)

def choiceValid (s : State) (c : Choice) : Bool :=
  decide (0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge) &&
  (c.rest s).all (fun q => decide (q ∈ s.tokens))

def stepGate (s : State) : Bool :=
  decide (s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
    cutoff s < huge ∧ 3 < s.lower)

def branchChecks (composite : ℕ → Bool) (s : State) : Bool :=
  stepGate s && (rawChoices s).all (fun c =>
    if choiceActive composite s c then choiceValid s c else true)

def childList (composite : ℕ → Bool) (s : State) : List State :=
  ((rawChoices s).filter (choiceActive composite s)).map (fun c => c.child s)

def children (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if branchChecks composite s then some (childList composite s) else none

theorem children_checks (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : branchChecks composite s = true := by
  by_cases checks : branchChecks composite s = true
  · exact checks
  · simp [children, checks] at h

theorem children_list (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : childList composite s = cs := by
  have checks := children_checks composite s cs h
  simpa [children, checks] using h

theorem children_gate (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : stepGate s = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  exact checked.1

theorem choice_valid_of_children (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : choiceValid s c = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  have row := all_true_of_mem _ _ checked.2 hc
  simpa [active] using row

theorem choice_child_mem (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : c.child s ∈ cs := by
  rw [← children_list composite s cs h]
  apply List.mem_map.mpr
  exact ⟨c, List.mem_filter.mpr ⟨hc, active⟩, rfl⟩

theorem choice_valid_facts (s : State) (c : Choice) (h : choiceValid s c = true) :
    0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge ∧
    (∀ q ∈ c.rest s, q ∈ s.tokens) := by
  have parts := h
  simp only [choiceValid, Bool.and_eq_true] at parts
  have numeric : 0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
      c.oddPart * (c.rest s).prod = s.budget ∧
      s.exponent + c.dyadicExponent ≤ huge := of_decide_eq_true parts.1
  refine ⟨numeric.1, numeric.2.1, numeric.2.2.1, numeric.2.2.2, ?_⟩
  intro q hq
  exact of_decide_eq_true (all_true_of_mem _ _ parts.2 hq)

end FleetCertificate

end

section

namespace FleetCertificate

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem ceilDiv_cover (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have remainder := Nat.mod_lt (a + b - 1) hb
  have division := Nat.mod_add_div (a + b - 1) b
  rw [Nat.mul_comm b ((a + b - 1) / b)] at division
  have positive : 1 ≤ a + b := by omega
  have cancel := Nat.sub_add_cancel positive
  unfold ceilDiv
  omega


def chargeNum (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  (r + 1) * (parentFloor composite r + 1)

def chargeDen (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  r * (parentFloor composite r - 1)

def roundedCharge (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  ceilDiv (scale * chargeNum composite r) (chargeDen composite r)

def chargeCheck (composite : ℕ → Bool) (r C : ℕ) : Bool :=
  decide (1 < r ∧ 0 < chargeDen composite r ∧
    scale * chargeNum composite r ≤ C * chargeDen composite r)






def smallPureExponents : List ℕ := [2, 3, 5, 7, 13, 17, 19, 31]

def smallPureCheck (composite : ℕ → Bool) : Bool :=
  (List.range 61).all (fun a =>
    if 2 ≤ a ∧ a ∉ smallPureExponents then composite (2 ^ a - 1) else true)

theorem smallPureCheck_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (h : smallPureCheck composite = true) (a : ℕ) (ha : 2 ≤ a)
    (upper : a < 61) (omitted : a ∉ smallPureExponents) :
    ¬ (2 ^ a - 1).Prime := by
  apply sound
  have entry := all_true_of_mem _ _ h (List.mem_range.mpr upper)
  simpa [ha, omitted] using entry

def purePriceChecks (composite : ℕ → Bool) (N : ℕ) : Bool :=
  smallPureExponents.all (fun a =>
    if N ≤ 2 ^ a - 1 then chargeCheck composite (2 ^ a - 1) (roundedCharge composite (2 ^ a - 1))
    else true)

/-- For all exponents a≥61 the generic reciprocal-loss cap is
    2^59/(2^59-1). This deliberately includes even exponents as well. -/
def roundedPureTail : ℕ := ceilDiv (scale * 2 ^ 59) (2 ^ 59 - 1)

def roundedPureFinite (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  (smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))).foldl
    (fun B a => ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale

def roundedPure (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  ceilDiv (roundedPureFinite composite N * roundedPureTail) scale

structure BoundsPacket where
  divisors : List ℕ
  prices : List (ℕ × ℕ)
  potentials : List (ℕ × ℕ)
  pure : ℕ
  combined : ℕ
  deriving Repr




def no383Initial : State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281Initial : State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

end FleetCertificate

end

section

open scoped BigOperators

namespace FleetCertificate

/-- A semantic counterexample at an exact numerical search state. The binary
    seed and a reserved large prime are retained through every branch. -/
structure Witness (s : State) where
  p : ℕ
  support : Finset ℕ
  reserved : ℕ
  p_prime : p.Prime
  p_large : huge ≤ p
  exponent_small : s.exponent ≤ huge
  lower_large : 3 < s.lower
  token_primes : ∀ q ∈ s.tokens, q.Prime
  support_primes : ∀ r ∈ support, r.Prime ∧ s.lower ≤ r
  reserved_mem : reserved ∈ support
  reserved_large : huge ≤ reserved
  seed_three : 3 ∣ 2 ^ p + 1
  reserve_three : 3 ∣ reserved + 1
  unique_parent : ∀ r ∈ support, ∀ i ∈ support, ∀ j ∈ support,
    r ∣ i + 1 → r ∣ j + 1 → i = j
  balance : (2 ^ p + 1) * (∏ r ∈ support, (r + 1)) =
    2 ^ (p - s.exponent) * (9 * s.budget) * (∏ r ∈ support, r)

def Counterexample (s : State) : Prop := Nonempty (Witness s)

theorem Witness.support_positive {s : State} (w : Witness s) :
    ∀ r ∈ w.support, 0 < r := fun r hr => (w.support_primes r hr).1.pos

theorem Witness.budget_positive {s : State} (w : Witness s) : 0 < s.budget :=
  FleetPrimeTokenCount.prime_product_pos s.tokens w.token_primes

/-- Exact state transition. The next token list is checked by a product
    identity and membership, so its construction algorithm need not be trusted. -/
def Witness.erase {s : State} (w : Witness s)
    (r a d : ℕ) (rest : List ℕ)
    (member : r ∈ w.support) (small : r < huge)
    (dyadic : r + 1 = 2 ^ a * d) (d_positive : 0 < d)
    (budget : s.budget = d * rest.prod)
    (tokens : ∀ q ∈ rest, q ∈ s.tokens)
    (exponent : s.exponent + a ≤ huge)
    (minimum : ∀ q ∈ w.support.erase r, r + 1 ≤ q) :
    Witness ⟨r :: rest, s.exponent + a, r + 1⟩ := by
  have rp : r.Prime := (w.support_primes r member).1
  have rlarge : 3 < r := lt_of_lt_of_le w.lower_large (w.support_primes r member).2
  have zne : w.reserved ≠ r := by have := w.reserved_large; omega
  have original : (2 ^ w.p + 1) * (∏ q ∈ w.support, (q + 1)) =
      2 ^ (w.p - s.exponent) * (d * (9 * rest.prod)) *
        (∏ q ∈ w.support, q) := by
    rw [w.balance, budget]
    ring
  have reduced := FleetResidualStep.erase_balance w.p s.exponent a d
    (9 * rest.prod) r w.support d_positive (exponent.trans w.p_large)
    member dyadic original
  refine {
    p := w.p
    support := w.support.erase r
    reserved := w.reserved
    p_prime := w.p_prime
    p_large := w.p_large
    exponent_small := exponent
    lower_large := by change 3 < r + 1; omega
    token_primes := ?_
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne, w.reserved_mem⟩
    reserved_large := w.reserved_large
    seed_three := w.seed_three
    reserve_three := w.reserve_three
    unique_parent := ?_
    balance := ?_
  }
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact rp
    · exact w.token_primes q (tokens q hq)
  · intro q hq
    exact ⟨(w.support_primes q (Finset.mem_of_mem_erase hq)).1, minimum q hq⟩
  · intro q hq i hi j hj first second
    exact w.unique_parent q (Finset.mem_of_mem_erase hq)
      i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) first second
  · dsimp [State.budget]
    convert reduced using 1
    ring

theorem Witness.euler_lower {s : State} (w : Witness s) :
    ((2 : ℚ) ^ 200 / (2 ^ 200 + 1)) * ((9 * s.budget : ℕ) : ℚ) /
      (2 : ℚ) ^ s.exponent <
        ∏ r ∈ w.support, (((r : ℚ) + 1) / r) := by
  have cutoff : 200 < huge := by norm_num [huge]
  have bound := FleetResidualStep.ratio_lower 200 w.p s.exponent (9 * s.budget)
    w.support (cutoff.trans_le w.p_large) (w.exponent_small.trans w.p_large)
    (Nat.mul_pos (by decide) w.budget_positive) w.support_positive w.balance
  convert bound using 1
  ring

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

noncomputable def terminalSet (R : Finset ℕ) : Finset ℕ :=
  R.filter (fun r => ∀ q ∈ R, ¬ q ∣ r + 1)

theorem terminalSet_subset (R : Finset ℕ) : terminalSet R ⊆ R :=
  Finset.filter_subset _ _

theorem terminalSet_terminal (R : Finset ℕ) :
    ∀ r ∈ terminalSet R, ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro r hr
  exact (Finset.mem_filter.mp hr).2

theorem terminalSet_child (R : Finset ℕ) :
    ∀ i ∈ R \ terminalSet R, ∃ r ∈ R, r ∣ i + 1 := by
  intro i hi
  obtain ⟨member, absent⟩ := Finset.mem_sdiff.mp hi
  by_contra no
  push Not at no
  exact absent (Finset.mem_filter.mpr ⟨member, no⟩)

noncomputable def Witness.terminals {s : State} (w : Witness s) : Finset ℕ :=
  (terminalSet w.support).erase w.reserved

theorem Witness.terminals_subset {s : State} (w : Witness s) :
    w.terminals ⊆ w.support := by
  intro r hr
  exact terminalSet_subset w.support (Finset.mem_of_mem_erase hr)

theorem Witness.primes_three {s : State} (w : Witness s) :
    ∀ r ∈ w.support, r.Prime ∧ 3 < r := by
  intro r hr
  exact ⟨(w.support_primes r hr).1,
    lt_of_lt_of_le w.lower_large (w.support_primes r hr).2⟩

theorem Witness.terminal_budget {s : State} (w : Witness s) :
    (∏ r ∈ w.terminals, (r + 1)) ∣ 2 ^ (w.p - s.exponent) * s.budget := by
  have spent := FleetReservedTerminalBudget.reserved_terminal_budget
    w.support w.terminals w.terminals_subset w.p s.exponent (9 * s.budget)
    w.reserved w.reserved_mem (by simp [Witness.terminals])
    w.seed_three w.reserve_three w.primes_three
    (fun r hr => terminalSet_terminal w.support r (Finset.mem_of_mem_erase hr)) w.balance
  exact FleetTerminalTokenCount.cancel_reserved_nine w.terminals (w.p - s.exponent)
    s.budget spent

theorem Witness.terminal_odd_budget {s : State} (w : Witness s) :
    (∏ r ∈ w.terminals, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
  FleetOddTerminalCost.odd_cost_product_dvd w.terminals (w.p - s.exponent)
    s.budget w.terminal_budget

theorem Witness.nonpure_card {s : State} (w : Witness s) :
    (w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)).card ≤
      s.tokens.length := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.tokens.prod :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  exact FleetPrimeTokenCount.card_le_prime_token_count Q FleetOddTerminalCost.oddCost
    s.tokens w.token_primes
    (fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2) budget

def seedCap : ℚ := ((huge : ℚ) + 1) / ((huge : ℚ) - 1)
def State.need (s : State) : ℚ := (s.needNum : ℚ) / s.needDen

theorem huge_large : 3 < huge := by norm_num [huge]
theorem scale_positive : 0 < scale := by norm_num [scale]

theorem seedCap_positive : 0 < seedCap := by
  have hb : (3 : ℚ) < huge := by exact_mod_cast huge_large
  dsimp [seedCap]
  apply div_pos <;> linarith

theorem seedCap_one_le : 1 ≤ seedCap := by
  exact FleetReservedTerminalBudget.charge_one_le (by have := huge_large; omega)

theorem State.need_seedCap (s : State) :
    s.need * seedCap =
      ((2 : ℚ) ^ 200 / (2 ^ 200 + 1)) * ((9 * s.budget : ℕ) : ℚ) /
        (2 : ℚ) ^ s.exponent := by
  have hb : (1 : ℚ) < huge := by exact_mod_cast (show 1 < huge by have := huge_large; omega)
  have hn : 1 ≤ huge := by have := huge_large; omega
  have h1 : (huge : ℚ) - 1 ≠ 0 := by linarith
  have h2 : (huge : ℚ) + 1 ≠ 0 := by linarith
  have hpow : (2 : ℚ) ^ s.exponent ≠ 0 := by positivity
  simp only [State.need, State.needNum, State.needDen, seedCap, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]
  have hbpow : (huge : ℚ) = (2 : ℚ) ^ 200 := by norm_num [huge]
  rw [← hbpow]
  field_simp

theorem Witness.coarse_forest {s : State} (w : Witness s) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, FleetReservedTerminalBudget.charge r := by
  let g : ℕ → ℕ := fun r => 2 * r - 1
  have large : ∀ r ∈ w.support, 1 < r := by
    intro r hr
    have := (w.primes_three r hr).2
    omega
  have growth : ∀ r ∈ w.support, 2 * r ≤ g r + 1 := by
    intro r hr
    have := large r hr
    dsimp [g]
    omega
  have first : ∀ r ∈ w.support, ∀ i ∈ w.support, r ∣ i + 1 → g r ≤ i := by
    intro r hr i hi edge
    have bound := FleetMinimumTerminal.prime_successor_growth
      (w.primes_three r hr).1 (w.primes_three i hi).1
      (w.primes_three r hr).2 (w.primes_three i hi).2 edge
    dsimp [g]
    omega
  have forest := FleetRefinedForest.refined_leaf_product w.support
    (terminalSet w.support) (terminalSet_subset w.support) large
    (terminalSet_child w.support) w.unique_parent g growth first
  apply forest.trans
  apply Finset.prod_le_prod
  · intro r hr
    have hrR := terminalSet_subset w.support hr
    have rr : (1 : ℚ) < r := by exact_mod_cast large r hrR
    have gg : (1 : ℚ) < g r := by
      have h : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by exact_mod_cast growth r hrR
      linarith
    apply mul_nonneg
    · positivity
    · exact div_nonneg (by linarith) (by linarith)
  · intro r hr
    have hrR := terminalSet_subset w.support hr
    exact FleetRefinedForest.refined_charge_le r (g r) (large r hrR) (growth r hrR)

theorem Witness.need_lt_coarse_terminals {s : State} (w : Witness s) :
    s.need < ∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have ez := FleetReservedTerminalBudget.terminal_charge_erase_le
    (terminalSet w.support) w.reserved
    (fun r hr => by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega) zlarge
  have zcap : FleetReservedTerminalBudget.charge w.reserved ≤ seedCap :=
    FleetReservedTerminalBudget.charge_antitone
      (by have := huge_large; omega) w.reserved_large
  have prodnonneg : 0 ≤ ∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r := by
    apply Finset.prod_nonneg
    intro r hr
    apply FleetReservedTerminalBudget.charge_nonneg
    have := (w.primes_three r (w.terminals_subset hr)).2
    omega
  have bounded : (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      seedCap * (∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r) :=
    w.coarse_forest.trans (ez.trans (mul_le_mul_of_nonneg_right zcap prodnonneg))
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem State.needDen_positive (s : State) : 0 < s.needDen := by
  dsimp [State.needDen]
  positivity

theorem State.beyond_cutoff (s : State) (r : ℕ)
    (need : s.needDen < s.needNum) (large : cutoff s < r) :
    2 * s.tokens.length + 3 < r ∧
    ((r : ℚ) + 1) / ((r : ℚ) - (2 * (s.tokens.length : ℚ) + 3)) ≤ s.need := by
  let T : ℕ := 2 * s.tokens.length + 4
  let d : ℕ := s.needNum - s.needDen
  let q : ℕ := T * s.needDen / d
  have dpos : 0 < d := by dsimp [d]; omega
  have div := Nat.mod_add_div (T * s.needDen) d
  have rem := Nat.mod_lt (T * s.needDen) dpos
  have floor : T * s.needDen < (q + 1) * d := by
    calc
      T * s.needDen = (T * s.needDen) % d + d * q := div.symm
      _ < d + d * q := Nat.add_lt_add_right rem _
      _ = (q + 1) * d := by ring
  have rbound : q + T < r := by
    dsimp [cutoff] at large
    dsimp [q, T, d]
    omega
  have rt : 2 * s.tokens.length + 3 < r := by
    have inner : 2 * s.tokens.length + 3 < T := by dsimp [T]; omega
    exact inner.trans ((Nat.le_add_left T q).trans_lt rbound)
  refine ⟨rt, ?_⟩
  have rtq : 2 * (s.tokens.length : ℚ) + 3 < r := by exact_mod_cast rt
  have denq : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have ndq : (d : ℚ) = (s.needNum : ℚ) - s.needDen :=
    Nat.cast_sub (Nat.le_of_lt need)
  have floorq : (T : ℚ) * s.needDen < ((q : ℚ) + 1) * d := by exact_mod_cast floor
  have rboundq : (q : ℚ) + T < r := by exact_mod_cast rbound
  have Tq : (T : ℚ) = 2 * (s.tokens.length : ℚ) + 4 := by dsimp [T]; push_cast; ring
  have dpq : (0 : ℚ) < d := by exact_mod_cast dpos
  dsimp [State.need]
  apply (div_le_div_iff₀ (by linarith :
    (0 : ℚ) < (r : ℚ) - (2 * (s.tokens.length : ℚ) + 3)) denq).mpr
  have multiplied := mul_lt_mul_of_pos_right rboundq dpq
  have numerator : (s.needNum : ℚ) = (s.needDen : ℚ) + d := by linarith only [ndq]
  rw [numerator]
  rw [Tq] at floorq multiplied
  nlinarith only [floorq, multiplied]

theorem Witness.minimum_le_cutoff {s : State} (w : Witness s) (r : ℕ)
    (minimum : ∀ q ∈ w.support, r ≤ q)
    (need : s.needDen < s.needNum) : r ≤ cutoff s := by
  by_contra! large
  have beyond := s.beyond_cutoff r need large
  have terminal := FleetCoarseCutoff.terminal_product_bound w.terminals r s.tokens.length
    beyond.1 (fun q hq => minimum q (w.terminals_subset hq)) w.nonpure_card
  have lower := w.need_lt_coarse_terminals
  exact (not_lt_of_ge (terminal.trans beyond.2)) lower

theorem Witness.choice_abundance {s : State} (w : Witness s) (r a d : ℕ)
    (member : r ∈ w.support) (dpos : 0 < d) (form : r + 1 = 2 ^ a * d) :
    2 ^ (s.exponent + a) * d < 9 * s.budget * r := by
  let A := ∏ q ∈ w.support.erase r, (q + 1)
  let B := ∏ q ∈ w.support.erase r, q
  let P := 2 ^ (w.p - s.exponent)
  have Bpos : 0 < B := Finset.prod_pos
    (fun q hq => w.support_positive q (Finset.mem_of_mem_erase hq))
  have BA : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (w.support.erase r)
  have Ppos : 0 < P := by dsimp [P]; positivity
  have two : 2 ^ w.p = P * 2 ^ s.exponent := by
    dsimp [P]
    rw [← pow_add, Nat.sub_add_cancel (w.exponent_small.trans w.p_large)]
  have balance : (P * 2 ^ s.exponent + 1) * (2 ^ a * d * A) =
      P * (9 * s.budget) * (r * B) := by
    have h := w.balance
    rw [← Finset.mul_prod_erase w.support (fun q : ℕ => q + 1) member,
      ← Finset.mul_prod_erase w.support (fun q : ℕ => q) member, form, two] at h
    exact h
  have positive : 0 < 2 ^ a * d * B := by positivity
  have prod : (P * B) * (2 ^ (s.exponent + a) * d) <
      (P * B) * (9 * s.budget * r) := by
    calc
      (P * B) * (2 ^ (s.exponent + a) * d) =
          (P * 2 ^ s.exponent) * (2 ^ a * d * B) := by rw [pow_add]; ring
      _ < (P * 2 ^ s.exponent + 1) * (2 ^ a * d * B) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
      _ ≤ (P * 2 ^ s.exponent + 1) * (2 ^ a * d * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ BA)
      _ = (P * B) * (9 * s.budget * r) := by rw [balance]; ring
  exact Nat.lt_of_mul_lt_mul_left prod

/-- Every semantic counterexample follows an accepted branch. The Boolean
    procedure is allowed to retain composite or otherwise spurious choices. -/
theorem children_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (cs : List State)
    (accepted : children composite s = some cs) (counterexample : Counterexample s) :
    ∃ t ∈ cs, Counterexample t := by
  obtain ⟨w⟩ := counterexample
  have gate := children_gate composite s cs accepted
  have gateFacts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have nonempty : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let r := w.support.min' nonempty
  have member : r ∈ w.support := w.support.min'_mem nonempty
  have minimum : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
  have upper := w.minimum_le_cutoff r minimum gateFacts.1
  have small : r < huge := upper.trans_lt gateFacts.2.2.1
  have distinct : w.reserved ≠ r := by have := w.reserved_large; omega
  obtain ⟨a, d, apos, dpos, _dodd, form, divides⟩ :=
    FleetMinimumTerminal.minimum_dyadic_extraction w.p s.exponent s.budget w.support
      r w.reserved w.primes_three member minimum w.reserved_mem distinct
      w.seed_three w.reserve_three w.balance
  have enumerated : d ∈ divisorList s.tokens :=
    divisorList_complete s.tokens w.token_primes divides
  have powbound : 2 ^ a < 2 ^ exponentLimit := by
    have lower : 2 ^ a ≤ 2 ^ a * d := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt dpos)
    rw [← form] at lower
    exact lower.trans_lt ((Nat.succ_le_succ upper).trans_lt gateFacts.2.1)
  have amax : a < exponentLimit := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powbound
  let c : Choice := ⟨d, a⟩
  have value : c.value = r := by dsimp [c, Choice.value]; rw [Nat.mul_comm d]; omega
  have raw : c ∈ rawChoices s := rawChoices_complete s d a enumerated apos (by omega)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
      (by simpa only [← value, c, Choice.value] using upper)
  have live : composite r = false := composite_false_of_prime composite sound r
    (w.support_primes r member).1
  have abundant := w.choice_abundance r a d member dpos form
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, live, abundant⟩
  have valid := choice_valid_facts s c (choice_valid_of_children composite s cs accepted c raw active)
  have next := w.erase r a d (c.rest s) member small form dpos valid.2.2.1.symm
    valid.2.2.2.2 valid.2.2.2.1
    (fun q hq => by
      obtain ⟨ne, hq⟩ := Finset.mem_erase.mp hq
      have lower := minimum q hq
      omega)
  refine ⟨c.child s, choice_child_mem composite s cs accepted c raw active, ?_⟩
  have same : c.child s = ⟨r :: c.rest s, s.exponent + a, r + 1⟩ := by
    simp only [Choice.child, value, c]
  rw [same]
  exact ⟨next⟩

end FleetCertificate

end

section

namespace W20CompositeOracle

def properFactor (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

theorem properFactor_sound {n d : ℕ} (h : properFactor n d = true) : ¬ n.Prime := by
  have hd : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true h
  intro hp
  have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2.2
  rcases hp.eq_one_or_self_of_dvd d hdiv with he | he <;> omega

end W20CompositeOracle

end

section

namespace FleetCertificate

def refinedCharge (composite : ℕ → Bool) (r : ℕ) : ℚ :=
  (((r : ℚ) + 1) / r) *
    (((parentFloor composite r : ℚ) + 1) / ((parentFloor composite r : ℚ) - 1))

abbrev charge (composite : ℕ → Bool) (r : ℕ) : ℚ := refinedCharge composite r

theorem parentFloor_growth (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    2 * r ≤ parentFloor composite r + 1 := by
  have index := parentIndex_ge composite r
  have bound : 2 * r ≤ 2 * parentIndex composite r * r := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 index)
  have positive : 1 ≤ 2 * parentIndex composite r * r := by omega
  simpa only [parentFloor, Nat.sub_add_cancel positive] using bound

theorem parentFloor_one_lt (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 < parentFloor composite r := by
  have := parentFloor_growth composite r hr
  omega

theorem parentFloor_first (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (r i : ℕ) (rp : r.Prime) (ip : i.Prime) (r3 : 3 < r) (i3 : 3 < i)
    (edge : r ∣ i + 1) : parentFloor composite r ≤ i := by
  have index := parentIndex_ge composite r
  have K2 : 2 ≤ 2 * parentIndex composite r := by omega
  have excluded : ∀ k : ℕ, 2 ≤ k → k < 2 * parentIndex composite r →
      Even k → ¬ (k * r - 1).Prime := by
    intro k hk before even
    obtain ⟨j, hj⟩ := even
    have form : k = 2 * j := by omega
    have positive : 1 ≤ j := by omega
    have smaller : j < parentIndex composite r := by omega
    simpa only [form] using
      parentIndex_excludes composite sound r j positive smaller
  have bound := FleetSuccessorCertificates.parent_lower r
    (2 * parentIndex composite r) rp r3 K2 excluded i ip i3 edge
  dsimp [parentFloor]
  omega

theorem refinedCharge_le_coarse (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    refinedCharge composite r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  exact FleetRefinedForest.refined_charge_le r (parentFloor composite r) hr
    (parentFloor_growth composite r hr)

theorem euler_le_refinedCharge (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    ((r : ℚ) + 1) / r ≤ refinedCharge composite r := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gg : (1 : ℚ) < parentFloor composite r := by
    exact_mod_cast parentFloor_one_lt composite r hr
  have one : (1 : ℚ) ≤ ((parentFloor composite r : ℚ) + 1) /
      ((parentFloor composite r : ℚ) - 1) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have unonneg : (0 : ℚ) ≤ ((r : ℚ) + 1) / r := by positivity
  calc
    ((r : ℚ) + 1) / r = (((r : ℚ) + 1) / r) * 1 := by ring
    _ ≤ refinedCharge composite r := mul_le_mul_of_nonneg_left one unonneg

theorem refinedCharge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ refinedCharge composite r := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have first : (1 : ℚ) ≤ ((r : ℚ) + 1) / r :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact first.trans (euler_le_refinedCharge composite r hr)

theorem refinedCharge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ refinedCharge composite r := zero_le_one.trans (refinedCharge_one_le composite r hr)


theorem charge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ charge composite r := refinedCharge_one_le composite r hr

theorem charge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ charge composite r := refinedCharge_nonneg composite r hr

theorem chargeCheck_bound {composite : ℕ → Bool} {r C : ℕ}
    (h : chargeCheck composite r C = true) :
    refinedCharge composite r ≤ (C : ℚ) / scale := by
  have checked : 1 < r ∧ 0 < chargeDen composite r ∧
      scale * chargeNum composite r ≤ C * chargeDen composite r := of_decide_eq_true h
  have g1 : 1 ≤ parentFloor composite r :=
    (parentFloor_one_lt composite r checked.1).le
  have denpos : (0 : ℚ) < chargeDen composite r := by exact_mod_cast checked.2.1
  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have identity : refinedCharge composite r =
      (chargeNum composite r : ℚ) / (chargeDen composite r : ℚ) := by
    rw [refinedCharge, div_mul_div_comm]
    simp only [chargeNum, chargeDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub g1]
  rw [identity]
  apply (div_le_div_iff₀ denpos scale_pos).mpr
  have numeric : (scale : ℚ) * (chargeNum composite r : ℚ) ≤
      (C : ℚ) * (chargeDen composite r : ℚ) := by exact_mod_cast checked.2.2
  simpa only [mul_comm] using numeric

theorem dyadicFloor_succ (composite : ℕ → Bool) (d N : ℕ) (hd : 0 < d) :
    dyadicFloor composite d N + 1 = 2 ^ dyadicIndex composite d N * d := by
  have positive : 0 < d * 2 ^ dyadicIndex composite d N :=
    Nat.mul_pos hd (pow_pos (by decide) _)
  have one : 1 ≤ d * 2 ^ dyadicIndex composite d N := by omega
  rw [dyadicFloor, Nat.sub_add_cancel one, Nat.mul_comm]

theorem oddCost_succ (r : ℕ) :
    r + 1 = 2 ^ (r + 1).factorization 2 * FleetOddTerminalCost.oddCost r := by
  exact (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm

theorem oddCost_exponent_pos (r : ℕ) (rp : r.Prime) (r3 : 3 < r) :
    1 ≤ (r + 1).factorization 2 := by
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have divisor : 2 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have positive : 0 < (r + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) divisor
  exact Nat.succ_le_of_lt positive

/-- A later dyadic successor has coarse charge at most the first candidate's
Euler factor, so no monotonicity of the refined charge is assumed. -/
theorem refinedCharge_le_dyadic_price (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (r N d C : ℕ) (prime : r.Prime) (large : 3 < r) (lower : N ≤ r)
    (cost : d = FleetOddTerminalCost.oddCost r)
    (checked : chargeCheck composite (dyadicFloor composite d N) C = true) :
    refinedCharge composite r ≤ (C : ℚ) / scale := by
  subst d
  let d := FleetOddTerminalCost.oddCost r
  let a := (r + 1).factorization 2
  let r0 := dyadicFloor composite d N
  have dpos : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have apos : 1 ≤ a := oddCost_exponent_pos r prime large
  have form : r + 1 = 2 ^ a * d := oddCost_succ r
  have candidate : d * 2 ^ a - 1 = r := by
    rw [Nat.mul_comm, ← form]
    omega
  have floor_le : r0 ≤ r := by
    have bound := dyadicFloor_le composite sound d N a apos
      (by simpa only [candidate] using lower) (by simpa only [candidate] using prime)
    simpa only [candidate] using bound
  have checks : 1 < r0 ∧ 0 < chargeDen composite r0 ∧
      scale * chargeNum composite r0 ≤ C * chargeDen composite r0 :=
    of_decide_eq_true checked
  have priced : refinedCharge composite r0 ≤ (C : ℚ) / scale := chargeCheck_bound checked
  rcases lt_or_eq_of_le floor_le with later | same
  · have form0 : r0 + 1 = 2 ^ dyadicIndex composite d N * d :=
      dyadicFloor_succ composite d N dpos
    have gap := FleetOddTerminalCost.dyadic_spacing r0 r
      (dyadicIndex composite d N) a d later form0 form
    have gapQ : 2 * (r0 : ℚ) + 1 ≤ r := by exact_mod_cast gap
    have rr : (1 : ℚ) < r := by exact_mod_cast (show 1 < r by omega)
    have r0r : (1 : ℚ) < r0 := by exact_mod_cast checks.1
    have later_bound : ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤
        ((r0 : ℚ) + 1) / r0 := by
      apply (div_le_div_iff₀ (by linarith only [rr])
        (by linarith only [r0r])).mpr
      nlinarith only [gapQ]
    exact (refinedCharge_le_coarse composite r (by omega)).trans
      (later_bound.trans ((euler_le_refinedCharge composite r0 checks.1).trans priced))
  · simpa only [same] using priced

end FleetCertificate

end

section

open scoped BigOperators

namespace FleetCertificate

def smallPureList (N : ℕ) : List ℕ :=
  smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))

theorem smallPureExponent_two_le (a : ℕ) (ha : a ∈ smallPureExponents) : 2 ≤ a := by
  simp [smallPureExponents] at ha
  omega


theorem mersenne_one_lt (a : ℕ) (ha : 2 ≤ a) : 1 < 2 ^ a - 1 := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  norm_num at bound
  omega


theorem pure_price_bound (composite : ℕ → Bool) (N a : ℕ)
    (prices : purePriceChecks composite N = true)
    (ha : a ∈ smallPureExponents) (large : N ≤ 2 ^ a - 1) :
    refinedCharge composite (2 ^ a - 1) ≤
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale := by
  apply chargeCheck_bound
  have entry := all_true_of_mem _ _ prices ha
  simpa [large] using entry


theorem roundedPureFinite_filter (composite : ℕ → Bool) (N : ℕ) :
    roundedPureFinite composite N =
      (smallPureList N).foldl (fun B a =>
        ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale := rfl


theorem pure_finite_list_bound (composite : ℕ → Bool) (N : ℕ) :
    ((smallPureList N).map (fun a =>
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale)).prod ≤
      (roundedPureFinite composite N : ℚ) / scale := by
  have positive : 0 < scale := by norm_num [scale]
  have rounded := FleetRoundedProduct.rounded_product_bound scale
    (fun n => ceilDiv n scale) (fun a => roundedCharge composite (2 ^ a - 1))
    positive (fun n => ceilDiv_cover n scale positive) (smallPureList N)
  rw [← roundedPureFinite_filter] at rounded
  exact rounded


theorem pure_tail_rounding :
    (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) ≤ (roundedPureTail : ℚ) / scale := by
  decide +kernel


/-- Every finite collection of pure terminal costs is bounded by the computed
    rounded Mersenne factor. The finite scan only excludes composites with a
    sound oracle; the infinite tail deliberately allows every exponent ≥61. -/
theorem pure_refined_product_bound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (E : Finset ℕ) (N : ℕ)
    (primes : ∀ r ∈ E, r.Prime) (large : ∀ r ∈ E, 3 < r)
    (lower : ∀ r ∈ E, N ≤ r)
    (powers : ∀ r ∈ E, ∃ a : ℕ, r + 1 = 2 ^ a)
    (small : smallPureCheck composite = true)
    (prices : purePriceChecks composite N = true) :
    (∏ r ∈ E, refinedCharge composite r) ≤ (roundedPure composite N : ℚ) / scale := by
  classical
  choose! exponent representation using powers
  let F := E.filter (fun r => exponent r < 61)
  let T := E.filter (fun r => 61 ≤ exponent r)
  let xs := smallPureList N
  let C := fun a : ℕ => roundedCharge composite (2 ^ a - 1)
  let A := F.image exponent

  have repr {r : ℕ} (hr : r ∈ E) : r = 2 ^ exponent r - 1 := by
    have eq := representation r hr
    omega

  have exponent_two {r : ℕ} (hr : r ∈ E) : 2 ≤ exponent r := by
    have rr := large r hr
    have form := representation r hr
    by_contra bad
    have cases : exponent r = 0 ∨ exponent r = 1 := by omega
    rcases cases with h | h <;> rw [h] at form <;> norm_num at form <;> omega

  have selected {r : ℕ} (hr : r ∈ F) : exponent r ∈ xs := by
    obtain ⟨hrE, short⟩ := Finset.mem_filter.mp hr
    have listed : exponent r ∈ smallPureExponents := by
      by_contra omitted
      have composite := smallPureCheck_sound composite sound small (exponent r)
        (exponent_two hrE) short omitted
      exact composite ((repr hrE) ▸ primes r hrE)
    apply List.mem_filter.mpr
    refine ⟨listed, ?_⟩
    exact decide_eq_true (by simpa only [← repr hrE] using lower r hrE)

  have injective : Set.InjOn exponent (F : Set ℕ) := by
    intro a ha b hb same
    have fa := representation a (Finset.mem_filter.mp ha).1
    have fb := representation b (Finset.mem_filter.mp hb).1
    rw [same] at fa
    omega

  have subset : A ⊆ xs.toFinset := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (selected hr)

  have one : ∀ a ∈ xs.toFinset, (1 : ℚ) ≤ (C a : ℚ) / scale := by
    intro a ha
    have member : a ∈ xs := List.mem_toFinset.mp ha
    obtain ⟨listed, in_range⟩ := List.mem_filter.mp member
    have in_range' : N ≤ 2 ^ a - 1 := of_decide_eq_true in_range
    exact (refinedCharge_one_le composite (2 ^ a - 1)
      (mersenne_one_lt a (smallPureExponent_two_le a listed))).trans
        (pure_price_bound composite N a prices listed in_range')

  have nodup : xs.Nodup := by
    exact (by decide : smallPureExponents.Nodup).filter _

  have finite_bound : (∏ r ∈ F, refinedCharge composite r) ≤
      (roundedPureFinite composite N : ℚ) / scale := by
    calc
      (∏ r ∈ F, refinedCharge composite r) ≤
          ∏ r ∈ F, (C (exponent r) : ℚ) / scale := by
        apply Finset.prod_le_prod
        · intro r hr
          exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
        · intro r hr
          have hrE := (Finset.mem_filter.mp hr).1
          obtain ⟨listed, in_range⟩ := List.mem_filter.mp (selected hr)
          have bound := pure_price_bound composite N (exponent r) prices listed
            (of_decide_eq_true in_range)
          calc
            refinedCharge composite r = refinedCharge composite (2 ^ exponent r - 1) :=
              congrArg (refinedCharge composite) (repr hrE)
            _ ≤ (C (exponent r) : ℚ) / scale := bound
      _ = ∏ a ∈ A, (C a : ℚ) / scale := by
        dsimp [A]
        rw [Finset.prod_image injective]
      _ ≤ ∏ a ∈ xs.toFinset, (C a : ℚ) / scale :=
        FleetRoundedProduct.subset_product_le A xs.toFinset scale C subset one
      _ = (xs.map (fun a => (C a : ℚ) / scale)).prod := List.prod_toFinset _ nodup
      _ ≤ (roundedPureFinite composite N : ℚ) / scale := pure_finite_list_bound composite N

  have tail_powers : ∀ r ∈ T, ∃ a : ℕ, 61 ≤ a ∧ r + 1 = 2 ^ a := by
    intro r hr
    obtain ⟨hrE, long⟩ := Finset.mem_filter.mp hr
    exact ⟨exponent r, long, representation r hrE⟩

  have tail_bound : (∏ r ∈ T, refinedCharge composite r) ≤ (roundedPureTail : ℚ) / scale := by
    calc
      (∏ r ∈ T, refinedCharge composite r) ≤
          ∏ r ∈ T, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
        apply Finset.prod_le_prod
        · intro r hr
          exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
        · intro r hr
          exact refinedCharge_le_coarse composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
      _ ≤ (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) :=
        FleetPureTerminalTail.pure_charge_tail T 61 (by decide) tail_powers
      _ ≤ (roundedPureTail : ℚ) / scale := pure_tail_rounding

  have disjoint : Disjoint F T := by
    apply Finset.disjoint_left.mpr
    intro r hf ht
    have short := (Finset.mem_filter.mp hf).2
    have long := (Finset.mem_filter.mp ht).2
    omega
  have cover : F ∪ T = E := by
    ext r
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hf | ht
      · exact (Finset.mem_filter.mp hf).1
      · exact (Finset.mem_filter.mp ht).1
    · intro hr
      by_cases short : exponent r < 61
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, short⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, Nat.le_of_not_gt short⟩)
  have tail_nonnegative : 0 ≤ ∏ r ∈ T, refinedCharge composite r := by
    apply Finset.prod_nonneg
    intro r hr
    exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
  have positive : 0 < scale := by norm_num [scale]
  calc
    (∏ r ∈ E, refinedCharge composite r) =
        (∏ r ∈ F, refinedCharge composite r) * (∏ r ∈ T, refinedCharge composite r) := by
      rw [← cover, Finset.prod_union disjoint]
    _ ≤ ((roundedPureFinite composite N : ℚ) / scale) * ((roundedPureTail : ℚ) / scale) :=
      mul_le_mul finite_bound tail_bound tail_nonnegative (by positivity)
    _ ≤ (roundedPure composite N : ℚ) / scale :=
      FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) positive
        (fun n => ceilDiv_cover n scale positive) (roundedPureFinite composite N) roundedPureTail


end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem Witness.refined_forest {s : State} (w : Witness s) (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, refinedCharge composite r := by
  apply FleetRefinedForest.refined_leaf_product w.support (terminalSet w.support)
    (terminalSet_subset w.support)
    (fun r hr => by have := (w.primes_three r hr).2; omega)
    (terminalSet_child w.support) w.unique_parent (parentFloor composite)
  · intro r hr
    apply parentFloor_growth
    have := (w.primes_three r hr).2
    omega
  · intro r hr i hi edge
    exact parentFloor_first composite sound r i (w.primes_three r hr).1
      (w.primes_three i hi).1 (w.primes_three r hr).2 (w.primes_three i hi).2 edge

theorem Witness.need_lt_refined_terminals {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime) :
    s.need < ∏ r ∈ w.terminals, refinedCharge composite r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have zcap : refinedCharge composite w.reserved ≤ seedCap :=
    (refinedCharge_le_coarse composite w.reserved zlarge).trans
      (FleetReservedTerminalBudget.charge_antitone
        (by have := huge_large; omega) w.reserved_large)
  have erased := FleetRefinedForest.weighted_erase_cap (terminalSet w.support)
    w.reserved (refinedCharge composite) seedCap
    (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega)) seedCap_one_le zcap
  have bounded := (w.refined_forest composite sound).trans erased
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

end FleetCertificate

end

section

namespace FleetCertificate

def linearMinimum : List ℕ → ℕ
  | [] => 1
  | q :: qs => qs.foldl min q

def linearLower (N m q : ℕ) : ℕ := max N (2 * q * m - 1)

def linearIncrement (composite : ℕ → Bool) (N m q : ℕ) : ℕ :=
  max (roundedCharge composite (dyadicFloor composite q N) - scale)
    (ceilDiv scale (linearLower N m q - 1))

def linearChecks (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ) : Bool :=
  s.tokens.all (fun q => decide (m ≤ q) &&
    chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) &&
    decide (scale ≤ W q * (linearLower s.lower m q - 1)))

theorem linearChecks_sound (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true) (q : ℕ) (hq : q ∈ s.tokens) :
    m ≤ q ∧ chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      scale ≤ W q * (linearLower s.lower m q - 1) := by
  have entry := all_true_of_mem _ _ checks hq
  have row : decide (m ≤ q) = true ∧
      chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      decide (scale ≤ W q * (linearLower s.lower m q - 1)) = true := by
    simpa only [Bool.and_eq_true, and_assoc] using entry
  exact ⟨of_decide_eq_true row.1, row.2.1, of_decide_eq_true row.2.2⟩


def linearRounded (ps : List ℕ) (W : ℕ → ℕ) : ℕ :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale


end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

def linearWeight (W : ℕ → ℕ) (q : ℕ) : ℚ :=
  ((scale + W q : ℕ) : ℚ) / scale

theorem linearWeight_eq (W : ℕ → ℕ) (q : ℕ) :
    linearWeight W q = 1 + (W q : ℚ) / scale := by
  have nz : (scale : ℚ) ≠ 0 := by exact_mod_cast scale_positive.ne'
  simp only [linearWeight, Nat.cast_add, add_div, div_self nz]

theorem linearWeight_one_le (W : ℕ → ℕ) (q : ℕ) : 1 ≤ linearWeight W q := by
  rw [linearWeight_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem linearRounded_bound (ps : List ℕ) (W : ℕ → ℕ) :
    (ps.map (linearWeight W)).prod ≤ (linearRounded ps W : ℚ) / scale :=
  FleetRoundedProduct.rounded_product_bound scale (fun n => ceilDiv n scale)
    (fun q => scale + W q) scale_positive (fun n => ceilDiv_cover n scale scale_positive) ps

theorem linear_reciprocal_bound (W r L : ℕ) (rlarge : 1 < r) (Le : L ≤ r)
    (cert : scale ≤ W * (L - 1)) :
    (1 : ℚ) / ((r : ℚ) - 1) ≤ (W : ℚ) / scale := by
  have rgt : (1 : ℚ) < r := by exact_mod_cast rlarge
  have den : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr rgt
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have mono : L - 1 ≤ r - 1 := Nat.sub_le_sub_right Le 1
  have bound := cert.trans (Nat.mul_le_mul_left W mono)
  have casted : (scale : ℚ) ≤ (W : ℚ) * ((r - 1 : ℕ) : ℚ) := by exact_mod_cast bound
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at casted
  exact (div_le_div_iff₀ den hs).mpr (by simpa only [one_mul] using casted)

private theorem add_two_increments (h a b z : ℚ) (ha : h ≤ a) (hb : h ≤ b)
    (hz : 0 ≤ z) : 1 + (h + h) ≤ 1 + (a + (b + z)) := by
  linarith only [ha, hb, hz]

theorem linear_two_factors_pay (W : ℕ → ℕ) (q t : ℕ) (rest : List ℕ) (r : ℕ)
    (rlarge : 1 < r)
    (hq : (1 : ℚ) / ((r : ℚ) - 1) ≤ (W q : ℚ) / scale)
    (ht : (1 : ℚ) / ((r : ℚ) - 1) ≤ (W t : ℚ) / scale) :
    ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤
      ((q :: t :: rest).map (linearWeight W)).prod := by
  let x := fun p : ℕ => (W p : ℚ) / scale
  have hx : ∀ p, 0 ≤ x p := fun _ => by dsimp [x]; positivity
  have rgt : (1 : ℚ) < r := by exact_mod_cast rlarge
  have den : (r : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr rgt)
  have form : ((r : ℚ) + 1) / ((r : ℚ) - 1) =
      1 + (1 / ((r : ℚ) - 1) + 1 / ((r : ℚ) - 1)) := by
    field_simp [den]; ring
  have extra := FleetSeparableTokenBound.list_sum_nonneg x hx rest
  have add : 1 + (1 / ((r : ℚ) - 1) + 1 / ((r : ℚ) - 1)) ≤
      1 + (((q :: t :: rest).map x).sum) := by
    simp only [List.map_cons, List.sum_cons]
    exact add_two_increments (1 / ((r : ℚ) - 1)) (x q) (x t)
      (rest.map x).sum hq ht extra
  have weigh : (fun p => 1 + x p) = linearWeight W :=
    funext (fun p => (linearWeight_eq W p).symm)
  rw [form]
  exact add.trans (by
    have paid := FleetSeparableTokenBound.one_add_sum_le_prod x hx (q :: t :: rest)
    rw [weigh] at paid
    exact paid)

theorem linear_cost_covered (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (psprime : ∀ q ∈ s.tokens, q.Prime) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true)
    (r : ℕ) (rp : r.Prime) (rlarge : 3 < r) (lower : s.lower ≤ r)
    (big : 1 < FleetOddTerminalCost.oddCost r)
    (budget : FleetOddTerminalCost.oddCost r ∣ s.budget) :
    refinedCharge composite r ≤ FleetSeparableTokenBound.primeWeight (linearWeight W)
      (FleetOddTerminalCost.oddCost r) := by
  let d := FleetOddTerminalCost.oddCost r
  have dpos : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have dprod : d.primeFactorsList.prod = d := Nat.prod_primeFactorsList dpos.ne'
  have tokenpos := FleetSeparableTokenBound.prime_tokens_prod_pos s.tokens psprime
  have sub := Nat.primeFactorsList_sublist_of_dvd budget tokenpos.ne'
  have perm := Nat.primeFactorsList_unique (n := s.budget) (l := s.tokens) rfl psprime
  have member : ∀ q ∈ d.primeFactorsList, q ∈ s.tokens := by
    intro q hq
    exact perm.mem_iff.mpr (sub.subset hq)
  have twice : 2 * d ≤ r + 1 := by
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) (oddCost_exponent_pos r rp rlarge)
    have prod := Nat.mul_le_mul_right d power
    calc
      2 * d ≤ 2 ^ (r+1).factorization 2 * d := by simpa only [pow_one] using prod
      _ = r+1 := (oddCost_succ r).symm
  change refinedCharge composite r ≤ (d.primeFactorsList.map (linearWeight W)).prod
  cases factors : d.primeFactorsList with
  | nil =>
    have impossible : 1 = d := by simpa only [factors, List.prod_nil] using dprod
    exact False.elim (by change 1 < d at big; omega)
  | cons q qs =>
    have hq : q ∈ s.tokens := member q (by rw [factors]; exact List.mem_cons_self)
    have rowq := linearChecks_sound composite s m W checks q hq
    cases qs with
    | nil =>
      have eq : q = d := by simpa only [factors, List.prod_cons, List.prod_nil, mul_one] using dprod
      have priced := refinedCharge_le_dyadic_price composite sound r s.lower q (scale + W q)
        rp rlarge lower eq rowq.2.1
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        linearWeight] using priced
    | cons t rest =>
      have ht : t ∈ s.tokens := member t (by rw [factors]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have rowt := linearChecks_sound composite s m W checks t ht
      have restprime : ∀ a ∈ rest, a.Prime := by
        intro a ha
        apply psprime a
        exact member a (by rw [factors]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
      have restpos := FleetSeparableTokenBound.prime_tokens_prod_pos rest restprime
      have eq : q * (t * rest.prod) = d := by
        simpa only [factors, List.prod_cons] using dprod
      have qt : q * t ≤ d := by
        calc
          q * t = (q * t) * 1 := (mul_one _).symm
          _ ≤ (q * t) * rest.prod := Nat.mul_le_mul_left _ restpos
          _ = d := by simpa only [mul_assoc] using eq
      have qm : q * m ≤ d := (Nat.mul_le_mul_left q rowt.1).trans qt
      have tm : t * m ≤ d := (Nat.mul_le_mul_left t rowq.1).trans (by simpa only [mul_comm t q] using qt)
      have threshold (u : ℕ) (hu : u * m ≤ d) : linearLower s.lower m u ≤ r := by
        have dbl := (Nat.mul_le_mul_left 2 hu).trans twice
        have h : 2 * u * m - 1 ≤ r := by rw [mul_assoc]; omega
        exact max_le lower h
      have hqpay := linear_reciprocal_bound (W q) r (linearLower s.lower m q)
        (by omega) (threshold q qm) rowq.2.2
      have htpay := linear_reciprocal_bound (W t) r (linearLower s.lower m t)
        (by omega) (threshold t tm) rowt.2.2
      exact (refinedCharge_le_coarse composite r (by omega)).trans
        (linear_two_factors_pay W q t rest r (by omega) hqpay htpay)

theorem Witness.nonpure_linear_bound {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (m : ℕ) (W : ℕ → ℕ) (checks : linearChecks composite s m W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (linearRounded s.tokens W : ℚ) / scale := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r :=
    fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (linearWeight W) (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    have h := w.terminals_subset (sub hr)
    exact linear_cost_covered composite sound s w.token_primes m W checks r
      (w.primes_three r h).1 (w.primes_three r h).2 (w.support_primes r h).2 (large r hr)
      ((Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (linearWeight W) (linearWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) covered budget
  exact paid.trans (linearRounded_bound s.tokens W)

theorem Witness.false_of_nonpure_cap {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (nonpure : ℕ)
    (covered : (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (nonpure : ℚ) / scale)
    (small : smallPureCheck composite = true)
    (prices : purePriceChecks composite s.lower = true)
    (numeric : ceilDiv (nonpure * roundedPure composite s.lower) scale * s.needDen <
      scale * s.needNum) : False := by
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  let pure := roundedPure composite s.lower
  let combined := ceilDiv (nonpure * pure) scale
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have qcap : (∏ r ∈ Q, refinedCharge composite r) ≤ (nonpure : ℚ) / scale := by
    rw [Qeq]
    exact covered
  have pcap : (∏ r ∈ P, refinedCharge composite r) ≤ (pure : ℚ) / scale :=
    pure_refined_product_bound composite sound P s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small prices
  have bounded : (∏ r ∈ w.terminals, refinedCharge composite r) ≤
      (combined : ℚ) / scale := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ Q, refinedCharge composite r) * (∏ r ∈ P, refinedCharge composite r) :=
        (Finset.prod_sdiff sub).symm
      _ ≤ ((nonpure : ℚ) / scale) * ((pure : ℚ) / scale) := by
        apply mul_le_mul qcap pcap
        · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega))
        · positivity
      _ ≤ (combined : ℚ) / scale :=
        FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) scale_positive
          (fun n => ceilDiv_cover n scale scale_positive) nonpure pure
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have crossed : (combined : ℚ) * s.needDen < (scale : ℚ) * s.needNum := by
    exact_mod_cast numeric
  have final : (combined : ℚ) / scale < s.need := by
    change (combined : ℚ) / scale < (s.needNum : ℚ) / s.needDen
    exact (div_lt_div_iff₀ hs hd).mpr (by simpa only [mul_comm] using crossed)
  exact (not_lt_of_ge bounded) ((w.need_lt_refined_terminals composite sound).trans' final)


end FleetCertificate

end

section

namespace FleetCertificate

def checkPlan {α : Type*} (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α)) : List ℕ → List α → Bool
  | [], pending => pending.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: pending =>
      if firstLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | 1 :: code, s :: pending =>
      if secondLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | (k + 2) :: code, s :: pending =>
      match children s with
      | none => false
      | some cs => if cs.length = k then
          checkPlan firstLeaf secondLeaf children code (cs ++ pending) else false

/-- A successful finite plan excludes every semantic counterexample on its
    initial stack. In particular, a plan cannot silently drop a child, and an
    empty child list is accepted only through successful child computation. -/
theorem checkPlan_sound {α : Type*} (Bad : α → Prop) (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α))
    (first_sound : ∀ s, firstLeaf s = true → ¬ Bad s)
    (second_sound : ∀ s, secondLeaf s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s → ∃ t ∈ cs, Bad t) :
    ∀ code pending, checkPlan firstLeaf secondLeaf children code pending = true →
      ∀ s ∈ pending, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending => simp [checkPlan] at accepted
  | cons op code ih =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending =>
      cases op with
      | zero =>
        by_cases hit : firstLeaf s = true
        · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
            simpa [checkPlan, hit] using accepted
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact first_sound _ hit
          · exact ih pending rest t ht
        · simp [checkPlan, hit] at accepted
      | succ op =>
        cases op with
        | zero =>
          by_cases hit : secondLeaf s = true
          · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
              simpa [checkPlan, hit] using accepted
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact second_sound _ hit
            · exact ih pending rest t ht
          · simp [checkPlan, hit] at accepted
        | succ k =>
          cases child : children s with
          | none => simp [checkPlan, child] at accepted
          | some cs =>
            by_cases arity : cs.length = k
            · have rest : checkPlan firstLeaf secondLeaf children code (cs ++ pending) = true := by
                simpa [checkPlan, child, arity] using accepted
              have closed := ih (cs ++ pending) rest
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · intro bad
                obtain ⟨u, hu, next⟩ := step_sound _ cs child bad
                exact closed u (List.mem_append.mpr (Or.inl hu)) next
              · exact closed t (List.mem_append.mpr (Or.inr ht))
            · simp [checkPlan, child, arity] at accepted


end FleetCertificate

end

section

namespace FleetCertificate

def leafOKLinearDirect (composite : ℕ → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let nonpure := linearRounded s.tokens (linearIncrement composite s.lower m)
  let combined := ceilDiv (nonpure * roundedPure composite s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

end FleetCertificate

end

section

namespace FleetCertificate

theorem linear_all_intro {α : Type*} (p : α → Bool) (xs : List α)
    (h : ∀ a ∈ xs, p a = true) : xs.all p = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.all_cons, head, tail]; rfl

theorem fold_min_le_head (xs : List ℕ) (b : ℕ) : xs.foldl min b ≤ b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons a xs ih => exact (ih (min b a)).trans (min_le_left _ _)

theorem fold_min_le_member (xs : List ℕ) (b a : ℕ) (ha : a ∈ xs) :
    xs.foldl min b ≤ a := by
  induction xs generalizing b with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | tail
    · exact (fold_min_le_head xs _).trans (min_le_right _ _)
    · exact ih (min b x) tail

theorem linearMinimum_le (ps : List ℕ) (q : ℕ) (hq : q ∈ ps) : linearMinimum ps ≤ q := by
  cases ps with
  | nil => simp at hq
  | cons p ps =>
    rcases List.mem_cons.mp hq with rfl | tail
    · exact fold_min_le_head ps _
    · exact fold_min_le_member ps p q tail

theorem roundedCharge_checked_of_le (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (cover : roundedCharge composite r ≤ C) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have hi := ceilDiv_cover (scale * chargeNum composite r) (chargeDen composite r) den
  apply decide_eq_true
  exact ⟨large, den, hi.trans (Nat.mul_le_mul_right _ cover)⟩

theorem dyadicFloor_one_lt_of_token (composite : ℕ → Bool) (q N : ℕ) (prime : q.Prime) :
    1 < dyadicFloor composite q N := by
  have exponent : 1 ≤ dyadicIndex composite q N := scan_ge _ 100 1
  have power : 2 ≤ 2 ^ dyadicIndex composite q N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) exponent
  have product : 4 ≤ q * 2 ^ dyadicIndex composite q N :=
    Nat.mul_le_mul prime.two_le power
  change 1 < q * 2 ^ dyadicIndex composite q N - 1
  omega

theorem linearChecks_by_construction (composite : ℕ → Bool) (s : State)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks composite s (linearMinimum s.tokens)
      (linearIncrement composite s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := linearIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  have minimum := linearMinimum_le s.tokens q hq
  let first := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have base : s.lower ≤ L := le_max_left _ _
  have den : 0 < L-1 := by omega
  have pad : roundedCharge composite first - scale ≤ W q := le_max_left _ _
  have price : roundedCharge composite first ≤ scale + W q := by omega
  have first_check := roundedCharge_checked_of_le composite first (scale + W q)
    (dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)) price
  have half : ceilDiv scale (L-1) ≤ W q := le_max_right _ _
  have cover := (ceilDiv_cover scale (L-1) den).trans (Nat.mul_le_mul_right (L-1) half)
  have h : (decide (m ≤ q) && chargeCheck composite first (scale + W q) &&
      decide (scale ≤ W q * (L-1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true minimum, first_check⟩, decide_eq_true cover⟩
  exact h

theorem purePriceChecks_by_construction (composite : ℕ → Bool) (N : ℕ) :
    purePriceChecks composite N = true := by
  apply linear_all_intro
  intro a ha
  by_cases included : N ≤ 2 ^ a - 1
  · simp only [if_pos included]
    exact roundedCharge_checked_of_le composite _ _
      (mersenne_one_lt a (smallPureExponent_two_le a ha)) le_rfl
  · simp only [if_neg included]

theorem leafOKLinearDirect_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (s : State)
    (accepted : leafOKLinearDirect composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let m := linearMinimum s.tokens
  let W := linearIncrement composite s.lower m
  let nonpure := linearRounded s.tokens W
  exact w.false_of_nonpure_cap composite sound nonpure
    (w.nonpure_linear_bound composite sound m W
      (linearChecks_by_construction composite s w.token_primes w.lower_large))
    small (purePriceChecks_by_construction composite s.lower) (of_decide_eq_true accepted)

end FleetCertificate

end

section

namespace W20ShortFactorDispatch
private def seedAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<38 then (if k<19 then (if k<9 then (if k<4 then (if k<2 then (if k<1 then ((0x1e0e162c00000400010527080215ce0100010503040102153f070007081007000c021806010b0f080806000b03240001002b3b020415011a0303050a001009 : ℕ) >>> (8*j)) % 256 else ((0x60106a000a0e00c0006800fc0004800061403004340c6500c0010000405e020700efe000002406000b81004000001c08020d8c04207000181c14000541a270300404182c80c1000 : ℕ) >>> (9*j)) % 512) else (if k<3 then ((0x20d8207b038040a00091d8323b5300400020e0202e030580002000181002051a8383808010301804030347c070280430020909a2a0900004000000024021908814000d090041a40 : ℕ) >>> (9*j)) % 512 else ((0x124c10b44144062204c022030218022c0810c4c00074081040050390000050604180220405204020c18126448820c00687000c3850571336 : ℕ) >>> (7*j)) % 128)) else (if k<6 then (if k<5 then ((0x3180006880001404070001c161a018249a000789ada15120a41801150082e052387804000d888180a05060161b06804000e0e80012050404c04100c000121100810000b008000006 : ℕ) >>> (9*j)) % 512 else ((0x1928220805460141c0304c260755024063f028002408008080400070001c03030000c02030440c0103008100307830002805804061a0a1740000030000a0000810080e3a03c0019 : ℕ) >>> (9*j)) % 512) else (if k<7 then ((0x29c104000029086187185044186e0619910721a00c1463182511a70023c80a12449a53010c40c1a49e830c010f002006 : ℕ) >>> (6*j)) % 64 else (if k<8 then ((0x10042860820001247460b0c6c5b920040371800081203c002101c080be6c203140420d1464084380918400600029640d82000040a4c14296 : ℕ) >>> (7*j)) % 128 else ((0xc00200004c6010a04f830a24f8514001013a0839e5a044048034101a0199010230dc6060410d040c036080888302000040800f000414493 : ℕ) >>> (7*j)) % 128)))) else (if k<14 then (if k<11 then (if k<10 then ((0x6201966a403d37e2d4b7000820218203451618004521031a640c0810a08a040279ea40018406164c0830400183029cc010040d1a0820181 : ℕ) >>> (7*j)) % 128 else ((0xe0200201008180c0b040840e0011818305d0202c92050580002090b810240b0280000000580208400083c840c0181c00093681005440500c06020a81c0000020580200020300e18 : ℕ) >>> (9*j)) % 512) else (if k<12 then ((0xe0d5000021f03001cb8b020018004781450c1815d02205011400c80000c7020800d2f420408913082a7429808d06001880a4c4831420205 : ℕ) >>> (7*j)) % 128 else (if k<13 then ((0xd0041c170483000011180008201027c062d028401e020180c00190b018000a2381c662121814040100830747f000c410000102c0a020a008001401814780e0d8084408004881a03 : ℕ) >>> (9*j)) % 512 else ((0x104060400000d03070202000299120000210500074c0d01001b00060d0e0d07080704080e2a011401120205300500070003060004100309000000010218101b : ℕ) >>> (8*j)) % 256))) else (if k<16 then (if k<15 then ((0x200012160309004032680802011486c08060082002250002c00052281402070281404070b80026031a85c40020603800150f04014090186a6802038000209008281809020106c0b : ℕ) >>> (9*j)) % 512 else ((0x40000070513150d0b08040f050134051600030d031206000b1c0330010702020d07000002040a2f0400080a00050418000804e41a0104071215010521aa0204 : ℕ) >>> (8*j)) % 256) else (if k<17 then ((0x3c3c280319810340003800ae000380c1818020280e0f0701800000402c2a00060200e080080c2600000100014028302c04108187208010182a06038001806000000427010200404 : ℕ) >>> (9*j)) % 512 else (if k<18 then ((0x10030180505c070080a00014050060000800e4802415004d9154040000200801000100cc060001b03c11000030b400004000140a0007e0040010005040270540502803034050582a024620480005c00 : ℕ) >>> (10*j)) % 1024 else ((0x7000ed626000200000503180e0100000f176c35270021070426032900030415572e1104021600250301000d04010a010e080700012b000006050d0003000034 : ℕ) >>> (8*j)) % 256))))) else (if k<28 then (if k<23 then (if k<21 then (if k<20 then ((0x7c858c00224e19100b5cabe61601d118b9016cf0473a384204d1441402001c27881d065c0010e7046916e5d3401018c2 : ℕ) >>> (6*j)) % 64 else ((0x7040b0603272a050001000601060b04c7030100050d030832041208071d0a0a1201113c2501000007060f12080f01000100121e031a02070f020d0005081b27 : ℕ) >>> (8*j)) % 256) else (if k<22 then ((0x6808002403010001e038000c230904056280789aee060b85808040104004000a808100c00004000300026800f0400c16080005c0200028140c050080438000f86c2404000183009 : ℕ) >>> (9*j)) % 512 else ((0x9d080e02058540207048000c07008181439108040c060108c0e0004064200800004027a1484072640000416630d810242b0b01806000301c000300800000201078120c020086001 : ℕ) >>> (9*j)) % 512)) else (if k<25 then (if k<24 then ((0x20380400018ac12030398818030c00806090c0d402030101c000b04817602d0a064060f04014b00b0d8180a0e1a820c805018082a020580c1404408001617040109c010900c0400 : ℕ) >>> (9*j)) % 512 else ((0x2a1eda108000071c906851600023162808c0ec0b0001640151000003334c38a2e0052c000c08b5e04e801224f85069c80e001c00416284a0 : ℕ) >>> (7*j)) % 128) else (if k<26 then ((0x1e02c00140a820440106020320100838001c002580013006140c1a0691c08000200006040d8380206018480c010e80c020300000080000810140306040020b0483c76000206ce40d : ℕ) >>> (9*j)) % 512 else (if k<27 then ((0x160008ab1e0204154903220900001c01010b1600000d0b020f0a1c02001e16000024090a3a07140b0731020e050f000417120012085a01081d0c05000b050401 : ℕ) >>> (8*j)) % 256 else ((0x10f133502000307120707170d05040002171400311336000600000001133f0b460e00b6001b190202003ca10a0a2201000208006d00033903080414121a001c : ℕ) >>> (8*j)) % 256)))) else (if k<33 then (if k<30 then (if k<29 then ((0x201080a042862c783853cec00b02a0001063c7850645322001c00090c07011a0018a0000a020c0c3810424a053a0c5820288080149000e : ℕ) >>> (7*j)) % 128 else ((0x30082850088f23001cd801c4028f0404080021008409000006e556830abc68a17309890194c860a180051e0da0406009036444a001420491 : ℕ) >>> (7*j)) % 128) else (if k<31 then ((0x38040a0b0202008001f8000c050302000030c8681602058001c0200808040801808360c09870040e0400001920b00c080c12804320d0081804020280810091c00400060281c0221 : ℕ) >>> (9*j)) % 512 else (if k<32 then ((0xd1580a010001c0259010081a02098000005008cc002100058022f078000c09018180103008647c070787c0a0d020180007050b4041016854000100000205b0c00c001d018ac201b : ℕ) >>> (9*j)) % 512 else ((0x5830040d0100478100394c2e030080c1204010040a020001468050102068150044008d0020b8a60a008401005008080e0205824180a000180616000d0960b0405012000e8200401 : ℕ) >>> (9*j)) % 512))) else (if k<35 then (if k<34 then ((0x1d090112030f090b12010100070410600010131208008c0e3803bafb22131401020f00030a0308011600310d14072a132708020005030504041b012b010f0048 : ℕ) >>> (8*j)) % 256 else ((0x6140211012118024a1000001c05030b07010428042c0a060200001b040708000903070002016f0806150e32032f0d040e000a03060ccf040202182f0a059e0e : ℕ) >>> (8*j)) % 256) else (if k<36 then ((0x3040001220009010905021401000220000001031c1104200c010108000b000201000036030601034900120180272003050c0006010007080600916e10020f00 : ℕ) >>> (8*j)) % 256 else (if k<37 then ((0x1d040107091110040711110e10081d0402013f010e034e02061b025e02130400050b090c060f00b01b0e000203030012000c01000b1a081401002a020b000006 : ℕ) >>> (8*j)) % 256 else ((0x745cf0004027d2140160b000c080455c1011a183b81228381082e2011a0cf80020c3800600b132a7800d044c101287038312142036000900 : ℕ) >>> (7*j)) % 128)))))) else (if k<57 then (if k<47 then (if k<42 then (if k<40 then (if k<39 then ((0x1900026110181012050686016150000304060b8000a03018241e00038000e1a038740a060a84436240380002000981c48121081c10230b054a20b058847c0f0901854ed099400001 : ℕ) >>> (9*j)) % 512 else ((0x1a10032c03032c0c14130d050e00010000150143070a00090304063800000b0b042b921e08020004010010100224000200203306000600010201061001161703 : ℕ) >>> (8*j)) % 256) else (if k<41 then ((0xe0b201315060001000000010a0001000200051b060c1d03000803030a25050807a71003020f01003012074a07140004000a0000000d1a2621120046160303 : ℕ) >>> (8*j)) % 256 else ((0x50e020e01070101c9000315060f09020d040f040802050d000a0202030c011707000101010302040300190403051e0400010307001305190c13341b350a291a : ℕ) >>> (8*j)) % 256)) else (if k<44 then (if k<43 then ((0x20028412142b00a1c91f10a41830008b81004c1882e2c58e135010e1a0480700048851a988821a28382041820c8c48102080070c0400700 : ℕ) >>> (7*j)) % 128 else ((0x207310508241300000205020001061e030b08090212000100004f090201010313070003010700080001071100141d0206000121000a031a0b120909049c1600 : ℕ) >>> (8*j)) % 256) else (if k<45 then ((0xe0000f5c0400c00000000c480910a0ca010a200080450183081818c06100980031086305058f20045130aec2f354a40002614e861024002 : ℕ) >>> (7*j)) % 128 else (if k<46 then ((0x1c6803d9a353812c20a07146410400707800200c0e0a200961228d80700044b0a39297041870028203230a24a001e0b580006c0433400500 : ℕ) >>> (7*j)) % 128 else ((0x7460428450c4040b8641f1e03c12d91c423c3f35880800060018ce7400409423627c230205330ccd1144008156f04094 : ℕ) >>> (6*j)) % 64)))) else (if k<52 then (if k<49 then (if k<48 then ((0x10104310018b509080804000601000123081b1321090c0004001012190906001e000901131802000010030ab60006001a00010112fe1d0328020e000709003c : ℕ) >>> (8*j)) % 256 else ((0x400c04090886400380b89c9c02080e8160b010082e811002c1201018000800075983020010142a3a3182024001584c020102864060609800060d020000000320042a13010045a1c : ℕ) >>> (9*j)) % 512) else (if k<50 then ((0xa000850a2c19e209878054ca00e32240000e0071102041810a00680000808402204270e0d6941e6400706302130600a011620027000c786 : ℕ) >>> (7*j)) % 128 else (if k<51 then ((0x282c380605030154c0405c1223210140c09090580e01050041e0a00860083d06848cc03000181815038d4200700818101d038e83413148201208000400e190406824040e018060c : ℕ) >>> (9*j)) % 512 else ((0x2b40000a2d21000002002a1020f202880902543800a080130c001080a0811f100400003f810a003c08e100838c1c043811a10798007c088 : ℕ) >>> (7*j)) % 128))) else (if k<54 then (if k<53 then ((0x23030a09300131471619000e57160019340802070407034b00411c0809010407090008000100581203050b00210d051704420a03002be91f0102011a1d002b : ℕ) >>> (8*j)) % 256 else ((0x701000519100e0025110001080a070a01080a001b050520040100200006020303160000001e050d04b201110fd020c950130004072a55020004020728030000 : ℕ) >>> (8*j)) % 256) else (if k<55 then ((0x64020b040020a080043c003701818002f038180a02000001a0f068002201000a400000582c10000080018000f00810032605408090485c18061082c1e000200800120300c0808 : ℕ) >>> (9*j)) % 512 else (if k<56 then ((0x6c4687b0344823c2532df9c100115244008045b7490804855c400500c1c07b1258000f041001130c02403c34803ca6a4 : ℕ) >>> (6*j)) % 64 else ((0x102010b0001022c28310301000009003000030c003908030020092b09a7000606060b13010d1801051201011001011008000c0801081003001d050a31050402 : ℕ) >>> (8*j)) % 256))))) else (if k<66 then (if k<61 then (if k<59 then (if k<58 then ((0x8140b081c0a0501060f09030c0003030459080e021a0902004c071c000003080d0a080001050200020614120400091f130d010a005400211c00000908ed0b06 : ℕ) >>> (8*j)) % 256 else ((0x1b0199015e10010000130505c50003000b010230000c00180b05170000050006000301020c00000003040308170201050f0409010d200e040b1d1b000416171a : ℕ) >>> (8*j)) % 256) else (if k<60 then ((0x2e34480002c00232082a9047ca06106c18d0c380850058a8008080800984c49040c000521010000000001a0c0a1441810102282030001202 : ℕ) >>> (7*j)) % 128 else ((0x8170904013a1600010f06065709000809060025020400051601191b00001f1d0000000d2a0515001d1a31300a00000a09020c05021503041f03021201540a8b : ℕ) >>> (8*j)) % 256)) else (if k<63 then (if k<62 then ((0x403848240a81024000a0104209920400e0f0a8003000008c01c06230c812390181c02070783c000c0284c48001e0341e04008500e02008004000020213a0101814060a070048201 : ℕ) >>> (9*j)) % 512 else ((0x13414030101be0710021100000047030014080879003100080200000502180523042401000801030b000e060d2603280009123400022f00050026060003020b : ℕ) >>> (8*j)) % 256) else (if k<64 then ((0x30106040454080900000006090b1724ab021b0c0a171400090301046109001b0b1a110a0a04010405061705060412090a0a091a1a0201011d400e040b0908 : ℕ) >>> (8*j)) % 256 else (if k<65 then ((0x100170a1110385a2319000100054a1622180000210d290201140ce4002105080153001704000003021626030301152120001518610f0256000b170b1303000b : ℕ) >>> (8*j)) % 256 else ((0x204c0529525010400701041c4493000e801604a001220786080409b100c60a319800b001860012043080864010022419c0aa41110000012 : ℕ) >>> (7*j)) % 128)))) else (if k<71 then (if k<68 then (if k<67 then ((0x147060d00803000c74298001c0811404380391c3950a14100120188e045000420bc0180806a8b004c4806114886060048c0e240184438080 : ℕ) >>> (7*j)) % 128 else ((0x309000d2a02010b320c13060f02bc2306000307064909280b03010e0003320205002e125c001608002306032805000503090b00310210271f08070d01061625 : ℕ) >>> (8*j)) % 256) else (if k<69 then ((0x10a000001030d0302010d0014a50d0b190300090026012c0402081a100b06170702052c5a08001d55100200211d08060001060120070c120c0e0b081a00021b : ℕ) >>> (8*j)) % 256 else (if k<70 then ((0x5c130b4ca0341060c70022803190c000c0c102d19d3001a00400e62830834800452422c32d224d9dc55154805b914201 : ℕ) >>> (6*j)) % 64 else ((0xdf0420c208004004041220014f1d44c355a8400802478c03002961830413000ec28b1030512d70035a605d002988173 : ℕ) >>> (6*j)) % 64))) else (if k<73 then (if k<72 then ((0x1c02008e05000b0800080f070503002608000010a300001c080103023413090819190017281c04030b022e0002051100000808140213030b1303020c9d07010b : ℕ) >>> (8*j)) % 256 else ((0x31c0808160400180b0104460c360d00020b0000191a4200000009000b350413010000040200b0130000020b0b28010500070509070d050354070704040a1412 : ℕ) >>> (8*j)) % 256) else (if k<74 then ((0xa81800020080ea41a0482c5c0801844060003868000c00008080f000742c100100818020080464230e00c160b06824700703000041303814009b0000c0207128000001268044602 : ℕ) >>> (9*j)) % 512 else (if k<75 then ((0x5825309140030002401800400009004818f00642af24100080a08000023c00028141001b2c00144285961a0548548040800c20c900624088 : ℕ) >>> (7*j)) % 128 else ((0x0 : ℕ) >>> (1*j)) % 2)))))))

private def indexAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<120 then (if k<60 then (if k<30 then (if k<15 then (if k<7 then (if k<3 then (if k<1 then ((0x2b801400d00100200405500300700101425304e00100602902600f01a0370040020057330010132b702a00100288300c00a00500700300300500302500200102d02900d00401a00a00900600900201300700b00400200c00d00100201500800a : ℕ) >>> (12*j)) % 4096 else (if k<2 then ((0x8008030130040c40084b0401500900108fcfc0101d02203802001046040018030044e40b8010060680b00a0420080b3e20020040e80400a0181201201000403819002008048020200140f00a00604c1880104e0080180a : ℕ) >>> (11*j)) % 2048 else ((0xc04c0183a0a40080189701805c2d81b0040106305600202c030050c200c088030111e00100800600806804002020008020880bc2915005c0040580502400c0101201812c7880401a0040180303a0940e83103a00401055 : ℕ) >>> (11*j)) % 2048)) else (if k<5 then (if k<4 then ((0x29a1cc4882d04000c038160460a0040010040400080a00e0040200e06e0700502801e0040702a8b80780a0020140543c0020060d804809036dd004805006090008d201e0483f8060180100380302e00b5102b0b90d805803 : ℕ) >>> (11*j)) % 2048 else ((0x40a40780700d4e80680100601401828100004008040dc034008050040980c0060020381109800600c1a8272ec04c040230ea009bd8010e80080304100e024030490740640c80b05601f6080d06a0103f03801c0a401005 : ℕ) >>> (11*j)) % 2048) else (if k<6 then ((0x1207c0100a01c0600200700a2d9290490560074280a01c7100080303c00407adf0040285b00e0201d4190240100100180202006c01e6b06c0542584804e0083f801037e08048041801f4178100280090985a0903ac00805 : ℕ) >>> (11*j)) % 2048 else ((0x80280a0020080140280305e0180803900400c0480808f33c0c8151482b4338020400100280363a1580081e53e0140b07d0700e80187e030038020010100080b4b502e5bc0d0100480f1d100c00ae0c1300400402c05803 : ℕ) >>> (11*j)) % 2048))) else (if k<11 then (if k<9 then (if k<8 then ((0x200720900100c07b00a02886203400500203600500411100634e00700f00300303c00201701100300a0450dc02a02100502801300104700803608702b0017ba03d24400401a00300f02003b00100302a00407f01801f49523000e006001085 : ℕ) >>> (12*j)) % 4096 else ((0x320140bc5a83624008f0718c7a00082f0065380182e0ea01c0500107800c01802003ea00d0080100340487a1260089080400e0042380107c00c06315004098198010380400b85501a0080d0060368640280300403004802 : ℕ) >>> (11*j)) % 2048) else (if k<10 then ((0x1c0010c000d00202717400300300200101500c01000d00f00d04100a00200500e05685601c00800409c0852b101d00304201300700600400800e01500200300115c0116900b900300226903805f1fa01300103a01a0f300b0010091e908600a : ℕ) >>> (12*j)) % 4096 else ((0x2ca85680aea61f802804022025c4123054598080011962a80d90200601c0501e0054980082100204c050280782981780f010030008040040044d80b00200c1481910600c028090040180080401800c010830036bc9301a : ℕ) >>> (11*j)) % 2048)) else (if k<13 then (if k<12 then ((0x69201400600500100200100508624a00100100800500a0020110010d200e84f03c00301100204000100100a00300200402c03773b0010ae0190094780010030920040c801b04d00119c14703d00500209c00a0090010000010001bc00305f002 : ℕ) >>> (12*j)) % 4096 else ((0x100500200100200252400300100a0200092e602701101b81a00b00204f0070010374f10271960000190040050030004e800301e0a004400a00202000314100100024d07a0be00c02d00200500400602b03d04600000c00666c53c0c5234003 : ℕ) >>> (12*j)) % 4096) else (if k<14 then ((0x4250f7600000800400857f6200c008080040083701a0240480104800605004822025110028040040004b80600801409001a84168088040000000180100235c008040143cc00002002b500009000202851004c8e0d801807 : ℕ) >>> (11*j)) % 2048 else ((0xe0080b11f0060500480600a0140100500c0200c00604e0200780c00c1480181602a6840000417a04004804034000068060c002013000b34168062cb000088048210060ac3e007d7a0090b80701800c068f700a0101a800 : ℕ) >>> (11*j)) % 2048)))) else (if k<22 then (if k<18 then (if k<16 then ((0x24e00800fa60060000d3bf0020d4019310300a80085c0b80081957b19c0c816dc600602c0080101e02c0f80300400c048084e600802104008130008010880d807ad7004008020080360040c0080040dc018450020141600c : ℕ) >>> (11*j)) % 2048 else (if k<17 then ((0x2500509b00705a00100400303a00302c0390bb02201d00300600200100000200a02e11c00a51072100f4e203e04000200400500333300600000060000b00906800101903100a00300004785a05100101d3580010120000070020000010002b2 : ℕ) >>> (12*j)) % 4096 else ((0x1c25fa00700100002f00d0040110030000032bc01600701c00002002c0010050330100005c700243b00000100000700d01200502800700100300903a00569600801500d00003700f8690670420000023d00010180070167b4003697031026006 : ℕ) >>> (12*j)) % 4096)) else (if k<20 then (if k<19 then ((0x2801301600005901d0000240000000510080050080020060014ae0000051590070010006d00f706800000165700000028d00e00200000003a00000134b0135e20fe17b00285f06f0ce64200f00900374300269c00200c00000100100262a000 : ℕ) >>> (12*j)) % 4096 else ((0x22008010020060080983023400af28050560600ebb90020143480a2180301495700034c25bd85ea0101a0560280980739204c00057d742a60340a00f110000d90230060f00100200000c0180002a2c2b402f00e000d1013 : ℕ) >>> (11*j)) % 2048) else (if k<21 then ((0x1c0080900f19000c01d12001f5c2300904a000010010140101281b008014030162360080206496e29c578060040200185a0060082388d0220241e815030008008ce0b5d340080c01e1980502861a008078163fe0280080c : ℕ) >>> (11*j)) % 2048 else ((0x555c01d03404800100100666100000006800700303700200a00b0eb00101f00000200800001f0011cf00103200200100200004d0100000000040010b807400401100051100202900500911900181d10b7c700000202e00d00201700501e007 : ℕ) >>> (12*j)) % 4096))) else (if k<26 then (if k<24 then (if k<23 then ((0xf0026d281b01100600300188900100301a00100a00000000509a00000200500316400802f00400b0091830030070010020030133000040300020000094c20b600f0ba0100010015e880100300200300100200700900200600d001000039000 : ℕ) >>> (12*j)) % 4096 else ((0x1c2019968000003a002807000000009a4005b50074ce0020dc0080200400cb704c02c000028ac009480138004b20840096e0864903704a0064380280502800801027000b940b8e200200c38004014aec0100d00bf8802806 : ℕ) >>> (11*j)) % 2048) else (if k<25 then ((0x60000244d012000000040042c4c880a0040140d80000a0240080502d0240000036c0040050b0020340580000409c000040040200c80a002000038160800303a8000000a80383d00e14800008a10b5c0780002225000001 : ℕ) >>> (11*j)) % 2048 else ((0x1200800108a00a00200c0320005ae50900001302300e15300900400200f00100056301701108a0011226ed0a614c05502315f32f01400501f00700c00302500700800103d01c00d00300119300400801c004001000006000032000860001871 : ℕ) >>> (12*j)) % 4096)) else (if k<28 then (if k<27 then ((0x400c120090060040a800b4203401ad1006010010290003beb380401a00c1f01a0143500181f0060404c8042700080400100a008020064e204803842e200d81000701a0000b801a0f4a24b800004c380500000201001002 : ℕ) >>> (11*j)) % 2048 else ((0x40002b81b0865380100200c00643c263be0a07802200009402da800e140090038d60040180b000001298050180040000503d250010042120100e88b00c02c0783cc500002700a29b3800e07b11400c019e7435ab47880c : ℕ) >>> (11*j)) % 2048) else (if k<29 then ((0x324004030005980b40380c00c5540b001004114028000060182980f00e0140b80a00316001807000b8c0482301563c02000000008178010e403c02008d700080000e2cc0c58300101c040000ed54602401003022004050a4 : ℕ) >>> (11*j)) % 2048 else ((0x18008020060680040b01500c238008d07da0500100104001c018064200800080601c3d403a110040000301439e054110080020200086600001002008000000020bb0021ad5f49317810c0082800e03802814008a681d88f : ℕ) >>> (11*j)) % 2048))))) else (if k<45 then (if k<37 then (if k<33 then (if k<31 then ((0x30020030021811d400000100900102804302a00601826f00717301900400402900901603300200300500000102107a01a01600201200300384300300500a0ce00202c00500202e00314a62700100700649200400c0a100701e037012004014 : ℕ) >>> (12*j)) % 4096 else (if k<32 then ((0x72680e400000a00200400100570d7f900501c81903700700803600100100f09100302500c09c00200400a00003600120b0101c61ca03f0000090022800002ce2f808101100800330700802600600700100200800301900100038300c0013b3 : ℕ) >>> (12*j)) % 4096 else ((0xf00500000706f01c00b0030050000036460040030010000010002c00150010200057302a100000706d5ea0005050066e400200301300148600b0162080000057ee24f81600801b0010683c219400185400885c2962ea25f001002000603045 : ℕ) >>> (12*j)) % 4096)) else (if k<35 then (if k<34 then ((0xb0548168079cba940680100a0a0010090020280480400c0100382a008007f180008a0180380400000c2200521c0180500400a054000040420040000c0020086881a00a00002000018010008160160000100510800001024 : ℕ) >>> (11*j)) % 2048 else ((0x141580200123c0000142a1209200300087c718268000140d8038010200103d8006d20000000e02a0140080045ee7c0480600626caa800fa40180107edfa00824803002004010040ec004011a60500400000302e0007c001 : ℕ) >>> (11*j)) % 2048) else (if k<36 then ((0x770020210252b584c1490281b300d00200182f3402ed01e00000300200000100100701503a00103f0000060510ec00001200000100000703000411700400907d01700c00d03300021504001200700740b00100a007002100003016549689059 : ℕ) >>> (12*j)) % 4096 else ((0x200100180966fdec0062301c00801000001220028004c00747a800007ea5750044ae006e09b0008004090010021840201300c308030830172880e80402a014018170041f5340080040e41a00100201c000000020000105d : ℕ) >>> (11*j)) % 2048))) else (if k<41 then (if k<39 then (if k<38 then ((0xa2bf0040080070000000db0000070040020710030200d200900500600319d00200200000700200a0e353307880c00005d00382800501a00100200400501f00b0650230001a80030090802c200500500100703c00700205802e02e0160d570e : ℕ) >>> (12*j)) % 4096 else ((0x20e51f0000040028683db0120000060140060f52700190fe26f00901600001400200b1d70011ef00000300e0020002de0290160a901900748d00500000200000500100016800000000136f00203b00e00362900200000803a10300000200e0a2 : ℕ) >>> (12*j)) % 4096) else (if k<40 then ((0x1e05c0102d6380040800100a4640700200c0140b8211f601000856036030008010280100000703e014070010040b00200b00800400cef13607018f4c0066943180103e018000039800144500c000004020970510bc0377c : ℕ) >>> (11*j)) % 2048 else ((0x200e00100387f00c00102b0a60810083d10006c719700305410500800500200100b01002200800215a0b174f34200000800102402208f0024220010000045ba30944e00500900d0600040d500910900b45900000401658c0030480110290f0 : ℕ) >>> (12*j)) % 4096)) else (if k<43 then (if k<42 then ((0x20680700005200400800000008070260140323780200e0140500e00400802fde03e0200589d1c401c0f0f62a400c0625501c04ead00b002003df8030001e409000de2004012a498ffc400b0c1da09c013e90340040200a : ℕ) >>> (11*j)) % 2048 else ((0x1d00053c139674008000020020040008502e0b800447adc000016ea0142481a0050019c80080d010010f9803fd80400206d00e00c0500000394c3d80201000c0700c02401001000028000b29ab01c06c0186500c17800010 : ℕ) >>> (11*j)) % 2048) else (if k<44 then ((0x102098008002b60e00180311401002c6502801c0406a00a008020010040b400003002004060010080800080001a00a1b800004013d2801040040030010000040180104a3bc0404603c0044000000c0300186602001000802 : ℕ) >>> (11*j)) % 2048 else ((0x201d00500204f01435600000313402800305c1a600621c4be00200233884900c00500313e09c11e00100100300010405b00e00b0010170eb00600e01900000000902d00500e00100700404f0000020470000010e329102c8787e501d7f7001 : ℕ) >>> (12*j)) % 4096)))) else (if k<52 then (if k<48 then (if k<46 then ((0x4ab00412201c0180100205c0600400c188020760026195600a03e044040011aa010f900008c00a6ecf101e0080200e0400008a8060140040500b004046eb9ca00a00032801072054050040041cc2000900201443009 : ℕ) >>> (11*j)) % 2048 else (if k<47 then ((0x1c01004ad00a220480300402046d900000004000c80000c010200308801020000003a018060101e003c50117f0145600948bfc000081700c0b0000300042df84d03ed304f1200401008010280600800 : ℕ) >>> (10*j)) % 1024 else ((0x400200200143f00204f00000300000702400200000400137a0040300100022680010010171170005f202330500000100900007013000001100600000200501300057300f00000080a00217d0bf00200800800e021000006005010004005009 : ℕ) >>> (12*j)) % 4096)) else (if k<50 then (if k<49 then ((0x80447d80400401418895b400000241f0020140a787000008040040040003201221604c0001e00002c0280502601c0006505c02a2bc040167f80080f00a034088c600a0780000000a0080000104c0c0008117580000000b : ℕ) >>> (11*j)) % 2048 else ((0x80355f503900000b8720012d100612601d0022290220060050190000c70100005ed00000000301000000200300000500200200f00176e00100600200100400300000600700601639b0005b600969a0640040030320100b401a000000001007 : ℕ) >>> (12*j)) % 4096) else (if k<51 then ((0xe13ff3039000000000930320bc5700004c0801480302800497f9a006000016cb01c0200600300a260040000163a400ddc006498000df036070008060040040280400a15c128d70100683afbb0240681980f00601400885 : ℕ) >>> (11*j)) % 2048 else ((0xbd6001a4004a71a7c008000038281480000000c0180b00402ce200098d2a0068010a4e90000020720180000500402c008b6000007c800100400c0a09c00200c0280f03a026529d60000200000a006fa80007d00e0301300b : ℕ) >>> (11*j)) % 2048))) else (if k<56 then (if k<54 then (if k<53 then ((0x83e3c0081c01000420081436014018030040000007612c0581b0050181740301500003000fa32c00000481602a2640280fda600807800012000028581e0000008000060580000600c0140e0150002f40c80200015c0008e : ℕ) >>> (11*j)) % 2048 else ((0x3c00620900171900000a02d02100101b0040370000010030030020030040030040010005ab00012c00d00081e1d904d00237800101d00308a0002b207200129d0000020040010011c900005b05306106400700885900751c71a009008011005 : ℕ) >>> (12*j)) % 4096) else (if k<55 then ((0x6000c8038015062c001170048ad407857010008b78e12c40c80800716a3b800de3afc0080101c000083668010020380000003c77434003a6cef6de015036026260e500e0080006403403c000da00012005812eda00401022 : ℕ) >>> (11*j)) % 2048 else ((0x10f80a700006b02b00a00000201001b00300200d59e00300100200200c00400f02a00285d00200000002600200600500000500804700800474000401500a0010022c000304300001004f00300300a2b200700206b00000401a012062005003 : ℕ) >>> (12*j)) % 4096)) else (if k<58 then (if k<57 then ((0x10000020010040b400900e00b0000410130003dc02584600000052b00215f00503100000047711600301004d00100400800c1e53f033100d00100000a00400500100d0895a50070bc01100061201588a00500b0260093da02900800100500a : ℕ) >>> (12*j)) % 4096 else ((0xa0084d485101e06c9c8030000001370101e0640a04e00362001053003e440f80500003cc63fe002054008460060580100200a00495837304021aa80200c1240080301226c028010013c80188100017401d8700427805c89 : ℕ) >>> (11*j)) % 2048) else (if k<59 then ((0x4616100e00900017c00100602500301604500400100400300400300001234700501f00100000105900a09e0092350c70001370050250a700603d00403d01502700000f00000400c00000200b03002e00301d2ac003002001007820001038470 : ℕ) >>> (12*j)) % 4096 else ((0x6f20390f536d06800200200601707200703a0d000203c00e00782300506903a0050150d30064f61ac0130013a905a12c00200400200100100600400f7fc7b701034300400401814701501700051700700500000078405500000305f00b0011bd : ℕ) >>> (12*j)) % 4096)))))) else (if k<90 then (if k<75 then (if k<67 then (if k<63 then (if k<61 then ((0x400d00700a0051ee00e00010900000000b08800200c65083609000157100300901600300205e0110020046dd0036f901800000f0120040010220a200100100500302601903600800513101b43200400800400f00d2b600600203500a001006 : ℕ) >>> (12*j)) % 4096 else (if k<62 then ((0x70051ad00271e00300203400f00400001c0020000190eb3910011f85c36b601208721402f00600400600100201001100103100807a00801202200c2530c50011920bf80000000606d03a00007300201678800100100e01700d00a028002008 : ℕ) >>> (12*j)) % 4096 else ((0xd60105005800011070f80020200050000167eb67b00204c01000888e0021d10020110c700605302f0020002616ba05800432000f00405b01200100001208300200a00100101100a0e300e2640230033590a325900e20a02e001000004331001 : ℕ) >>> (12*j)) % 4096)) else (if k<65 then (if k<64 then ((0x200004b00300700150200e00213300111f00100901645003c46e0050140010020000531f705005b0020093630000ee00700700085e0d20020030080000000f401417713c00059200600e01302201300e00102710b00553900100200a003119 : ℕ) >>> (12*j)) % 4096 else ((0x402500c0010412c700a00101e0830000084110240091b400200000104d0190000000080003d60000001a000000002d14705505309b03d00188500300e3cf0034820020000020f300101148100310a00402100500c04a00002700300000467c : ℕ) >>> (12*j)) % 4096) else (if k<66 then ((0x3ee74a5db1b8004008030200301f1e5000014000a10040000a00a17004c7a8050000000309102e2740801300e00c420100040101380600206c7e8029faf7c1f006006094aa8020040248c8f300e0680e80b0011d400012 : ℕ) >>> (11*j)) % 2048 else ((0x1e00200529202400100200d00200103e07f70900200429200000184a0020070130010020022c800100200200901000903201c0030020220000010b702600f0014b80750020010001730000181025aa00804500202f00100200300c001149000 : ℕ) >>> (12*j)) % 4096))) else (if k<71 then (if k<69 then (if k<68 then ((0x4780683700209c0000400600c0100101a0100200d3e5d8820811b9c0440080902e008060020480080500c00a00c1485ab6604c000030140680011b02200d810000080c86b0010041d0010150100182c0009da01c02239 : ℕ) >>> (11*j)) % 2048 else ((0x400586c08804101b23200063a00000000200532500000001800100051d0000090065d40030060032e90273af00c23109065e00400000101001000d00700f0d33770010271de00f0020001fa01a00100f00409501400680e005001016000795 : ℕ) >>> (12*j)) % 4096) else (if k<70 then ((0x1ba010408090000a40400800a02c489fd010010000005ac0001000100a19845800002000f80000025b4050200000040009b000004018310142b8040010035283f00001daf8590dd2100080736c00a0500100604604810008 : ℕ) >>> (11*j)) % 2048 else ((0xd600c1b81b6825c802050001d2a070120067176e00402a0041180b000838018010000000051b5b447c0480000a0140002b27e0880380808600802d9b00e13c09802a5400002006006000fd80bd92110018cb02c0dc01498 : ℕ) >>> (11*j)) % 2048)) else (if k<73 then (if k<72 then ((0x14f06100100001000900404c0130ba0055d00000020130055620d10000340002ff0002e400200a01a0042e40002d10010020080070018420060030a400100f0020020030030d80003fa4d700000000438000a00358400000800503555e000009 : ℕ) >>> (12*j)) % 4096 else ((0x13a00000801024014000480060e42e80100000011006b162740280700800004002b5800000842030018070036c8000060010000000029cc820080200013904400800002e9c0000900600400007c1200003805fb99d80004a : ℕ) >>> (11*j)) % 2048) else (if k<74 then ((0x100e0d200388d00123a03d00400238b4d30014a00116510181cc00100e00100b04200202e07500000100100100030100100200400a0020200078050000e900007100300759302303c00200300000000300000000c06614f22701a7716497f6 : ℕ) >>> (12*j)) % 4096 else ((0x2e00c978000040080d81f00801c03887016d50008550040040980c0220000200300600c00d7c5ec02c018040080f80080025400c0182c01e0087f0050320040700300a000001570040247500500200c0000300a00003811 : ℕ) >>> (11*j)) % 2048)))) else (if k<82 then (if k<78 then (if k<76 then ((0x80060e80b00000800835cce0240180859e054000b608575400f2a010005138003bc01c068010001180000000000402011010008040270040340881900800fd5806098017c00780620001280e01e00c04017110000c0002 : ℕ) >>> (11*j)) % 2048 else (if k<77 then ((0x5400384500335700300a0060200022674df16604300c00300200b0010dd00f0065b800003300200211500300612d01900021601400125e0610c200057d00000400700083100605500a2c40004b300000062d00100201b3110290281e40d5 : ℕ) >>> (12*j)) % 4096 else ((0xc40241282905a004000000160714580b00e034020020044b80355d0020d4160010068cc2e00300c0880480200a00000001000f4c1600400b3e80184c004030018001b6bed22803014005a88370080080000500e04009803 : ℕ) >>> (11*j)) % 2048)) else (if k<80 then (if k<79 then ((0x4bc00000204500400405900b65f02f04c00700200912b00200e04400200400604883a4c100000100000502f00900437500e00102400100026200401101c00b0040040122dd8880530010260f100a00f24117503400100000300f003004028400 : ℕ) >>> (12*j)) % 4096 else ((0x1200800a01900100100200624700000301200600100200000200702b0020fa00123b0cc6e518300000179609000101300800500d00900000907802300d01606400201b0bc0020011d800200d00285700d05a0060c030d012002000002010002 : ℕ) >>> (12*j)) % 4096) else (if k<81 then ((0x1d01300d00000700b00500501100f4af00200203802d3fb0020000471cb0010000001f105a0017f00002020022f300400301100118c4420180020037b000f00002100100000000d32900100933e00a80203500109701400174e003055729002 : ℕ) >>> (12*j)) % 4096 else ((0x20640116825c01c168000020500100200400c0073d0061e01c80f72601c00800000b640280001a09c000000060100b8000040043d0050000000b8240020000100013801006001000000020181bef900000500600401004 : ℕ) >>> (11*j)) % 2048))) else (if k<86 then (if k<84 then (if k<83 then ((0x100a801827012044005510040c402839001dcc17142d800080401f0000080085202200002000000010008020020000183903801c010000ce0bc0a8080320100000001a5fc01086000048018050000240501a008bc4fdf9e : ℕ) >>> (11*j)) % 2048 else ((0x8803b00c6360552180040020040ff0060010000080020c800000600300500300500112f00e0c000000000046d0000004a70050031ec0022ae02103e0091a30081e300e6de00063380d27340c1c37d01010160822fd0000000210050035f1000 : ℕ) >>> (12*j)) % 4096) else (if k<85 then ((0x10270065f87450030132700000043d90244fd02c00d03200643000000000000100317c71d0030a50040140000000050c20000020010050050000000f70020060052e100400100000405900501700701a0010008144ad000000034001002002 : ℕ) >>> (12*j)) % 4096 else ((0xb05d0110ec01c00418f00306900800001700100300002501400400000805700003a3a600304b01200386700c15e00f00112e00031300000400004d84e0320214a60000030018840160080050330003bc00186a00101400a05b7c4008013001 : ℕ) >>> (12*j)) % 4096)) else (if k<88 then (if k<87 then ((0x203200700100c1e0010160080053a9e30120023b004584004028010040080600b0200033d0f100000c0112107e01802386008004008015301000d00500601c006efcb00130087601c000018530020140580300c02c7f015 : ℕ) >>> (11*j)) % 2048 else ((0x47100100001500c00345314300600200f00421f01600100901100700000000100100901103c00605823632100101a00000300912903900c00581702f09200600500200100102d7c50001a900400200501d04401a00f0d51d00010f22dc281001 : ℕ) >>> (12*j)) % 4096) else (if k<89 then ((0x300300257800300100201300c00700000300802900e2e93be02600704300200700203801608c01400100c83000005200000500118a00200400000802b1ae00105100101500300000067301b00750f01300303b0040000000040050050254ab : ℕ) >>> (12*j)) % 4096 else ((0x29e014040010020a40283122a2a0010e10920bfd6027004084008090020082580924001c0300c000004728040040ec0280600004c0080454c0640103800a0040f84d0c20140780400211d1783328e0000000301202000001 : ℕ) >>> (11*j)) % 2048))))) else (if k<105 then (if k<97 then (if k<93 then (if k<91 then ((0x561a00200712c4b100300900d01d01f49301500500200000c0000020030040004fb03a00100087a01c00500300056400002b0041090020af05012c0000010190030170000051c70070030b700200804d78500600100801b01c00a001006 : ℕ) >>> (12*j)) % 4096 else (if k<92 then ((0x12c0103a8020160000880d00806402803006004128f501e1280000e2a802c000a34480081b80f006004008030340c0092110160240000a04a000020260160e36a8040da00002803002001708050140191501600f81c01318 : ℕ) >>> (11*j)) % 2048 else ((0x3400002836000550020170040402b92a000004c780300e10c0402fbda014850a50100003080203c194008040920780e80d00611c0180403c0044500207e8d855d1a36601000814006014060030120700880200603c21843 : ℕ) >>> (11*j)) % 2048)) else (if k<95 then (if k<94 then ((0x20000030073d200113200102700100c02d00016a01d08700000387e00505700000300100000300300108d00400067000200903b0140048747cd00026500000605b00c00f0790000ce37d00200100300069300000200a00000d6b405451e7fd : ℕ) >>> (12*j)) % 4096 else ((0x12400001802007ce4068070d81105d8c70d20d412fc00020040f8041ea0040286a00600545001f1b0042600200205c05009000478d009a0d805c2802c07a008014de05e0140001e0020001381c0020040001800400235017 : ℕ) >>> (11*j)) % 2048) else (if k<96 then ((0x3008c000020260180200301aaa40080a000010018050de0f6660030001280d06305608c00005020000003cc01001c0100a06c0081c8020100143a01c00a0100181100009403802000005ec9395d5ef00b03d000032d1806 : ℕ) >>> (11*j)) % 2048 else ((0x7202c3e8e901c00001804134010000000140381377201e020008060400000281201683f202480000105c9dc03600000005002008018020280e85e8704bc0100181000800227805124000060040060000082f02407c02804 : ℕ) >>> (11*j)) % 2048))) else (if k<101 then (if k<99 then (if k<98 then ((0x1b0000034d832700005b0935d900301308000800000106905700100100200200009200000100b0000090010040010080014d000303714b00000100400600301800485500200000e00100300251600000d09a00000000081062b002179000000 : ℕ) >>> (12*j)) % 4096 else ((0x100a29900000d00101f00500001513700200600477401727958d00401000700001209208702600000901501a16c7b20031f53dc88101600a0410453d200000000600300431a0240ba04a00c42c00100600404600000030b0711b0005001 : ℕ) >>> (12*j)) % 4096) else (if k<100 then ((0x63440d0000120012c00c00600003806008038009e100151020857001414038010000008d0200080180c00300087400044b900219a80201000802813000008158010160340100001c0077480003801420012b140001f80c : ℕ) >>> (11*j)) % 2048 else ((0x1400800220002188217b0061db806000007b6000014a081780e5ac0040000cc22004000040041242b04e000000026b7c3600400001fa804400800ece0040080600a4c80000410200c0003900e4100180100c00409802 : ℕ) >>> (11*j)) % 2048)) else (if k<103 then (if k<102 then ((0x2f28c322460020140eb5a05802c000030160d7bcf250880000002a00008001000004038040010dc0100500000a03c118060085900003eebe03c010050000040080700015c0200303a010098070003a06a02105a02001802 : ℕ) >>> (11*j)) % 2048 else ((0x10020020020330000150e400c01001600158e01b00100000e0030060003a382408000100100400003200a03709300400400200000000200128800200081c01800300000203b00000d00546940801000b00025a00078b008005000004002503 : ℕ) >>> (12*j)) % 4096) else (if k<104 then ((0x2202c8825d832400600400903c03100402100600100c00201f0020030d107d00200200300400467f2a900901c0350000ef0300042ba00724401e00101d00114c02802300302447e02875400b001000002001003000026001000016619002 : ℕ) >>> (12*j)) % 4096 else ((0x2601416900000002200003600201041672f09103d11900000100800001a00100800004104500400e0013c40000583ae03d87004e00d0003f708401800200200200100261f10700400900100600202000200300100e00201501f01e004000001 : ℕ) >>> (12*j)) % 4096)))) else (if k<112 then (if k<108 then (if k<106 then ((0x101780300200e0141c96100a0878200117602000813010c10300320020300400800000000001004050058000060067a043002000010ec02401401000e642440500202c00003045000054008900000b4270195d674c00001 : ℕ) >>> (11*j)) % 2048 else (if k<107 then ((0x4db0310052e606500234600200000400916b03516c00900700502400400a00000256f0215550020020133b700c00505b00000502600301a09f84800245e0010010390040e04800100010030010000070d40173e800e00001b52900837b002 : ℕ) >>> (12*j)) % 4096 else ((0x6e60081980513e014000440b40000081b5f69380f3e601e0a8000020040280200300000011803010060470820180140228c09c0760000c24005c0000000400801a0700a0041d819002024058010080180000a02e00001806 : ℕ) >>> (11*j)) % 2048)) else (if k<110 then (if k<109 then ((0xdc0037f00402c000030000062e80b00a500014150043a405001be000000010cde01ef30050180100080100c470920720124514f01312c2089800801fbec0180602c0041d81400002c0800a01e0006c8000280300b802 : ℕ) >>> (11*j)) % 2048 else ((0xc00500500900300d01303e00000200307e00501100500300733c02108301d00603d80b00000800400e04814a00000700100467e67801201d00700102b03100431900300600006900072b00908d00400000c83e0ac00a0001ea00c016001000 : ℕ) >>> (12*j)) % 4096) else (if k<111 then ((0xc0500400694802001f1407cb182c0241f826807149da4d30130c20000187801e00801038059b14002510003901500e00e0000100000404c0105c00201c6280200005804008003d6800715017abc0680908624407009 : ℕ) >>> (11*j)) % 2048 else ((0x300100000100402f00303d00100001053000a0070330000000001a400901600201e00372800000200100000001b01c00d86600027600300200300400404402900d00000104c00200e00002602800000113a0010190050050020d386e041010 : ℕ) >>> (12*j)) % 4096))) else (if k<116 then (if k<114 then (if k<113 then ((0x400403200100900000000125800601e76301a00300200001d0170000680000010034b607200301d00000000200300600507b03300051500503588000300001100186f1ea00059500000000600700000300000000013d00200200302505c001 : ℕ) >>> (12*j)) % 4096 else ((0x20008078dc0a7a440180500000002800068004010011e4000000010060380380100000b7b0020120000700000600404022dbe13c000090060180100795825011000b6ee381181a02e00c0902f00001400800000000da041 : ℕ) >>> (11*j)) % 2048) else (if k<115 then ((0x20c900001100000c00700100000200000604e00b00609000c0010110da0040060030090040700020080146f70013c70205f400001e00017b0000030120036a304700500005f00300000a0008380020000234b401434a0000000010020004aa : ℕ) >>> (12*j)) % 4096 else ((0x10c00200b00124300a00500700a1eb00a0890e100f0010300060035f600100300100558201300126f01e84700405c35e00300000a10d00300200200200000f01c00000e00500e00e07e00400000000400e00a0000010000000bc0010050021f2 : ℕ) >>> (12*j)) % 4096)) else (if k<118 then (if k<117 then ((0x5c40051300001800c9201d0100bc070011520041703300400002000038000000770060000080000275094811dea091082b610c22f2d00194a0941a0023380080a8030040141a80600c0380a81c01403c0e80901c00414d50 : ℕ) >>> (11*j)) % 2048 else ((0x7e074059cc05400403a7a0d20170e033000004000030000094b80500002632f4900000000003177b0c068041f00002a00f02695c010060062140a0050000014a808002008bd00300e0043184d0240b81180900e01802004 : ℕ) >>> (11*j)) % 2048) else (if k<119 then ((0xe0093000a06e00c010bf00a01c0581a014008031a6000008291560020581983300201ece80700a03801801005ac19c81701e7680100124606c000580000243080500e00c02802002f9c1480500c16c0180c0295300182b : ℕ) >>> (11*j)) % 2048 else ((0x283b01201966d0051150020020000030050040000000080162d433f0010040010002d100700500202e00301900200200107000e01c0000010010d70030005ea00228e00601527b35f00b0060040b800100220c00202201b00a1700d103a020 : ℕ) >>> (12*j)) % 4096))))))) else (if k<180 then (if k<150 then (if k<135 then (if k<127 then (if k<123 then (if k<121 then ((0x7d60300583c41416acb0020440080280904000461e5b0020302e94d01a0141342c0420348f80489e01c2400001385a708100234f4038fe0020200d00d11000d9180006b1a00d8060260100800a18a0040200301cd840d802 : ℕ) >>> (11*j)) % 2048 else (if k<122 then ((0x150210b201403400300a0d901328b01682103600100001500300401400000d00c00000902305101341e40600009205e01203503200200600100401900d01528400104501a02c00000005400000200c0055cc7ed001239012000007005001203 : ℕ) >>> (12*j)) % 4096 else ((0x5a004041ce16207400f6b0120140a81c0793a80500100002801803ab203000bac0080041c8090020007382400e9740005ac4b64400800032004008030447fc024f8006090058036cb2c80034d006002a71be0000dbcc812 : ℕ) >>> (11*j)) % 2048)) else (if k<125 then (if k<124 then ((0x2038000021bc06c0180502a00007c230038c0000010182b412810001ef81b000006fd96c000948000a8a54008004530110191200fc620045580b097000010018060010840006b00c0100000604200c0180b0000240a004 : ℕ) >>> (11*j)) % 2048 else ((0x304d0010a60a000500900100100200414303700a68f00205300d0090200290bf00444a00401e11c00500200100e00a01500000302c00500101300300100100b01788f0010030090020000040025656ab5a7001000016002003001001004001 : ℕ) >>> (12*j)) % 4096) else (if k<126 then ((0x400600000409552500501700002a00109e0080020b800088c0020012b501a0110020037af81801d00301604702500000a0100026e700303926a0000140000ab00000303300313e00209f00000100400205800802e00102b01800c044005002 : ℕ) >>> (12*j)) % 4096 else ((0x40e68340120000343c801007de0041460020080180000a06c00003040066ef00504e31409002c62000000000c0050007d901088400003002034000010120bc0080f000000008340380500001600200c1400e01000463afa : ℕ) >>> (11*j)) % 2048))) else (if k<131 then (if k<129 then (if k<128 then ((0x4910020043a500832a03007902400332600501000600710165500a2dc0016750014fe0090057ef04e00201305200300000066354687303f0070010000012cd00c48a0c200400000007a00700500000f06b1f90060000600016ca39e02541c014 : ℕ) >>> (12*j)) % 4096 else ((0x600a00504500300000200206f00337800200475200700000183200000f0000090187b500100b0000070002ad4cd0220000031c213001b09e03c00501301200001b00533901508700000101101f4da02a2e10064202bc001013270002012015 : ℕ) >>> (12*j)) % 4096) else (if k<130 then ((0x20000001eb00c00400800149b0041d70180010050000850010010000030120030190260330050016a17030072500097bd83500000000c31b03200604332500008109405f02b00000f03400000a01f00100000200300001d12e00000245b000 : ℕ) >>> (12*j)) % 4096 else ((0x40305c0110140740380b00602c0080000c0153b81e00400027bcb0060180000103fb800c0050020059480a003a740184801c0ac3b8645a60000000400000c000030017f4000072780e805000003c9c0500400400c047e8 : ℕ) >>> (11*j)) % 2048)) else (if k<133 then (if k<132 then ((0x7c10020d000281f00203400b00148c0005dd0004143b803200e0013f400000704500718c03f39c3990050020280180065d229400d0340560050060000090030010e92e60060f70623e000501101100a00300300201b00a0050040060e6000 : ℕ) >>> (12*j)) % 4096 else ((0x4a01e0300180010b601466e00500200400000100200100300000600031100300200400c04400a23d0787a200000000132800800087b00800b0010000100020040020000023a800000303a0d200e00500700000800701500a00200000a01e000 : ℕ) >>> (12*j)) % 4096) else (if k<134 then ((0x17f80e600200507300276801100300300900f00c00200400302105000700c00100101d0002b413300402002a00002c00202500082e06401700d00200e0020010230000240000005ee30d00449a00c04d00d48404b00500400008f07900a01c : ℕ) >>> (12*j)) % 4096 else ((0x49d26d00202301400100200703600b00f0920030a600100500a00100500800800e2ce4f700282d00304000100a00200b00a4260103850450d800107f00100059800a00100002800000c2b300304900000200111000200302e00702b1180940d6 : ℕ) >>> (12*j)) % 4096)))) else (if k<142 then (if k<138 then (if k<136 then ((0x6c00402000012034000040200005680201029001006000008000170022d803002000008010000200100200800a1d90a822002365f78000121580000bea01a01f0010000046a80403403957802000c382b00900861c00000 : ℕ) >>> (11*j)) % 2048 else (if k<137 then ((0x280a00020020010010f300d06800300101f00600001100002c09c00300300201d2163c100702700c89004100200d0530000003f80000000051fe00203c01100001e0070040036ac00100700600200001e0300250020770000116486a739f006 : ℕ) >>> (12*j)) % 4096 else ((0x3600000801500800000103e00500100117336700100100200704200000100003500200b0010015cb52f00000300d0060110a200900200400001800100800046400277a0010270020450b200400400200d83700200b013103003013005586001 : ℕ) >>> (12*j)) % 4096)) else (if k<140 then (if k<139 then ((0xc058010001000b4028050015042301601800c040500066a80400301a000328270002d008827a329bf1301411c005c680000014410dd10e207019007aa80000a00000431c0080808800c008030000800100218a0020982c : ℕ) >>> (11*j)) % 2048 else ((0x3400c02000006008017c800d6edc08070000a40080502c0080284500042c000010067ac0e800544d480183d050e48018470146380a001000008000219224c0000000000000b02b39e00887cfc00e02c01803002004e5003 : ℕ) >>> (11*j)) % 2048) else (if k<141 then ((0x1006c0200327e7741282f06e040007f301400c000c501f8d40003e2d40e402d5304c0042c80400002c000190080680200a0060080083a0013500002f00201c0001b044014010e80020003b801001a28050d701003c0907c : ℕ) >>> (11*j)) % 2048 else ((0x60006e600281100015000200003441800000a48d0ee00200e00006d0000020c44c500e04009d00000400600002400101f03300000000000000300300203700000f00007500200001000601000100007300006200400100d28602c000017000 : ℕ) >>> (12*j)) % 4096))) else (if k<146 then (if k<144 then (if k<143 then ((0xa0b14780c0140040a818001ba04d0060542e39d00201000c78000002d8048812794004011f401a3680300100a0590a8450100c80001b00e080048030562301b0086e00140180001e0140b0010187800a8040000d001000 : ℕ) >>> (11*j)) % 2048 else ((0x40001083e00c03056003000014070020374dc000f90020351680400a00805000f860e80180800e3ac100ae04000007002019c141d9fa008000808020043d404805b680180f8010001238300000e0000a0820061400d04f : ℕ) >>> (11*j)) % 2048) else (if k<145 then ((0x8a034b08030080000181c006038008020040140100200a044007c90080940000e0020282e8010f20040400000805c0300a7dc0000063bba600d5400300c014cf0df00a008193c90000c40600100004c0380000404400800 : ℕ) >>> (11*j)) % 2048 else ((0x100000000b00000000101203842b00100000201301d00000323e00000903100000901100400600b0016c800500200102e02100900582506300100201443501200100501b0006240012e663d00000530302b00200100932c0100380030012a0 : ℕ) >>> (12*j)) % 4096)) else (if k<148 then (if k<147 then ((0xd00400c66900d00005b00204400000300055f0010100031c803700000100000001c87d00204a8500010260000070bf0c35c900606200100000800072600039800d0000000180010010030495fe84d01300100315700200202b009417424001 : ℕ) >>> (12*j)) % 4096 else ((0x2014044960000b0d900b01858c0380a00801c071f3016000048210071ec010110041140000a3044a400044044000058030000128601014c8fd4d80e000000fe01300c0006d806fac0082301f0020dcad0080060083600a : ℕ) >>> (11*j)) % 2048) else (if k<149 then ((0x6a900f04400300026c01c0b900300303e00802a00203200407a00100001d7610190350020662ed0020403360020010057ff00100a00c85b00177d00000600200100101300200552300b00500700400500000100a00104300200100012d00000e : ℕ) >>> (12*j)) % 4096 else ((0xcb200800f97002004028060173ac0c01900000c0480f000038138440080000109300801c5500100601800c3d200174078001080065e81400d48400801201840010120000100d804018018016f300402208006055104004a9 : ℕ) >>> (11*j)) % 2048))))) else (if k<165 then (if k<157 then (if k<153 then (if k<151 then ((0x1256f01700b0060210036b300400200700200100700500054f02000100600201a00f00500672202303f01b00100000600301501300302600200000900207300500d0070005ef5cd00500001782b02500300004100200000c0026a0000081004 : ℕ) >>> (12*j)) % 4096 else (if k<152 then ((0x160001000000208ccc8151b600c06001001434678030020e80707f089f9c0000205e0000085501600002803000014000330040380080003a00c0180d03405c0081c02200b0400d0d420c00802092ae40100605c0184d800 : ℕ) >>> (11*j)) % 2048 else ((0x440303f0090246ec0080600a7480028725802c0300000803c0200a2400bc0a08e020bdc0083600a64000800004a000c03600e01ca48011d6008038030140000200200c0000480000601400800006008f16bb0020500c017 : ℕ) >>> (11*j)) % 2048)) else (if k<155 then (if k<154 then ((0x2496c0400700200c0a87e09c0000e80000400c0000029c000000820100034000100221c5c00000205c0101215e006730589381c80100a04000c140010000040881200a014081fe0099580090600c0040382200d6418a036 : ℕ) >>> (11*j)) % 2048 else ((0xc01e00000302503459f00000000000002759900802b00200200117e00742700001900401201004d00207054d00000c0000027f500803a00300100000a01600200109d04c00301700000802c89100403200300401000b00400118603419c00c : ℕ) >>> (12*j)) % 4096) else (if k<156 then ((0x1600000300500e0455c000202303386b3c85b500403201204203535b02b7ca3de0d10000000020040130010054c800200300200419f4730200014f30030210000260010020026fc00100100f54303500106500200101300200001e018012113 : ℕ) >>> (12*j)) % 4096 else ((0x2e0017e8020060140783403400400439288008002a7a7c0640000200400bd030a00e0040453f000058cb2f0084034010000004810281001a0180b0020320180229000b198000000060540080101a00c0080100000400804 : ℕ) >>> (11*j)) % 2048))) else (if k<161 then (if k<159 then (if k<158 then ((0x100000000000005600086300002700600000300300922d00001500100500200000200200223600300001300000700100b0030010020041ad01c00000101200302401f02800769500000300005501700600100000427e00b3c600900c01a018 : ℕ) >>> (12*j)) % 4096 else ((0x3aa0000074f003801000200500105902d0e100d00085263705f05500701e0fc05300100100228d00100f0030030320080031450130010b000001b0040140430030007b600400b666046002017004002000001010807008024000002000008000 : ℕ) >>> (12*j)) % 4096) else (if k<160 then ((0x1400c030080e20000000d023ea818edb12e00c0000a0001dc0180c000030220000520203c80200e6b40000200220c028db016008010160120a4d180b0000040086a0bc654040b6006004012ee7e69780100500801801866 : ℕ) >>> (11*j)) % 2048 else ((0x44605c0600041b9901100c00000402756000360ada7d00003c01c9f0000000407700d5580000a01003c0000100603c0e0350160080480500401802001004012898a96c40058f811eff6a40003d02416007000276008af000 : ℕ) >>> (11*j)) % 2048)) else (if k<163 then (if k<162 then ((0x201c0003400800000d3402c02c008460c00500000a01204c0f4e300207c7a02100cb040f0c43d403800004016055578000580001a8001b001c0382c0740022fae5022124030040080080000300c00c0000200400049606 : ℕ) >>> (11*j)) % 2048 else ((0x33200200201700400000700601b2ec00000103000000332d6b90bd0000110040000080060030020eb00200359702100b36b0020020da00500001107f00400901400200000000101b04100100b00a00984100000200c00000200000a0042bd458 : ℕ) >>> (12*j)) % 4096) else (if k<164 then ((0x19a2f001828004044a116200850802815300305f600d006bf98b96c372000019ac0059c40300102204c01022014024008b1eec348000020100100081301030c050ad0000d80180209e178000030b6008028080220049b330 : ℕ) >>> (11*j)) % 2048 else ((0x1ac08809fe8638230610040640280b00f4040ac850340040b800000000080220040040280eede8a00b0030051d00180401592c0100000e00400ab70180100f9a40280240400b0dc039020ff1fd6c00780201481814800 : ℕ) >>> (11*j)) % 2048)))) else (if k<172 then (if k<168 then (if k<166 then ((0x300000500038452e87700513100003903e00000003700600700900d5700000040041ce00157f00000200300145649e0ac66202e00300d3bb00c00000b00100d6fa00400c00345700300400908b00300000000400e000000003006013005007 : ℕ) >>> (12*j)) % 4096 else (if k<167 then ((0xe8e0117000005a4d82c00305c00002a9900a0a00201e00401402000004018018350ca00017840004000468020040047247c0022900c8020e40470f06800a0083d82b0063800180000800347188000078de7db00000402000 : ℕ) >>> (11*j)) % 2048 else ((0xe00701b05034f0010020034c30ab0103d403600000210100c01455701100000500000000022b00000400000900000200000300302c00e00001800509600202700900300000402c0720050d64630510010df00a833019003014000000010001 : ℕ) >>> (12*j)) % 4096)) else (if k<170 then (if k<169 then ((0xb0120610080070000005770030011b506c00503300700b0042490911850033820620021c403f00879888b00003801101506103d0040041a80003fc15800501816100053b0020050040000025480030a30600010014d500300d2ca3180050f3 : ℕ) >>> (12*j)) % 4096 else ((0x403c040b002006011801000ea417e5d003a340501e972018082efd040880dbe102600000802002004020270004000080100400800003034ae07880200016c0280a00200409f5f0020356b01b0020040203f000e8400806 : ℕ) >>> (11*j)) % 2048) else (if k<171 then ((0x300d00e00900273401842900002b61765203500e00000400a0480040170050240010151920000490020224400f81130040023ce0008044345e902f5b202b00300100186d36805d0028220da0010050de0050191180380ad00022c46700205c : ℕ) >>> (12*j)) % 4096 else ((0x4008020080fc3c8000240100280633000c0281d01c72c1b80000a0000e8000040400281d0040000455b10383da60070e602c50003002004010321ee00004f2d000088018b1a8e02a7680006f84c0000103e00000001 : ℕ) >>> (11*j)) % 2048))) else (if k<176 then (if k<174 then (if k<173 then ((0x15983dd00201f01902000400000002f2400012b40000006203d90020011f100600100002204a00400a00740a00900131c0480000010000040050050640030028610010211570790180003940010090015df0021be48f0b40004570090362f2 : ℕ) >>> (12*j)) % 4096 else ((0x800fb20190040040580200a03e1700000613800b5179400017803090018302a500a00803854014048d3e9e0080f804fb30100cc0f005e100245480a00603c0d002004004190000fc4a801018004019cb8180021e802068 : ℕ) >>> (11*j)) % 2048) else (if k<175 then ((0xb000278e0096e202d00d83c00056c00978929a54070f00100401005700500400001600000000282a06200c74800500002a06d00800200301034900105d0540050010000014e401c0020830a600504d00000200600101308b00d0050c4139003 : ℕ) >>> (12*j)) % 4096 else ((0x83f6b50273ff00600001509600201800101d02300a00f59400600f0051420153dc00100300a11700000035300100500639600000800300001a0097ae00074200a02500b27500700000600200000a6bf0094c90100080210060081050d3015030 : ℕ) >>> (12*j)) % 4096)) else (if k<178 then (if k<177 then ((0x100019600160200d84b00b0df00001e00100027261d00f0000020138867d50080001b000100062802300134f03100800101146c00000000323510102e0060130060080a004d2f40010050030020d100200507e00b002000008002005018 : ℕ) >>> (12*j)) % 4096 else ((0xcb1040040010048151726cc06060c6b202400902501a00a00002c01100200600000006102405c0000017cc00100014501b00e6340240b94c200200100e00a08501d00301414b02924f03900100a07302d0020057860000855f300107d014003 : ℕ) >>> (12*j)) % 4096) else (if k<179 then ((0x1986100102100c00000052004c22d316e0120080080c07a01c07fdf42ad140180200602001003004020168010460a00080103c0c40c02600b3440080001c1f81a80105a00002808000003a88060000040980c06801412000 : ℕ) >>> (11*j)) % 2048 else ((0x700300464d01003e0050010010010171a900101500001400100100000900247d07a7fe4550000894ee00300200300000104b00002401102500300100722500200000600c00300a00000000900101f000834032004059001002000005004 : ℕ) >>> (12*j)) % 4096)))))) else (if k<210 then (if k<195 then (if k<187 then (if k<183 then (if k<181 then ((0x100087500a0260a44d800d1813403805016070048010e8000018000180001180703a000018010440000381200b8cb6300201e0483600b0020940d0009d2080110000101140281001a0080380107c0040000500202c00806 : ℕ) >>> (11*j)) % 2048 else (if k<182 then ((0x180281329c0b40180001600003005018008548ff03e07400005042118008000018e00081e0109fc0080b0020000180800009c7b000058110018020321600480c05f10400807001560018001e603000ecf49c000c1805 : ℕ) >>> (11*j)) % 2048 else ((0x4060030150000043600a00c08403f66109dd40108400200019c5d0261d80800400c1ac0f00d00a0880280000c00c0600203a0046f145002008333fd0002f005800010034000030060080289103269c0100100e62c00002 : ℕ) >>> (11*j)) % 2048)) else (if k<185 then (if k<184 then ((0x20001d880800200000807004004008000000041b01d003be00a8010006ec000030560800300088c02a7c82f0000240073500e0000080f00200c05800014134b38012500879600005c04c1903a440041f200500406800846 : ℕ) >>> (11*j)) % 2048 else ((0x25ad0660000080020000397ce00700f1010040010010030a60016c202201700000067d00502200404a04d00500900175b35c00101a1b405001003c0d700501502c00100800201f00300400f00302637901765c887001007022169781000000 : ℕ) >>> (12*j)) % 4096) else (if k<186 then ((0x300147f00000c05603400052700000078c0008640b300105220007601900200b00300000308e07600d11e0070000000161d50000090000020000040008400011e700801100100700001303500103f0d90200630055bf009001808000039006 : ℕ) >>> (12*j)) % 4096 else ((0xe0f00700f0f3e840901300b0941a80107014ab901400001439001096000010009ce3f42980c0040580280e0185b803002004084030000200bdca89a00200402801010010008050007cc268ca0020078980700000801806 : ℕ) >>> (11*j)) % 2048))) else (if k<191 then (if k<189 then (if k<188 then ((0x80007e01501a0023007735e04000829001670040040063871e64f11e008aa0000040040b002fd40081409d00401403002009bc00081311c4181a00200003c06002cee040000006cc0626520f0024540181a00000007004 : ℕ) >>> (11*j)) % 2048 else ((0x6200180019800210b220071de02c0480005a00c00001b0608c075bd00200c0080b00601c0083c0540340404203d690128400a4000aa0050060000080501a2c400be203600c6c9a6092000010600031500000c0056e40605c : ℕ) >>> (11*j)) % 2048) else (if k<190 then ((0x37c00186500602c1c973100100300701813100100b1150000020030010002b700400510e7110080010010000000001f80730010c300000b01100b01a00400701300d03500300500167600000500277005e0000010030d500500e02a00000d008 : ℕ) >>> (12*j)) % 4096 else ((0x201004809010112ff83907219803805036010010021f406c000caf24118002e80ce004020050a20200d805004241c7a2e79201c0208902c0140501a01601a0900000000ba300578000c2b0190000000200002a00e28800 : ℕ) >>> (11*j)) % 2048)) else (if k<193 then (if k<192 then ((0x26340680800a0040648e0120180101abac028080011660f019804948004008030040280f00000400400890016000090021a805f858030004680180324c020008190160000080f000028060010060180400101602000881 : ℕ) >>> (11*j)) % 2048 else ((0x8040668154aa039937fa0178bc2c801004004000551b0000f7803008097420d9044040090190340040325000c004019411340080180800000c0000208400001002f3a0040000000e01c028050dc8f8096d600000000036 : ℕ) >>> (11*j)) % 2048) else (if k<194 then ((0x1840500100800100200d00000700102e0000016450040754727f20000178530017c600000c0000010070480070151f600001900505307700762e00700200307f00000943f00b416000001002001407009002058004000015004757000007 : ℕ) >>> (12*j)) % 4096 else ((0xd03f82601100100200605e01a00410000043800301300500a0c400a0140031af00000100e00400a0004cb00400201d00200600e00000700311400000800800100a0006680030050300030200070e139004c00b00679c05300700125c009004 : ℕ) >>> (12*j)) % 4096)))) else (if k<202 then (if k<198 then (if k<196 then ((0x2000010d900000c11815735c800000900201c00001001af00080905eb18000b6008000000189320041700b003310890070168ec0200000204c088030040040d0300155b4040024f8003e58070060108100b00000002805 : ℕ) >>> (11*j)) % 2048 else (if k<197 then ((0x760141980210000c00001cf20780280a00001c1a0030320400001a0000084c33c0060bc01900d060180575d00800a3f0010000040100a0040b9fa8010080e403b4b9fe08c00dc40137b0015e701cd4c438008c40c001007 : ℕ) >>> (11*j)) % 2048 else ((0x5890061e900620100500702100400000e76500100600056a00100100012548302200500100304f00c00152c00002518d0000020020030070002630ea00000300600402500f72300087900500100300900400702201800400000000200200100d : ℕ) >>> (12*j)) % 4096)) else (if k<200 then (if k<199 then ((0xa0040e00eac1c6c0200431892c0481b0020001e0000020000600003e00c8887101815c010020140000302806400c008190020000000200bd798b006004003ae0020180040300c00c2280980200001c0080803e00526002 : ℕ) >>> (11*j)) % 2048 else ((0x9e90e800700a0140000008e00400000fba00403dda0016f80100fe7c0204b000002000000020000007c06400005c01800ff6004000150080082b82303d42b4d80b007cd80080026a000000060021b00001c018000059cd : ℕ) >>> (11*j)) % 2048) else (if k<201 then ((0x20000580100a014045e10020140003a044006e780c07a00d55c5207004058c28668004b08140060280180a01c0180011701c0200d0020160940001101200187a5b0003340001d0aa09c008030060040001401e00819008 : ℕ) >>> (11*j)) % 2048 else ((0x10ab57000f3e004000040044640a8e800a044048030020000000d00000c1d000a1c0082b00d00600016800013ddc06856000000070500040001e00b002185ef80000c0100180000a0b80103801271c0380b00800e2c001 : ℕ) >>> (11*j)) % 2048))) else (if k<206 then (if k<204 then (if k<203 then ((0x4a28f694b00e1f8000030000580080001600c008048a60fc003d50a000c0089d092198010130200003000001e008008210f200c030020020042000600403401014000870018150300384003f11c0d00000a00200812006 : ℕ) >>> (11*j)) % 2048 else ((0x20040000500e03003028bee000001ba01201c9c8035dc000040201e52c0d600101601c0000300c000011c029d9a8028010080080300022e000000020120080300302a0040000400a04c0b2d20080002900e00600802a61 : ℕ) >>> (11*j)) % 2048) else (if k<205 then ((0xac2000000180042980081500c000038000000340880001401400003002018000420040554486b00400c0080280400ea2de600800801007001c49870000c2000000260161c00380002c2bc0000b00c0023c80200345001040 : ℕ) >>> (11*j)) % 2048 else ((0x820040683300009c6280900400c000030040000300000000b8000b00600c4680f7ca2180000d00401c0a806018171580000101b40101b000018078890160000180007e00b068010143300281f0095980082c19200014d85 : ℕ) >>> (11*j)) % 2048)) else (if k<208 then (if k<207 then ((0xfe00801801004000000398660040100200000c19801f280040000d01c5040180000c0100b80050c00c7b86401400005815064e280168702e31b620080000039e1b0005eb7a580500e0000300406c054010011e404001bb4 : ℕ) >>> (11*j)) % 2048 else ((0x40f0288020160002d80502824c01a19f3600002000e0400c0000705400c00ac300062c008000a20ac000000000000086f00003c0300000058c0000500a008690000000200100008600c3f0020160374580a05400011a18 : ℕ) >>> (11*j)) % 2048) else (if k<209 then ((0x625400200200200200356d0015f90040060020030000021bf10a0060010170030225fc0f700000c0030060250000041b700200a00100b0076b100387500000100200318e15d00232201682976000800800500000400901001800b001032002 : ℕ) >>> (12*j)) % 4096 else ((0x5c200500302300202900367400350700a0020040060b300700000500700000000480f0e818e00000857500701f00202d0030010000033f10065220010010110037e400100227000c03300000100600012b81348b0020010007c200148317001c : ℕ) >>> (12*j)) % 4096))))) else (if k<225 then (if k<217 then (if k<213 then (if k<211 then ((0x21b8c483320c018028350500300100102e0037700103600e8c00b0080000787600c0a81800100a00c358045aa014020050000140180500211400be347800001c4001c004000060060040100a0640c002dca0240100481b : ℕ) >>> (11*j)) % 2048 else (if k<212 then ((0x801502104300600000300002106800400801483964c00100800400c03d06f00301307101f0010020e20031ff00106800201b02900101300505d01f02c00b2160030000052db00064300615e00107c00000c11e01400614800400400f009001 : ℕ) >>> (12*j)) % 4096 else ((0x98018020300080000300400c06001051bff4cc24000014018090000140000583403c0981401200c1081201a0097c8040080280180300e000008040560040a00126d714008054960040280700e018000071020000601d : ℕ) >>> (11*j)) % 2048)) else (if k<215 then (if k<214 then ((0x2002a02211800000900501a00001900603c23824100000100f00000400600701600001300005400000301400362201b00200000082c00a00000600844902a0190c100901a00400203864e00000000006162c02b00158100106400101b615000 : ℕ) >>> (12*j)) % 4096 else ((0xe0010010060075500166e000010100140000000400200807016002000028428f400c00800001cdc0300209c554050030040480100304c0240100002c05c023f20100f4004f505fbac0082c008010008020760000180c : ℕ) >>> (11*j)) % 2048) else (if k<216 then ((0x100a7170020030060011ae00f85100034400d00800a00800b00400100000a2ac61400d00d6a81aa09300200a00000b7cf1250070be05b01406d00d05505700101501000f00100135602d00800b53505b1be00000971f00566001800e002 : ℕ) >>> (12*j)) % 4096 else ((0x16168012c5eb20007105ccca284048120475ac0e80200c04c0180e00a00404002fa203c01005022028000050140201d81d0820040088b059f84000070043c0200040621648881a00000005a160000045680e6a004806098 : ℕ) >>> (11*j)) % 2048))) else (if k<221 then (if k<219 then (if k<218 then ((0x5320050010027e002703254600400d3ad00006400201300100102800009b00121e0000000010020050063f900700100000400300a00400400d0050850010030030000951a00fc00700a00400702100201c84402900676a00200000000201f001 : ℕ) >>> (12*j)) % 4096 else ((0xc300200310301f15005800e380101000500c0040600700601400002d9c008008010080880500200c054030041680040f00100200c0081109408000000000000039b100c50173811000024038030001d80000400400c0081a : ℕ) >>> (11*j)) % 2048) else (if k<220 then ((0x1c0dc1782c044048078030020a00837e02bdf8008430a000c020030021c800001002848008330060100807e76a0058c000010000350000aa000020054d66800b0170020f8047d30020a09c0110140200180500000400005 : ℕ) >>> (11*j)) % 2048 else ((0x1a000010820240070580000e0003b00030e008006817640001e85805400efd800a96015fe007002118000010040ac000040080081102a3460200880a00a010058250023f4010fa01918800003058004b4809005e4c0b724 : ℕ) >>> (11*j)) % 2048)) else (if k<223 then (if k<222 then ((0x60000580106a00c0880288a008028b70066e20caae00c004008010200000000500a0244580392001d5c8010860180580b16c058110bf000024068040032e80581e00006c0680400a00c014f20afb6000000d0c1b802801 : ℕ) >>> (11*j)) % 2048 else ((0x2200849009006e30000000420e46d00f63c02c0605b00a0080000500500c0400900e3500383600817c008010240d80100374007c1dcd247a0140680009600c08003007bf80a800da20707601702e0000623700400400a6e : ℕ) >>> (11*j)) % 2048) else (if k<224 then ((0x2300500f80304d06511b00509300200100101000116400271611200401200a01400500200000400201a09100204603a63901c00400829e00800536a00000000400f00518c7e900000005f0650056040a84dc12f00e03308500e00b0010ac129 : ℕ) >>> (12*j)) % 4096 else ((0x4a100043800800a01e0161db0000020000048120410010040002aa05402e00503400268801c09904001a01e00300702902a0000d20031cb00d00700001110d02e01b7386e30000250020020887d86f47830b500b00b02f0001360bc00563f741 : ℕ) >>> (12*j)) % 4096)))) else (if k<233 then (if k<229 then (if k<227 then (if k<226 then ((0x1a40040083a01005c77805002008018010000a80080015c00c0080300c00c608080100580c8570ba0080000207201c00c3c00406c008256e12ee834bf02802800808000055a000800203c7880000400000a160000106a0a5 : ℕ) >>> (11*j)) % 2048 else ((0x3688020057860030700800e0110006b0020e402001874008010020dc0000280c044ed81e8010c818c00003d300003780a0040001481d00e064000dc01e1cc0e27700200400000002100010150042300857a0340440000c : ℕ) >>> (11*j)) % 2048) else (if k<228 then ((0x7c0000281d006004040026760080100001a0000481f000dda6c80c0004a0008770100180100800a0a8000024a60140780900002802803001b68020688860200080502e03400802032004d085300017c0e00300200c19809 : ℕ) >>> (11*j)) % 2048 else ((0x1c0000bf0058760016e100a00300904d00900201901a02a0010030150ba01d0000010020012c90040092730035790020050050057b84ec08700060500101d00700c00100600200211d00b01e0e810900c00000d00000100900101801200201b : ℕ) >>> (12*j)) % 4096)) else (if k<231 then (if k<230 then ((0x60002c36e01813c03f2e0a40100580a00400401002000028008010180080783401a00802000083410018030080181b00300614c0089300e018565e000e0040200905403d1100304007c0c80d0020001900200011000001 : ℕ) >>> (11*j)) % 2048 else ((0x1600101400108202300202100101e00100504802f16300c87c00200054d0074042d004900400003300823b02500100101f00285801d00101600000000100000600300e01f017005002017030020002001001001001020001004036827006055 : ℕ) >>> (12*j)) % 4096) else (if k<232 then ((0x300301500d70a0050080070350110e70160000010020710013b00270020ea01a00000102802403d00100003f00200600303100600a0510010080030060020190010d73ba00e02983d00133d27407e00600339e00503900500400207a19b015 : ℕ) >>> (12*j)) % 4096 else ((0x400c010004cc007a200201a0040400002800607cd61700180580500003c2037200600d3c80438a06c4e8040023842480009e0000419d00001c0403200a01400b8700336c0580200800c0080f022018040271c600000802 : ℕ) >>> (11*j)) % 2048))) else (if k<237 then (if k<235 then (if k<234 then ((0xca0a804805001d540007e0000041b804024014bc00503818c2106f00608c0b804001791ce94702a03c00000000000e9802757950000040020180300109d928620063fa5c4010010321c00200001805c06809d48008049ce : ℕ) >>> (11*j)) % 2048 else ((0x220040180c0040085b00304865805819002012a900941c018af9bb03a0a811829004000048170020136bea609c02813151526004918092c14b40a83a0020f407806db209c0100100000c6702200000800800e181040001f : ℕ) >>> (11*j)) % 2048) else (if k<236 then ((0x406c00900408100100500b06d00225600456900100100126d1900013cd02b01300902000500401b00303800932b2851e600000401101e00100600100500101200400535d00180900202100601a04b0970a50360100161cc00a01602701a025 : ℕ) >>> (12*j)) % 4096 else ((0x6e0784900400400c1406700200c00004001d600c801017c30020010300500180401606fd389d0020201a81f00200c1b002006000b6007000018028390020e4010000064580080f010008013a685a0040104a0060042340d : ℕ) >>> (11*j)) % 2048)) else (if k<239 then (if k<238 then ((0x3c1bc00a4202c0201000301801c0681100c0780200101b884008060a6018de07b0000080111f00000c018610170100101200413c0300500804002002005c500280003c0148780c0180141000000a01401afc0100001d802 : ℕ) >>> (11*j)) % 2048 else ((0x80000c0233857010a9000020100205001004000040600004013d70000705400014040041c00826030080380737d5e3e00f025371c80302403008021a0020140d1300201c0532801038010081936804 : ℕ) >>> (10*j)) % 1024) else (if k<240 then ((0xfb43415887f5b255625801390004f2005006061c480433400c01d31008000898160015d80002200400402f1806a019b8803c7c014008040e201c00006032000e080965c00800831010008020000420000002400e00c0b003 : ℕ) >>> (11*j)) % 2048 else ((0xc07a00000004600403902b00480600200700000200a0060010010934610000040190440001475b100200100206b00100c00500700100400100401800200400016f00318000301e00400700000100a : ℕ) >>> (12*j)) % 4096))))))))

private def factorAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<17 then (if k<8 then (if k<4 then (if k<2 then (if k<1 then ((0xa5cf6733799c9637198ac3e1b0780bede2ef74b95c6df69b1d8ac15fad566ad53a8d3a974aa2d12833f9c4da6b33994c2592993c9247218f47635178ac52250f8742e13088341600 : ℕ) >>> (9*j)) % 512 else ((0xb8eddb5ecfb16bdaceaba96a1a5693a3687a0e819de6b9a66597e5995e5192e418ee398ce2d88e1d82e097f5f77cdeb79ddf74dcf735c9705bb6ddb16bda568d996458d6157f5ed755bd675855d56d51 : ℕ) >>> (10*j)) % 1024) else (if k<3 then ((0x94727649c8b9031fe34c638bb15627c4988b10e1fc2d84f0960dc1981f02603bfd7f6fd5f8be57bef5de8bcb78eee5d9bad752e85cbb8f716dddb9b716dad7dadb596aad1d9eb3b66ecd595b2963ac4d82b015f2bd577ae7 : ℕ) >>> (11*j)) % 2048 else ((0xccb96f2ae53c9b92723e41c7b8bf15e23c3f85f08e0dc0f7eef9de7bb7756e8dcfb97726dfdb3b5b6aed3d9fb33656c9d8fb035deb2d5daaf54697d29a4f46e8bd15a2342e84d039ff3f675ce19ab33e66cc79832f658ca9 : ℕ) >>> (11*j)) % 2048)) else (if k<6 then (if k<5 then ((0x87186985f85d85985385184183f82982782382181580f7f77ed7eb7e17db7d37cf7cd7c97c37bb7b579f79d78d78b77977376175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f679 : ℕ) >>> (12*j)) % 4096 else ((0xa8ba85a81a7fa7ba75a6fa67a63a61a57a49a3da39a31a21a1fa139fd9f79f59ef9eb9e39d99c79ad9a99a399b98f98998597797195f95995594f94d94994393592f92b92592391d9079058f98f58ef8e98e18db8cb8c38bf8bd8ad8a589b883 : ℕ) >>> (12*j)) % 4096) else (if k<7 then ((0xd21d1fd13d0fd03d01cf1ce5ce3cc7cbbcb3c9dc95c89c77c73c61c5fc5bc41c31c2fc25c11c0bc07bfbbf5be9be1bddbcfbcbbb9bb7b99b93b8db7bb65b5db57b51b47b3fb23b1bb15b11b03af3af1ae7ae5ad9acfac1abdab5aabaa9a9fa93 : ℕ) >>> (12*j)) % 4096 else ((0xfbbfb5fb3fadfa7fa3fa1f95f7ff6bf67f5bf59f53f4ff4df47f43f31f29f0bef9eefeeded5ec3eb9eb7eb1e9be95e8fe7de71e5de59e4be3be2fe27e21e1de17e09dffdfdde7de5ddbdc9dc7dbddabda3d8dd8bd87d81d79d4fd3fd3dd2dd2b : ℕ) >>> (12*j)) % 4096))) else (if k<12 then (if k<10 then (if k<9 then ((0x9a2cd0e66f32d993cc6660f2df968cb0657f2b5959cabe52f273938c97e48f237918c8ae4532238fdc7d63cf1c38d3c66e3071698b1c57e2b31478a2c4e625b12787ec3ce1e30e7860c2c615f0a5851c24610f07b83cc1a607b039815c09601f0037fdbfa5fb2fd1 : ℕ) >>> (13*j)) % 8192 else ((0xb57da7ed27675b37d9b6cd3645b19d856c2760fb04d75eb8b5bbadad66eb2f583abed59eacb549aa1d4f6a6f52ba94d496a3f511a82d39e9c74d5a65d2f6963499a46d1be8d7459a26d11687742fa10d06e7e73eb9e1ceee75f39f9c9ce467173819b4cd9e6bb349 : ℕ) >>> (13*j)) % 8192) else (if k<11 then ((0xd17e8b7447a21d08e7b739f9b1cd1e547293945c98e4571fb8f5c75e3971bf8d9c68e31f1738a7c4ee1df0e3867c2ae10f077837c1ae07700f7ffbfadfcefd37e1beadf2ef7f7b9bcdde56ef7777baedc9ee4770fb84dbe6def6edb72db86db36d3b67db0ed7b6b5 : ℕ) >>> (13*j)) % 8192 else ((0xf27f927c7be25f09f81fc03ddbeebf6dfb67da7ed2f667b13d87ebdf5c7ac7d53ea5f4e7a47d21e8df3e79e7cc9e4cf237903c73e27f11787bc2de15f04f813befdecef4778bba7dc1edff6d7b59daaecef66fb31d97ec175ffaf3d64eac755baabd44e9a74a3a4d : ℕ) >>> (13*j)) % 8192)) else (if k<14 then (if k<13 then ((0x8d4632f8ca630b8c263038bb62e18a8e29189d6267898e22b882620387ee1f587a61e5871e1c186d61a1865e18585ce15984d60ff839e0e382c60ab828608981f6069817e04d80ce02d80a5fe77f85fd37ebdf9d7e65f757d9df4b7c3defd7bddeef7b75ecb7b1dec17ab5ea17a3de89 : ℕ) >>> (14*j)) % 16384 else ((0xa68698fa61e983a5a6965a3de8eda19e861a176851a0f6831a08681ba00e7ef9f8e7d19e6e7959dfe76b9d7e7539cde6ef9b2e6c99ace6ad9a0e681999663598a65f9973e59f965e58195ce50794064f7937e4d9935e485917e44190663e38f763c58ec63ad8e9e3958e3e36b8d8e353 : ℕ) >>> (14*j)) % 16384) else (if k<15 then ((0xc006fb3be96f75bc46f05bb4eecdba96e93ba16e7fb9bee5bb8fee37b8cee03b806da9b596d4db4eed1db386cdbb33ecb7b2cecadb24ec81b1dec59b15ec35b08ebfdafaebbdaea6b99ae5eb8dadbeb4bacfeb33abeeaf1abaeae3aae6a9daa5ea89aa0ea73a9aea5fa8be9f3a70e9ab : ℕ) >>> (14*j)) % 16384 else (if k<16 then ((0xe7bf9cde6cf99be5f796be49784bde3774fdc6f701dbdf6d1daef6afd9af63bd8c7611d8175efd7775c3d66758dd60757dd5c7551d45f4c9d29748bd117437d06f419cff73ebce8737fcde7373cdaf32fcbcf2d1cadf2a7c9af217c7ff1b1c64715dc50f121c3f70bfc257085c16f055 : ℕ) >>> (14*j)) % 16384 else ((0x8487087e103c1cb836f06ae0b2c0f981b702f605bc0b1810f0186015bff17f9afe2df9ebf377e16fbfdf64bec57d72fa85f2bbe237c3af73dee0bdb57b56f675ecbbd797aeaf50de8fbcdf797ef2d5e4bbc53789ef10de0bbbe37796ee6ddc4bb5f768aec8dd88bafd75caeb85d52ba6774b6e92dd0fba13 : ℕ) >>> (15*j)) % 32768))))) else (if k<26 then (if k<21 then (if k<19 then (if k<18 then ((0x96db2cee585cadb95872a3e53eca579473280e4efc99792c7251648fc90391df228644bc86b90631fee3a6c7398e5f1ca6382c6d38d9f1b26358c6a98d1b1916313c5f58bdf16ee2d7c5ad8b4715f62bbc5498a8314c627dc4d7897b1166229c44b88770ea61d2c39386af0ce619bc31f85e30b1615ac25b : ℕ) >>> (15*j)) % 32768 else ((0xb3b765eecaed94db237640ec78d8dfb17b6176c13d803afa75f46bc4d707ade75a3eb2ed633ac2f583ea09d39fa577490e913d21ba3eb478e8efd1b9a343463e891d10da1db4356850d09fa0a740a67e7cfb79f4b3db6774cecd9d6b38de70ecdfb9bc3375e6d8cd959aa334a668dccfd986730365f4cbb5 : ℕ) >>> (15*j)) % 32768) else (if k<20 then ((0xd857b0675afeb41d61fa77f4e9e9c1d32fa52748be90bd1c3a347462e8b1d0e3a00f3f2e751cdeb9a272f9e55fca9b9307246e485c8078faf1e0e377c4cb87370c5e11bc1777ecef88deafbd4b7a7ef39de69bc57775eee9dd67baab74f6e6edc51b8737026df9dbf1b7ab6e8edbcdb3db63f6c3ed42da2f : ℕ) >>> (15*j)) % 32768 else ((0x83b1835d835383418321815380bd804b803f80217f437ed37e9b7e917e797e477db77d8f7d757d597c1b7bef7bd37b7179937957793f7925787977cf770376df766f760f756b754d753d7525750773ab737f732172fd72f572ef72d972cd715d711570a5704f7033701f6fd36f8f6ef96ee36ebd6e336d7f6d256cfd6cb36c5b : ℕ) >>> (16*j)) % 65536)) else (if k<23 then (if k<22 then ((0xa58ba535a4e1a3c7a3a9a397a379a24da1fba1b7a0f1a0d99f8f9f739f619f2f9e8f9e3b9d979d319d019c2f9b639a4f99f198fb988197a596fb953994e7924791f991f391bd9199905390418ff98f1d8eeb8dd38cb18c478bfd8bf78b218ad78a3589b38909884387f787c787bb87a98771871d855184e38495848b843b83ed : ℕ) >>> (16*j)) % 65536 else ((0xc719c6cdc691c665c5a7c4f7c455c39dc37fc2a7c18dc18bc17bc12bc115c09bbee7be8dbcffbc45bb69bb43ba2bb9a1b91bb885b7cbb713b6efb6a5b69fb69bb66fb659b587b56fb4e3b3e3b3cbb31db2b7b053afcfaf6daee5ae59adffadf5acafacabac37abc5ab71aa4daa3baa35a9a3a8d7a88fa76fa70fa6d5a6bba65d : ℕ) >>> (16*j)) % 65536) else (if k<24 then ((0xf743f6dff607f5d1f5b7f551f47ff2b3f277f241f18df0cbf08feedfeed5edf5ed5becddec21eab3e801e747e6cbe6b7e545e521e43be2ffe2fde287e177e0d5e017dff1de97de5bdc85dbafdac9dabdda77da0bd855d77bd69dd591d513d4e7d315d1c3cfefcfcdcf9dcf89cf65ced7ce15cdf7cc61c9cbc881c7e1c775c731 : ℕ) >>> (16*j)) % 65536 else (if k<25 then ((0xa193d0c2e856b429fa125d024e80b33e379e85cf03677a33b799b63ccf366723337998b7cbc1659ef2b69942ec9cfe4b4324879113c850e41bf2095900ec7cce3ddb1d658deac6b9632eb187f8c13c534e244f0fb58786c3c1e1ba30d2d862dc2de6148308f5846cc1d4e0e1f06eb8339c17a609330079801fbfcbdfb0afc957de1be9b5f13ef82d : ℕ) >>> (17*j)) % 131072 else ((0xdebceef5776d3ba09db68ed4576833b22dd8c0eaf87516fa809d3f8e99af47739cdbcc7ae5eff235b8f9bc756e28c70ba3853bc263e11bf07738017bf9adfa5efc9f7bbdbd74de4b6ea276f9fb762db1eed21f68c1b2e3d94a6c717618fafbfd7caebb5f5a0fac0ed5c0eaadf5091a82fd3d1e96674a97a514d218e8f6746e9a367d17268a934545 : ℕ) >>> (17*j)) % 131072)))) else (if k<30 then (if k<28 then (if k<27 then ((0x8d6f634d18cd7e2f9f8b9f62bbf8ae5e261f894ae218d8836e1ca386e0619a785eae16af852461277841c60c6382f060a5b81a6e0533813ee03817fc65fcff7f21dfb017e7ddf8cd7df2df72d7d78df2d77ca85f0d57b825ec7f7a5dde8cb79a85e44b78c75e26578905de9f76d5ddb217610dd7a3751e5d36573ae5ce8b735bdcd2372635c8a7720d5c43970c3dc0d5 : ℕ) >>> (18*j)) % 262144 else ((0xc52cf0d49c33ef0cadc208707abc0e8efe2bbf7a6f02dbadb6ead5ba526e7b7b8fb6d763b5576d301b41e6cee7b284ec64db083ec1fbafbbeb777ab616a979a862ea12ba6e069a3da4fbe913da36ae82d99e7be79dd9e57e77e19de4e6f659a2d6663f9913664139832e5fc99459650799370e4d6992f8649d191a9e43cd8ff463f8d8fd663eeb8e69638e58dc663603 : ℕ) >>> (18*j)) % 262144) else (if k<29 then ((0x8faa71dcd6388fc6b078ce1f13ca6233bc32df8599b0a6b61407c23498370b0351e0459c01dd800aeffe85fc56bf7a97df8af856deaa1bcc2f768daec7c5d7ffbaf15754a2ea35dd3a2b9e6972962e46f5c5c6b8ad970d1ae195dc251b82f96e1bedbfbdb3f5b65d76b31ad4115a69db43d9686c6cee859b02b35516635ecba1d9544b2a3165096ca11593f2b26536494ec8f0d8e61b16fd : ℕ) >>> (19*j)) % 524288 else ((0xd44fba783f4cf2e9493d25cfa46c73d32e74b9cbf3795397264fe4a75c82538dd471b6ce30adc4ceb87c270e57e1c2dc323784cc7063ee0a1bc066f80afefcebdf8b7bc3ab76c26db3adae11b3373663b6c6e4d85afaf93b5da8eb551d6575a94575236ea063d3261a461b4582e8643d0bb7a11233f93e79a5cf2cd9bfa33648e69d0ccbd9972272d9364fbcc8a81913fb2252642d5c807d : ℕ) >>> (19*j)) % 524288)) else (if k<32 then (if k<31 then ((0xaac93aa1e9aa0cba82e7a704da5737a2155a1d9b9ec6b9e16b9d6099c0eb9b9c399641977db975419715f9677394b379361f9312b92afb922f991a5d8ffb78f0098cdef8c00b899838886187e53863f58609f8462b836ab8287981f3581cf580e73802a37f1517ebb97e8c57da4f7a1297a04579b3d778bb76b95766ed7650175c6775365752cf71f3b718b571663704ed6e1b56c5db6bbdb6a8c16a42f6a2c1 : ℕ) >>> (20*j)) % 1048576 else ((0xa28dfd0f75e843d33e7df9c356cde71665e2f2e78994ac0c9eace4f407214878e017c5a5be28fa713cdd86e94c2f5e616e870af75856efc27ef6105d307b197d913be04bded9a6f4f757a255bce47de2b5eed019756fcba05bdcfdc6e5c6772893b89fbdb5516da7956c713b62aedae052d67176904bb3a58d967ceca03364208b1c8bd805dabf54b5f021af7dfd724f2b92435c8d6ae3bbd69c42b22bb5886cabcc355b19eab5cf : ℕ) >>> (21*j)) % 2097152) else (if k<33 then ((0xb1d93eb0c93a801668e545a00f367fa639fbbae7b1a19b11de6873397d5de5eb89978dce5d63596af7e56fdb9393de4a60f917b4e44c138ef7e638fab8c3b961f9b586d3d61a14180da65f8a197c29ade4cdf78c515df50376a44dd6d71741a25cccb17233edc716771bbd5c2e4d7090fdb9f6b6d1805b3e4b69925d9dfdd654fd587d3b5f24757b27f5cd1dd695415a2e0d6513d59056563ee35837455b089559e2d543d354839d50ea753b7254c2fd : ℕ) >>> (22*j)) % 4194304 else (if k<34 then ((0x8442fb844291837e4b820c338054057fae9d7f60a97bf68b7b0341798bed7714b176708d7507397321516c762d66eba964bc0b60f5d75dad055bc0e15a927b59884757bcef52ea2552a56f51ab974eb06b4ced2b4c4d854c3dc94bb4bf491611490f45487d3b4614a3446f214376fb4264b74151a54114c740e46940908d405ed74028a53df8d93d42e53d27fd3cf72d3b46953b0b213a8fcd394ac937a147374b8d35faa3355ec734ac39327d6f31c25f2f76fb2ef5cb2db1cd2da8cb2d8947 : ℕ) >>> (24*j)) % 16777216 else ((0x31879f750949980873fc00f94dff5a8ae8589f70f784b705b25af539acd31f95bf974adbc15d40b4da9bfe4f49df28a399e3d17dcea8862ad : ℕ) >>> (25*j)) % 33554432))))))

private def candidate (n : ℕ) : ℕ :=
  let q := n / 4801
  let s := seedAt (n % 4801)
  factorAt (indexAt ((q % 15413 + (q / 15413 % 15412 + 1) * s) % 15413))

private def shortTrial (n : ℕ) : Bool := ([3, 5, 7] : List ℕ).any (W20CompositeOracle.properFactor n)

def isComposite (n : ℕ) : Bool := shortTrial n || W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have hh : shortTrial n = true ∨ W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases hh with h | h
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    exact W20CompositeOracle.properFactor_sound hd
  · exact W20CompositeOracle.properFactor_sound h

end W20ShortFactorDispatch

end

section

namespace FleetCertificate

def collectValidChildren {α β : Type*} (active valid : α → Bool) (child : α → β) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
      if active x then
        if valid x then (collectValidChildren active valid child xs).map
          (fun rest => child x :: rest)
        else none
      else collectValidChildren active valid child xs

theorem collectValidChildren_eq {α β : Type*} (active valid : α → Bool)
    (child : α → β) (xs : List α) :
    collectValidChildren active valid child xs =
      if xs.all (fun x => if active x then valid x else true) then
        some ((xs.filter active).map child) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases ha : active x <;> cases hv : valid x <;>
      cases ht : xs.all (fun y => if active y then valid y else true) <;>
      simp [collectValidChildren, List.all_cons, ha, hv, ih]

def childrenFused (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if stepGate s then
    collectValidChildren (choiceActive composite s) (choiceValid s)
      (fun c => c.child s) (rawChoices s)
  else none

theorem childrenFused_eq (composite : ℕ → Bool) (s : State) :
    childrenFused composite s = children composite s := by
  cases gate : stepGate s <;>
    simp [childrenFused, children, branchChecks, childList, gate, collectValidChildren_eq]

end FleetCertificate

end

section

namespace FleetCertificate

def forceChildNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceChildNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) :
    forceChildNat n k = k n := by
  cases n <;> rfl

def forceChildTokens {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | q :: qs, k => forceChildNat q (fun q' =>
      forceChildTokens qs (fun qs' => k (q' :: qs')))

theorem forceChildTokens_eq {α : Type*} (ps : List ℕ) (k : List ℕ → α) :
    forceChildTokens ps k = k ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons q qs ih =>
    simp only [forceChildTokens, forceChildNat_eq, ih]

def forceChildState {α : Type*} (s : State) (k : State → α) : α :=
  forceChildTokens s.tokens (fun ps => forceChildNat s.exponent (fun v =>
    forceChildNat s.lower (fun N => k ⟨ps, v, N⟩)))

theorem forceChildState_eq {α : Type*} (s : State) (k : State → α) :
    forceChildState s k = k s := by
  cases s with
  | mk ps v N => simp only [forceChildState, forceChildTokens_eq, forceChildNat_eq]

def forceChildStates {α : Type*} : List State → (List State → α) → α
  | [], k => k []
  | s :: ss, k => forceChildState s (fun s' =>
      forceChildStates ss (fun ss' => k (s' :: ss')))

theorem forceChildStates_eq {α : Type*} (ss : List State) (k : List State → α) :
    forceChildStates ss k = k ss := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih => simp only [forceChildStates, forceChildState_eq, ih]

def eagerChildrenWith (next : State → Option (List State)) (s : State) :
    Option (List State) :=
  match next s with
  | none => none
  | some cs => forceChildStates cs (fun cs' => some cs')

theorem eagerChildrenWith_eq (next : State → Option (List State)) (s : State) :
    eagerChildrenWith next s = next s := by
  cases h : next s with
  | none => simp only [eagerChildrenWith, h]
  | some cs => simp only [eagerChildrenWith, h, forceChildStates_eq]



end FleetCertificate

end

section

namespace FleetCertificate

private theorem bounded_any_eq_mem (a : ℕ) (xs : List ℕ) :
    xs.any (fun b => a == b) = true ↔ a ∈ xs := by
  constructor
  · intro h
    obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp h
    rw [LawfulBEq.eq_of_beq eq]
    exact hb
  · intro h
    exact List.any_eq_true.mpr ⟨a, h, by simp⟩

private theorem bounded_seen_eq (keep : ℕ → Bool) (a : ℕ)
    (hit : keep a = true) (xs : List ℕ) :
    (xs.filter keep).any (fun b => a == b) = xs.any (fun b => a == b) := by
  cases left : (xs.filter keep).any (fun b => a == b) with
  | true =>
    have member := (List.mem_filter.mp ((bounded_any_eq_mem _ _).mp left)).1
    exact ((bounded_any_eq_mem _ _).mpr member).symm
  | false =>
    cases right : xs.any (fun b => a == b) with
    | false => rfl
    | true =>
      have member := (bounded_any_eq_mem _ _).mp right
      have yes := (bounded_any_eq_mem a (xs.filter keep)).mpr
        (List.mem_filter.mpr ⟨member, hit⟩)
      rw [left] at yes
      contradiction

theorem bounded_eraseDups_filter (keep : ℕ → Bool) (xs : List ℕ) :
    (xs.filter keep).eraseDups = xs.eraseDups.filter keep := by
  have inv (as acc : List ℕ) :
      List.eraseDupsBy.loop (fun a b : ℕ => a == b) (as.filter keep) (acc.filter keep) =
      (List.eraseDupsBy.loop (fun a b : ℕ => a == b) as acc).filter keep := by
    induction as generalizing acc with
    | nil => simp only [List.filter_nil, List.eraseDupsBy.loop, List.filter_reverse]
    | cons a as ih =>
      cases hk : keep a with
      | true =>
        have same := bounded_seen_eq keep a hk acc
        cases seen : acc.any (fun b => a == b) with
        | true =>
          simpa only [List.filter_cons_of_pos hk, List.eraseDupsBy.loop, same, seen]
            using ih acc
        | false =>
          simpa only [List.filter_cons_of_pos hk, List.eraseDupsBy.loop, same, seen]
            using ih (a :: acc)
      | false =>
        have miss : ¬ keep a = true := by
          intro h
          rw [hk] at h
          contradiction
        cases seen : acc.any (fun b => a == b) with
        | true =>
          simpa only [List.filter_cons_of_neg miss, List.eraseDupsBy.loop, seen]
            using ih acc
        | false =>
          simpa only [List.filter_cons_of_neg miss, List.eraseDupsBy.loop, seen]
            using ih (a :: acc)
  exact inv xs []

private theorem bounded_flatMap_filter {α β : Type*} (keep : α → Bool)
    (f : α → List β) (vanish : ∀ a, keep a = false → f a = []) (xs : List α) :
    (xs.filter keep).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : keep a with
    | true => simp only [List.filter_cons_of_pos h, List.flatMap_cons, ih]
    | false =>
      have miss : ¬ keep a = true := by
        intro e
        rw [h] at e
        contradiction
      simp only [List.filter_cons_of_neg miss, List.flatMap_cons, vanish a h, List.nil_append, ih]

def boundedDivisorFit (U d : ℕ) : Bool := decide (d * 2 - 1 ≤ U)

theorem choiceRange_fails_first (d N U : ℕ) (miss : boundedDivisorFit U d = false) :
    choiceRange d N U exponentLimit 1 = [] := by
  have outside : ¬ d * 2 - 1 ≤ U := by
    intro inside
    have yes : boundedDivisorFit U d = true := decide_eq_true inside
    rw [miss] at yes
    contradiction
  change choiceRange d N U (59+1) 1 = []
  rw [choiceRange, if_neg (by simpa only [pow_one] using outside)]

def rawChoicesBounded (s : State) : List Choice :=
  let U := cutoff s
  (((divisorList s.tokens).filter (boundedDivisorFit U)).eraseDups).flatMap
    (fun d => choiceRange d s.lower U exponentLimit 1)

theorem rawChoicesBounded_eq (s : State) : rawChoicesBounded s = rawChoices s := by
  let U := cutoff s
  let ds := divisorList s.tokens
  let keep := boundedDivisorFit U
  let generate := fun d => choiceRange d s.lower U exponentLimit 1
  change ((ds.filter keep).eraseDups).flatMap generate = ds.eraseDups.flatMap generate
  exact (congrArg (fun zs : List ℕ => zs.flatMap generate)
    (bounded_eraseDups_filter keep ds)).trans
      (bounded_flatMap_filter keep generate
        (fun d missed => choiceRange_fails_first d s.lower U missed) ds.eraseDups)



end FleetCertificate

end

section

namespace FleetCertificate.ShortPureTable
open W20ShortFactorDispatch

def pureRepresentative (N : ℕ) : ℕ :=
  if N ≤ 3 then 0 else if N ≤ 7 then 4 else if N ≤ 31 then 8 else
  if N ≤ 127 then 32 else if N ≤ 8191 then 128 else
  if N ≤ 131071 then 8192 else if N ≤ 524287 then 131072 else
  if N ≤ 2147483647 then 524288 else 2147483648

def concretePureTable (N : ℕ) : ℕ :=
  if N ≤ 3 then 3494202089383865483683727 else
  if N ≤ 7 then 1747101044691932741841866 else
  if N ≤ 31 then 1310325783518949556381398 else
  if N ≤ 127 then 1228430422049015209107560 else
  if N ≤ 8191 then 1209236196704499346465254 else
  if N ≤ 131071 then 1208940973023663287054494 else
  if N ≤ 524287 then 1208930431894922497579682 else
  if N ≤ 2147483647 then 1208925820191309617168542 else
  1208925819614629176803329

theorem roundedPure_congr_threshold (composite : ℕ → Bool) (N M : ℕ)
    (same : ∀ a ∈ smallPureExponents, N ≤ 2^a-1 ↔ M ≤ 2^a-1) :
    roundedPure composite N = roundedPure composite M := by
  have equalFilter (xs : List ℕ)
      (agree : ∀ a ∈ xs, N ≤ 2^a-1 ↔ M ≤ 2^a-1) :
      xs.filter (fun a => decide (N ≤ 2^a-1)) =
      xs.filter (fun a => decide (M ≤ 2^a-1)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have head := agree a List.mem_cons_self
      have tail : ∀ x ∈ xs, N ≤ 2^x-1 ↔ M ≤ 2^x-1 :=
        fun x hx => agree x (List.mem_cons_of_mem _ hx)
      have tail_eq := ih tail
      by_cases hit : N ≤ 2^a-1
      · have left := decide_eq_true hit
        have right := decide_eq_true (head.mp hit)
        rw [List.filter_cons_of_pos (p := fun i => decide (N ≤ 2^i-1)) left,
            List.filter_cons_of_pos (p := fun i => decide (M ≤ 2^i-1)) right, tail_eq]
      · have left : ¬ decide (N ≤ 2^a-1) = true := fun h => hit (of_decide_eq_true h)
        have right : ¬ decide (M ≤ 2^a-1) = true := fun h => hit (head.mpr (of_decide_eq_true h))
        rw [List.filter_cons_of_neg (p := fun i => decide (N ≤ 2^i-1)) left,
            List.filter_cons_of_neg (p := fun i => decide (M ≤ 2^i-1)) right, tail_eq]
  have eq : roundedPureFinite composite N = roundedPureFinite composite M := by
    unfold roundedPureFinite
    rw [equalFilter smallPureExponents same]
  exact congrArg (fun x => ceilDiv (x * roundedPureTail) scale) eq

theorem pureRepresentative_preserves (N a : ℕ) (ha : a ∈ smallPureExponents) :
    N ≤ 2^a-1 ↔ pureRepresentative N ≤ 2^a-1 := by
  simp [smallPureExponents] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Nat.reducePow, Nat.reduceSub] <;>
    unfold pureRepresentative <;> split_ifs <;> omega

private theorem pureEntry0 : roundedPure isComposite 0 = 3494202089383865483683727 := by decide +kernel
private theorem pureEntry1 : roundedPure isComposite 4 = 1747101044691932741841866 := by decide +kernel
private theorem pureEntry2 : roundedPure isComposite 8 = 1310325783518949556381398 := by decide +kernel
private theorem pureEntry3 : roundedPure isComposite 32 = 1228430422049015209107560 := by decide +kernel
private theorem pureEntry4 : roundedPure isComposite 128 = 1209236196704499346465254 := by decide +kernel
private theorem pureEntry5 : roundedPure isComposite 8192 = 1208940973023663287054494 := by decide +kernel
private theorem pureEntry6 : roundedPure isComposite 131072 = 1208930431894922497579682 := by decide +kernel
private theorem pureEntry7 : roundedPure isComposite 524288 = 1208925820191309617168542 := by decide +kernel
private theorem pureEntry8 : roundedPure isComposite 2147483648 = 1208925819614629176803329 := by decide +kernel

theorem roundedPure_eq_concretePureTable (N : ℕ) :
    roundedPure isComposite N = concretePureTable N := by
  rw [roundedPure_congr_threshold isComposite N (pureRepresentative N)
    (pureRepresentative_preserves N)]
  by_cases h0 : N ≤ 3
  · simpa only [pureRepresentative, concretePureTable, if_pos h0] using pureEntry0
  by_cases h1 : N ≤ 7
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_pos h1] using pureEntry1
  by_cases h2 : N ≤ 31
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_pos h2] using pureEntry2
  by_cases h3 : N ≤ 127
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_pos h3] using pureEntry3
  by_cases h4 : N ≤ 8191
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4] using pureEntry4
  by_cases h5 : N ≤ 131071
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] using pureEntry5
  by_cases h6 : N ≤ 524287
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6] using pureEntry6
  by_cases h7 : N ≤ 2147483647
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7] using pureEntry7
  simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7] using pureEntry8



end FleetCertificate.ShortPureTable

end

section

namespace FleetCertificate.SharedPrice

private theorem scan_raise_same (f g : ℕ → Bool)
    (cover : ∀ i, f i = true → g i = true) :
    ∀ fuel start, (g (scan f fuel start) = true → f (scan f fuel start) = true) →
      scan g fuel start = scan f fuel start := by
  intro fuel
  induction fuel with
  | zero => intro start h; rfl
  | succ fuel ih =>
    intro start hs
    by_cases h : f start = true
    · have hg := cover start h
      simp only [scan, h, hg, if_true] at hs ⊢
      exact ih (start+1) hs
    · have hf : f start = false := by cases e : f start <;> simp_all
      simp only [scan, hf, Bool.false_eq_true, if_false] at hs ⊢
      have hg : g start = false := by cases e : g start <;> simp_all
      simp [hg]

theorem floor_eq_in_interval (bad : ℕ → Bool) (q lo n : ℕ) (order : lo ≤ n)
    (fits : n ≤ dyadicFloor bad q lo) : dyadicFloor bad q n = dyadicFloor bad q lo := by
  let e : ℕ → ℕ → Bool := fun k i => decide (q * 2^i - 1 < k) ||
    (decide (q * 2^i - 1 < scanLimit) && bad (q * 2^i - 1))
  have h : ∀ i, e lo i = true → e n i = true := by
    intro i hi
    simp only [e, Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
    exact hi.imp (fun h => lt_of_lt_of_le h order) id
  have hgood : ¬ q * 2^(scan (e lo) 100 1) - 1 < n := Nat.not_lt.mpr fits
  have hstop : e n (scan (e lo) 100 1) = true → e lo (scan (e lo) 100 1) = true := by
    intro hit
    simp only [e, Bool.or_eq_true, decide_eq_true_eq] at hit ⊢
    exact Or.inr (hit.resolve_left hgood)
  exact congrArg (fun a : ℕ => q * 2^a - 1) (scan_raise_same (e lo) (e n) h 100 1 hstop)

structure PriceBand where
  low : ℕ
  high : ℕ
  price : ℕ

private def bandValid (bad : ℕ → Bool) (q : ℕ) (b : PriceBand) : Bool :=
  decide (dyadicFloor bad q b.low = b.high ∧ roundedCharge bad b.high = b.price)

private def pickBand (n : ℕ) : List PriceBand → Option ℕ
  | [] => none
  | b :: rest => if b.low ≤ n ∧ n ≤ b.high then some b.price else pickBand n rest

private theorem pickBand_ok (bad : ℕ → Bool) (q n v : ℕ) (bands : List PriceBand)
    (valid : bands.all (bandValid bad q) = true) (found : pickBand n bands = some v) :
    roundedCharge bad (dyadicFloor bad q n) = v := by
  induction bands with
  | nil => simp [pickBand] at found
  | cons b rest ih =>
    have both : bandValid bad q b = true ∧ rest.all (bandValid bad q) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using valid
    by_cases h : b.low ≤ n ∧ n ≤ b.high
    · have hv : b.price = v := Option.some.inj (by simpa only [pickBand, if_pos h] using found)
      have val : dyadicFloor bad q b.low = b.high ∧ roundedCharge bad b.high = b.price :=
        of_decide_eq_true both.1
      rw [floor_eq_in_interval bad q b.low n h.1 (h.2.trans (le_of_eq val.1.symm)), val.1, val.2, hv]
    · exact ih both.2 (by simpa only [pickBand, if_neg h] using found)

inductive PriceTree where
  | nil
  | node (q : ℕ) (bands : List PriceBand) (left right : PriceTree)

def treeValid (bad : ℕ → Bool) : PriceTree → Bool
  | .nil => true
  | .node k bands l r => bands.all (bandValid bad k) && treeValid bad l && treeValid bad r

def query (q n : ℕ) : PriceTree → Option ℕ
  | .nil => none
  | .node k bands l r => if q < k then query q n l else if k < q then query q n r else pickBand n bands

theorem query_ok (bad : ℕ → Bool) (q n v : ℕ) (t : PriceTree)
    (valid : treeValid bad t = true) (found : query q n t = some v) :
    roundedCharge bad (dyadicFloor bad q n) = v := by
  induction t with
  | nil => simp [query] at found
  | node k bands l r il ir =>
    simp only [treeValid, Bool.and_eq_true] at valid
    by_cases h : q < k
    · exact il valid.1.2 (by simpa only [query, if_pos h] using found)
    · by_cases h' : k < q
      · exact ir valid.2 (by simpa only [query, if_neg h, if_pos h'] using found)
      · have eq : q = k := by omega
        subst k
        exact pickBand_ok bad q n v bands valid.1.1 (by simpa only [query, if_neg h, if_neg h'] using found)

def cached (bad : ℕ → Bool) (t : PriceTree) (q n : ℕ) : ℕ :=
  match query q n t with
  | some v => v
  | none => roundedCharge bad (dyadicFloor bad q n)

theorem cached_eq (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true) (q n : ℕ) :
    cached bad t q n = roundedCharge bad (dyadicFloor bad q n) := by
  unfold cached
  cases h : query q n t with
  | none => rfl
  | some v => exact (query_ok bad q n v t valid h).symm

def cachedLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let W := fun q => max (cached bad t q s.lower - scale) (ceilDiv scale (linearLower s.lower m q - 1))
  let combined := ceilDiv (linearRounded s.tokens W * roundedPure bad s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

theorem cachedLeaf_eq (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true) (s : State) :
    cachedLeaf bad t s = leafOKLinearDirect bad s := by
  simp only [cachedLeaf, cached_eq bad t valid, leafOKLinearDirect]
  rfl

end FleetCertificate.SharedPrice

end

section

namespace FleetCertificate

/-- Reuse the same cutoff recursively. A positive token contributes only suffix
    values d≤L/p; in particular, no new product p*d greater than L is formed.
    Keep the exclude branch before the include branch exactly as divisorList. -/
def truncatedDivisors (L : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ L then [1] else []
  | p :: ps => forceChildTokens (truncatedDivisors L ps) (fun kept =>
      if p = 0 then kept ++ List.replicate (2 ^ ps.length) 0
      else if L < p ∧ 0 ∉ ps then kept
      else kept ++ ((kept.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d)))

private theorem truncated_divisor_count (ps : List ℕ) : (divisorList ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [divisorList, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

private theorem truncated_positive {ps : List ℕ} (nz : 0 ∉ ps) {d : ℕ}
    (member : d ∈ divisorList ps) : 0 < d := by
  induction ps generalizing d with
  | nil =>
    have e : d = 1 := by simpa [divisorList] using member
    omega
  | cons p ps ih =>
    have pp : 0 < p := Nat.pos_of_ne_zero (fun h => nz (by simp [h]))
    have tail : 0 ∉ ps := fun h => nz (List.mem_cons_of_mem p h)
    rcases List.mem_append.mp member with left | right
    · exact ih tail left
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp right
      exact Nat.mul_pos pp (ih tail hq)

private theorem truncated_tighter (xs : List ℕ) (L k : ℕ) (h : k ≤ L) :
    (xs.filter (fun d => decide (d ≤ L))).filter (fun d => decide (d ≤ k)) =
      xs.filter (fun d => decide (d ≤ k)) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    by_cases small : d ≤ k
    · have big := small.trans h
      simp [small, big, ih]
    · by_cases big : d ≤ L <;> simp [small, big, ih]

private theorem truncated_map_positive (xs : List ℕ) (L p : ℕ) (pp : 0 < p) :
    (xs.map (fun d => p * d)).filter (fun d => decide (d ≤ L)) =
      (xs.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have eq : d ≤ L / p ↔ p * d ≤ L := by
      simpa only [Nat.mul_comm] using (show d ≤ L / p ↔ d * p ≤ L from Nat.le_div_iff_mul_le pp)
    by_cases good : d ≤ L / p
    · have fit := eq.mp good
      simp [good, fit, ih]
    · have miss : ¬ p * d ≤ L := fun fit => good (eq.mpr fit)
      simp [good, miss, ih]

private theorem truncated_map_zero (xs : List ℕ) (L : ℕ) :
    (xs.map (fun d => 0 * d)).filter (fun d => decide (d ≤ L)) =
      List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [List.replicate_succ]

private theorem truncated_filter_empty (xs : List ℕ) (k : ℕ)
    (outside : ∀ d ∈ xs, k < d) : xs.filter (fun d => decide (d ≤ k)) = [] := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd := outside d List.mem_cons_self
    have rest := ih (fun q hq => outside q (List.mem_cons_of_mem d hq))
    simp [Nat.not_le_of_gt hd, rest]

theorem truncatedDivisors_eq (L : ℕ) (ps : List ℕ) :
    truncatedDivisors L ps = (divisorList ps).filter (fun d => decide (d ≤ L)) := by
  induction ps with
  | nil => by_cases fit : 1 ≤ L <;> simp [truncatedDivisors, divisorList, fit]
  | cons p ps ih =>
    rw [truncatedDivisors, forceChildTokens_eq, ih, divisorList, List.filter_append]
    by_cases zero : p = 0
    · subst p
      simp only [truncated_map_zero, truncated_divisor_count, if_true]
    · have pp := Nat.pos_of_ne_zero zero
      rw [if_neg zero, truncated_map_positive _ _ _ pp]
      by_cases skip : L < p ∧ 0 ∉ ps
      · rw [if_pos skip]
        have div0 : L / p = 0 := Nat.div_eq_of_lt skip.1
        have empty := truncated_filter_empty (divisorList ps) (L / p) (by
          intro d hd
          rw [div0]
          exact truncated_positive skip.2 hd)
        simp only [empty, List.map_nil, List.append_nil]
      · rw [if_neg skip, truncated_tighter _ _ _ (Nat.div_le_self L p)]

theorem boundedDivisorFit_iff (U d : ℕ) :
    boundedDivisorFit U d = decide (d ≤ (U + 1) / 2) := by
  have eq : d * 2 - 1 ≤ U ↔ d ≤ (U + 1) / 2 := by omega
  simp only [boundedDivisorFit, eq]

def rawChoicesTruncated (s : State) : List Choice :=
  let U := cutoff s
  forceChildNat U (fun upper =>
    (truncatedDivisors ((upper + 1) / 2) s.tokens).eraseDups.flatMap
      (fun d => choiceRange d s.lower upper exponentLimit 1))

theorem rawChoicesTruncated_eq (s : State) : rawChoicesTruncated s = rawChoices s := by
  rw [← rawChoicesBounded_eq]
  have fit : boundedDivisorFit (cutoff s) = fun d => decide (d ≤ (cutoff s + 1) / 2) :=
    funext (boundedDivisorFit_iff (cutoff s))
  simp only [rawChoicesTruncated, forceChildNat_eq, truncatedDivisors_eq,
    rawChoicesBounded, fit]



end FleetCertificate

end

section

namespace FleetCertificate

/-- Zero denotes an impossible strict abundance comparison. Otherwise the
    returned positive threshold is the smallest admissible successor. -/
def abundanceFloor (T K : ℕ) : ℕ :=
  if T < K then T / (K - T) + 1 else 0

theorem abundanceFloor_iff (T K r : ℕ) :
    T * (r + 1) < K * r ↔ 0 < abundanceFloor T K ∧ abundanceFloor T K ≤ r := by
  by_cases hk : T < K
  · have gap : 0 < K - T := Nat.sub_pos_of_lt hk
    have sum : (K - T) * r + T * r = K * r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
    have left : T * (r + 1) = T * r + T := by rw [Nat.mul_add, Nat.mul_one]
    have div : T / (K - T) < r ↔ T < (K - T) * r := by
      simpa only [Nat.mul_comm] using (show T / (K - T) < r ↔ T < r * (K - T) from Nat.div_lt_iff_lt_mul gap)
    rw [abundanceFloor, if_pos hk]
    constructor
    · intro valid
      have paid : T < (K - T) * r := by omega
      exact ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt (div.mpr paid)⟩
    · rintro ⟨_, lower⟩
      have paid := div.mp (Nat.lt_of_succ_le lower)
      omega
  · have smallK : K ≤ T := Nat.le_of_not_gt hk
    have kr := Nat.mul_le_mul_right r smallK
    have tr : T * r ≤ T * (r + 1) := Nat.mul_le_mul_left T (Nat.le_succ r)
    have miss : ¬ T * (r + 1) < K * r := not_lt_of_ge (kr.trans tr)
    rw [abundanceFloor, if_neg hk]
    constructor
    · intro h
      exact False.elim (miss h)
    · rintro ⟨h, _⟩
      exact False.elim ((Nat.lt_irrefl 0) h)

theorem choice_abundance_lower_iff (s : State) (c : Choice) :
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value ↔
      0 < abundanceFloor (2 ^ s.exponent) (9 * s.budget) ∧
        abundanceFloor (2 ^ s.exponent) (9 * s.budget) ≤ c.value := by
  rw [← abundanceFloor_iff]
  by_cases zero : c.oddPart = 0
  · simp [Choice.value, zero]
  · have product : 0 < c.oddPart * 2 ^ c.dyadicExponent :=
      Nat.mul_pos (Nat.pos_of_ne_zero zero) (pow_pos (by decide) _)
    have form : c.value + 1 = c.oddPart * 2 ^ c.dyadicExponent :=
      Nat.sub_add_cancel product
    rw [form, pow_add]
    simp only [mul_comm, mul_left_comm]

def choiceActiveAt (composite : ℕ → Bool) (N U F : ℕ) (c : Choice) : Bool :=
  decide (0 < F ∧ F ≤ c.value ∧ N ≤ c.value ∧ c.value ≤ U) && !(composite c.value)

theorem choiceActiveAt_eq (composite : ℕ → Bool) (s : State) (c : Choice) :
    choiceActiveAt composite s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) c = choiceActive composite s c := by
  cases hc : composite c.value <;>
    simp [choiceActiveAt, choiceActive, hc, choice_abundance_lower_iff, and_assoc,
      and_comm]



end FleetCertificate

end

section

namespace FleetCertificate

def childrenCombinedFast (bad : ℕ → Bool) (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U + 1 < 2 ^ exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt bad s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U + 1) / 2) s.tokens).eraseDups.flatMap
            (fun d => choiceRange d s.lower U exponentLimit 1)))
    else none)

theorem childrenCombinedFast_eq (bad : ℕ → Bool) (s : State) :
    childrenCombinedFast bad s = children bad s := by
  have pred : choiceActiveAt bad s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) = choiceActive bad s :=
    funext (choiceActiveAt_eq bad s)
  have raw := rawChoicesTruncated_eq s
  simp only [rawChoicesTruncated, forceChildNat_eq] at raw
  rw [← childrenFused_eq]
  simp only [childrenCombinedFast, forceChildNat_eq, pred, raw, childrenFused, stepGate]; rfl

end FleetCertificate

end

section

namespace FleetCertificate



end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem chargeCheck_of_upper_bound (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (bound : refinedCharge composite r ≤ (C : ℚ) / scale) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have g1 : 1 ≤ parentFloor composite r := g.le
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have denQ : (0 : ℚ) < chargeDen composite r := by exact_mod_cast den
  have scaleQ : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have identity : refinedCharge composite r =
      (chargeNum composite r : ℚ) / (chargeDen composite r : ℚ) := by
    rw [refinedCharge, div_mul_div_comm]
    simp only [chargeNum, chargeDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub g1]
  rw [identity] at bound
  have crossed := (div_le_div_iff₀ denQ scaleQ).mp bound
  have num : (scale : ℚ) * (chargeNum composite r : ℚ) ≤
      (C : ℚ) * (chargeDen composite r : ℚ) := by simpa only [mul_comm] using crossed
  apply decide_eq_true
  exact ⟨large, den, by exact_mod_cast num⟩

theorem coarseSum_price (composite : ℕ → Bool) (r W : ℕ) (large : 1 < r)
    (cover : 2 * scale ≤ W * (r - 1)) :
    chargeCheck composite r (scale + W) = true := by
  have rr : (1 : ℚ) < r := by exact_mod_cast large
  have den : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr rr
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have crossed : (2 : ℚ) * scale ≤ (W : ℚ) * ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast cover
  rw [Nat.cast_sub large.le, Nat.cast_one] at crossed
  have excess : (2 : ℚ) / ((r : ℚ) - 1) ≤ (W : ℚ) / scale :=
    (div_le_div_iff₀ den hs).mpr crossed
  have generic : ((r : ℚ) + 1) / ((r : ℚ) - 1) = 1 + 2 / ((r : ℚ) - 1) := by
    field_simp [den.ne']; ring
  apply chargeCheck_of_upper_bound composite r (scale + W) large
  apply (refinedCharge_le_coarse composite r large).trans
  rw [generic, Nat.cast_add, add_div, div_self hs.ne']
  simpa only [add_comm] using add_le_add_left excess 1


/-- Multiplying out shows that the omitted terms in
    product(1+x_i) * (1-sum x_i) ≤ 1 all have the favorable sign. -/
theorem prod_one_add_mul_one_sub_sum (x : ℕ → ℚ)
    (nonnegative : ∀ q, 0 ≤ x q) (xs : List ℕ) :
    (xs.map (fun q => 1 + x q)).prod * (1 - (xs.map x).sum) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    let u := (xs.map x).sum
    let p := (xs.map (fun a => 1 + x a)).prod
    have hu : 0 ≤ u := FleetSeparableTokenBound.list_sum_nonneg x nonnegative xs
    have hp : 0 ≤ p := by
      have h := FleetSeparableTokenBound.list_prod_one_le
        (fun a => 1 + x a) (fun a => le_add_of_nonneg_right (nonnegative a)) xs
      exact zero_le_one.trans h
    have step : (1 + x q) * (1 - (x q + u)) ≤ 1 - u := by
      nlinarith only [sq_nonneg (x q), mul_nonneg (nonnegative q) hu]
    change ((1 + x q) * p) * (1 - (x q + u)) ≤ 1
    calc
      ((1 + x q) * p) * (1 - (x q + u)) =
          p * ((1 + x q) * (1 - (x q + u))) := by ring
      _ ≤ p * (1 - u) := mul_le_mul_of_nonneg_left step hp
      _ ≤ 1 := ih

theorem coarseSum_scaled_sum (W : ℕ → ℕ) (ps : List ℕ) :
    (ps.map (fun q => (W q : ℚ) / scale)).sum =
      (((ps.map W).sum : ℕ) : ℚ) / scale := by
  induction ps with
  | nil => simp
  | cons q ps ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]

theorem coarseSum_weight_product (ps : List ℕ) (W : ℕ → ℕ)
    (small : (ps.map W).sum < scale) :
    (ps.map (linearWeight W)).prod ≤ (scale : ℚ) / ((scale - (ps.map W).sum : ℕ) : ℚ) := by
  let U := (ps.map W).sum
  let x := fun q : ℕ => (W q : ℚ) / scale
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have hu : (U : ℚ) < scale := by exact_mod_cast small
  have paid := prod_one_add_mul_one_sub_sum x (fun q => by dsimp [x]; positivity) ps
  have weights : (fun q => 1 + x q) = linearWeight W :=
    funext (fun q => (linearWeight_eq W q).symm)
  rw [weights, coarseSum_scaled_sum] at paid
  have short : (0 : ℚ) < 1 - (U : ℚ) / scale := sub_pos.mpr ((div_lt_one hs).mpr hu)
  have cap : (ps.map (linearWeight W)).prod ≤ 1 / (1 - (U : ℚ) / scale) :=
    (le_div_iff₀ short).mpr paid
  apply cap.trans_eq
  change (1 : ℚ) / (1 - (U : ℚ) / scale) = (scale : ℚ) / ((scale - U : ℕ) : ℚ)
  rw [Nat.cast_sub small.le]
  change (1 : ℚ) / (1 - (U : ℚ) / scale) = (scale : ℚ) / ((scale : ℚ) - U)
  have den : (scale : ℚ) - U ≠ 0 := (sub_pos.mpr hu).ne'
  apply (div_eq_div_iff short.ne' den).mpr
  field_simp [hs.ne']

/-- The tiny fixed correction changes K/T by less than one scaled unit under
    K≤2T. The comparison below uses only an additive unit on the pure numerator. -/
theorem coarseSum_need_cross (s : State) (P U : ℕ)
    (two : 9 * s.budget ≤ 2 * 2 ^ s.exponent)
    (test : (P + 1) * 2 ^ s.exponent < 9 * s.budget * (scale - U)) :
    P * s.needDen < s.needNum * (scale - U) := by
  let K := 9 * s.budget
  let T := 2 ^ s.exponent
  let D := scale - U
  let F := (huge + 1) ^ 2
  let A := huge * (huge - 1)
  let E := 3 * huge + 1
  have correction : 2 * scale * E ≤ F := by
    change 2 * scale * (3 * huge + 1) ≤ (huge + 1) ^ 2
    decide +kernel
  have expansion : F = A + E := by
    change (huge + 1) ^ 2 = huge * (huge - 1) + (3 * huge + 1)
    decide +kernel
  have fpos : 0 < F := by
    change 0 < (huge + 1) ^ 2
    decide +kernel
  have kd : K * D ≤ (2 * T) * scale := Nat.mul_le_mul two (Nat.sub_le scale U)
  have slack : K * D * E ≤ T * F := by
    calc
      K * D * E ≤ (2 * T) * scale * E := Nat.mul_le_mul_right E kd
      _ = T * (2 * scale * E) := by ring
      _ ≤ T * F := Nat.mul_le_mul_left T correction
  have main : P * T * F + T * F < K * D * A + K * D * E := by
    calc
      P * T * F + T * F = (P + 1) * T * F := by ring
      _ < K * D * F := Nat.mul_lt_mul_of_pos_right test fpos
      _ = K * D * A + K * D * E := by rw [expansion]; ring
  have canceled : P * T * F < K * D * A := by omega
  change P * (T * F) < (K * huge * (huge - 1)) * D
  simpa only [A, mul_assoc, mul_comm, mul_left_comm] using canceled

theorem Witness.nonpure_exact_linear_product {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (m : ℕ) (W : ℕ → ℕ) (checks : linearChecks composite s m W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (s.tokens.map (linearWeight W)).prod := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r :=
    fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (linearWeight W) (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    have h := w.terminals_subset (sub hr)
    exact linear_cost_covered composite sound s w.token_primes m W checks r
      (w.primes_three r h).1 (w.primes_three r h).2 (w.support_primes r h).2 (large r hr)
      ((Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (linearWeight W) (linearWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) covered budget
  exact paid

/-- Common closing theorem for any pointwise token weights validated by
    linearChecks. The conservative coarse weights, cached exact prices, or a
    mixture can all be used with the same additive product and need correction. -/
theorem Witness.false_of_checked_sum {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true)
    (facts : (s.tokens.map W).sum < scale ∧ 9 * s.budget ≤ 2 * 2 ^ s.exponent ∧
      (roundedPure composite s.lower + 1) * 2 ^ s.exponent <
        9 * s.budget * (scale - (s.tokens.map W).sum)) : False := by
  let U := (s.tokens.map W).sum
  let D := scale - U
  let P := roundedPure composite s.lower
  have dNat : 0 < D := Nat.sub_pos_of_lt facts.1
  have dpos : (0 : ℚ) < D := by exact_mod_cast dNat
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  let pure := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let nonpure := w.terminals \ pure
  have sub : pure ⊆ w.terminals := Finset.filter_subset _ _
  have neq : nonpure = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [nonpure, pure, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have nonpure_cap : (∏ r ∈ nonpure, refinedCharge composite r) ≤ (scale : ℚ) / D := by
    rw [neq]
    exact (w.nonpure_exact_linear_product composite sound m W
      checks).trans
        (coarseSum_weight_product s.tokens W facts.1)
  have pure_cap : (∏ r ∈ pure, refinedCharge composite r) ≤ (P : ℚ) / scale :=
    pure_refined_product_bound composite sound pure s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small
      (purePriceChecks_by_construction composite s.lower)
  have bound : (∏ r ∈ w.terminals, refinedCharge composite r) ≤ (P : ℚ) / D := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ nonpure, refinedCharge composite r) *
            (∏ r ∈ pure, refinedCharge composite r) := (Finset.prod_sdiff sub).symm
      _ ≤ ((scale : ℚ) / D) * ((P : ℚ) / scale) := by
        apply mul_le_mul nonpure_cap pure_cap
        · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega))
        · positivity
      _ = (P : ℚ) / D := by field_simp [hs.ne', dpos.ne']
  have crossed : P * s.needDen < s.needNum * D := coarseSum_need_cross s P U facts.2.1 facts.2.2
  have crossedQ : (P : ℚ) * s.needDen < (s.needNum : ℚ) * D := by exact_mod_cast crossed
  have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have last : (P : ℚ) / D < s.need := (div_lt_div_iff₀ dpos hd).mpr crossedQ
  exact (not_lt_of_ge bound) ((w.need_lt_refined_terminals composite sound).trans' last)


end FleetCertificate

end

section

namespace FleetCertificate.SharedPrice

def cacheCoarseIncrement (bad : ℕ → Bool) (t : PriceTree) (N m q : ℕ) : ℕ :=
  let singleton := match query q N t with
    | some v => v - scale
    | none => ceilDiv (2 * scale) (dyadicFloor bad q N - 1)
  max singleton (ceilDiv scale (linearLower N m q - 1))

def cacheCoarseSumLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (cacheCoarseIncrement bad t s.lower m)).sum
  let P := roundedPure bad s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

end FleetCertificate.SharedPrice

end

section

namespace FleetCertificate.SharedPrice

theorem cacheCoarseChecks (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true)
    (s : State) (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks bad s (linearMinimum s.tokens)
      (cacheCoarseIncrement bad t s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := cacheCoarseIncrement bad t s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor bad q s.lower
  let L := linearLower s.lower m q
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token bad q s.lower (primes q hq)
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have halfWeight : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have half := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) halfWeight)
  have price : chargeCheck bad r (scale + W q) = true := by
    cases hit : query q s.lower t with
    | none =>
      have first : ceilDiv (2 * scale) (r - 1) ≤ W q := by
        change _ ≤ cacheCoarseIncrement bad t s.lower m q
        unfold cacheCoarseIncrement
        rw [hit]
        exact le_max_left _ _
      have den : 0 < r - 1 := by omega
      exact coarseSum_price bad r (W q) rlarge
        ((ceilDiv_cover (2 * scale) (r - 1) den).trans (Nat.mul_le_mul_right (r - 1) first))
    | some v =>
      have exactPrice : roundedCharge bad r = v := query_ok bad q s.lower v t valid hit
      have first : v - scale ≤ W q := by
        change _ ≤ cacheCoarseIncrement bad t s.lower m q
        unfold cacheCoarseIncrement
        rw [hit]
        exact le_max_left _ _
      exact roundedCharge_checked_of_le bad r (scale + W q) rlarge (by omega)
  have row : (decide (m ≤ q) && chargeCheck bad r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq), price⟩, decide_eq_true half⟩
  exact row

theorem cacheCoarseSumLeaf_sound (bad : ℕ → Bool)
    (sound : ∀ n, bad n = true → ¬ n.Prime) (small : smallPureCheck bad = true)
    (t : PriceTree) (valid : treeValid bad t = true) (s : State)
    (accepted : cacheCoarseSumLeaf bad t s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum bad sound small (linearMinimum s.tokens)
    (cacheCoarseIncrement bad t s.lower (linearMinimum s.tokens))
    (cacheCoarseChecks bad t valid s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

end FleetCertificate.SharedPrice

end

section

namespace FleetCertificate.SharedPrice
open W20ShortFactorDispatch
private def hotTable : PriceTree := (.node 786431 [⟨786432,1688847712780287,1208925819614630606363762⟩] (.node 16381 [⟨16382,33548287,1208925857365996855101857⟩,⟨33554168,2251387496824831,1208925819614630248644645⟩] (.node 3371 [⟨4464,3619583688703,1208925819614977087017942⟩] (.node 761 [⟨864,3191865343,1208925820031256525397566⟩] (.node 281 [⟨3348,77240691851263,1208925819614646782543632⟩] (.node 127 [⟨648,4261412863,1208925819929841747132756⟩] (.node 3 [⟨6144,786431,1208927613050741335958803⟩,⟨786432,51539607551,1208925819639202386959194⟩] .nil .nil) .nil) (.node 751 [⟨6092,6152191,1208926065243761288057257⟩] .nil .nil)) (.node 1523 [⟨6144,24952831,1208925872100443000386561⟩] (.node 1123 [⟨190392,588775423,1208925821961244631965566⟩,⟨773850368,1234751557992447,1208925819614631132874703⟩] (.node 991 [⟨8192,2029567,1208926613824112062435363⟩] .nil .nil) .nil) (.node 2251 [⟨73092,1237500337061887,1208925819614631128525151⟩] .nil .nil))) (.node 6737 [⟨126944,1808449667071,1208925819615464783958695⟩] (.node 6007 [⟨6008,49209343,1208925845474626852225283⟩] (.node 4603 [⟨4604,1265263005663231,1208925819614631085654041⟩] (.node 3967 [⟨131072,2031103,1208926563622914584337210⟩,⟨2096894,519962623,1208925822520909757964286⟩] .nil .nil) .nil) (.node 6143 [⟨26948,1572607,1208926844601440553376134⟩,⟨1724928,25161727,1208925874524592865802789⟩,⟨100650624,1688574982356991,1208925819614630606594997⟩] .nil .nil)) (.node 7933 [⟨72032,1015423,1208927307819689104953424⟩,⟨1048448,2180606435786751,1208925819614630283503986⟩] (.node 7927 [⟨7928,16624123903,1208925819689489207549509⟩] .nil .nil) (.node 8191 [⟨17828,262111,1208935044183089856322099⟩,⟨278744,1048447,1208928125743546857885233⟩,⟨1048574,1125762467889151,1208925819614631322452001⟩] .nil .nil)))) (.node 131071 [⟨131072,4194271,1208926179905455540239796⟩,⟨4523384,67108351,1208925842132799530998034⟩,⟨73110144,68718952447,1208925819633574750374500⟩] (.node 48767 [⟨48768,3121087,1208926239234355534195291⟩,⟨3145328,3272697970687,1208925819615012253395747⟩] (.node 26951 [⟨26952,1808650993663,1208925819615520392026968⟩] (.node 26947 [⟨26948,13796863,1208925919755474411542971⟩,⟨16121888,56511954943,1208925819643152362312318⟩] (.node 24571 [⟨24572,786271,1208927576807453478986889⟩,⟨786432,206116487167,1208925819621080955540668⟩] .nil .nil) .nil) (.node 36857 [⟨761568,37741567,1208925856222264288549407⟩] .nil .nil)) (.node 72031 [⟨194912,1237483157192703,1208925819614631128552275⟩] (.node 63487 [⟨63488,2181396709769215,1208925819614630283102292⟩] (.node 63463 [⟨63464,2180572076048383,1208925819614630283521457⟩] .nil .nil) .nil) (.node 126943 [⟨126944,16248703,1208925904644770982219545⟩,⟨16777184,259979263,1208925824523052833948050⟩] .nil .nil))) (.node 524287 [⟨524288,1048573,1208927356848188717715658⟩,⟨1140852,16777183,1208925915691612113091396⟩,⟨18253688,281474439839743,1208925819614634901340161⟩] (.node 262111 [⟨524288,549686607871,1208925819616928443007671⟩] (.node 195071 [⟨195072,12484543,1208925927207748333149727⟩,⟨12581358,818187075583,1208925819616173903327480⟩] (.node 143743 [⟨1179422,19292858875903,1208925819614693925262586⟩] .nil .nil) .nil) (.node 524221 [⟨524222,274842779647,1208925819619760884762484⟩] .nil .nil)) (.node 780287 [⟨780288,199753471,1208925826531302523121238⟩] (.node 589711 [⟨1521984,301932031,1208925823747756165900757⟩] .nil .nil) (.node 786271 [⟨786272,1610283007,1208925820472633328167120⟩] .nil .nil))))) (.node 16248703 [⟨16248704,2079833983,1208925820260474430497769⟩] (.node 2096893 [⟨2096894,2251521714552831,1208925819614630248580625⟩] (.node 1149943 [⟨1149944,9199543,1208925994829979679032576⟩,⟨9361932,37681332223,1208925819647995374312918⟩] (.node 1048573 [⟨1048574,2147477503,1208925820208855825927951⟩,⟨2147483648,8796067856383,1208925819614770328629803⟩] (.node 1048447 [⟨1048448,2096893,1208926588324024005997287⟩,⟨2281712,8588877823,1208925819766211271957160⟩] (.node 1015423 [⟨1015424,8123383,1208925976267775108622012⟩,⟨9199544,2180604288303103,1208925819614630283505078⟩] .nil .nil) .nil) (.node 1140967 [⟨1140968,584175103,1208925822373906462391723⟩] .nil .nil)) (.node 1724927 [⟨1724928,28261203967,1208925819671665000027727⟩] (.node 1572607 [⟨1572608,12882796543,1208925819739749608571683⟩] (.node 1179421 [⟨3022854,37741471,1208925855205476034847368⟩] .nil .nil) .nil) (.node 2031103 [⟨2031104,16248823,1208925898975508393239712⟩,⟨16777184,2180880239951871,1208925819614630283364779⟩] .nil .nil))) (.node 6291437 [⟨6291438,402651967,1208925823617840946310187⟩] (.node 3145721 [⟨3145722,201326143,1208925825859634586889603⟩] (.node 3121087 [⟨3121088,1675620824121343,1208925819614630617664872⟩] (.node 2358841 [⟨24373248,77294501887,1208925819631833741255062⟩] .nil .nil) .nil) (.node 4194271 [⟨4194272,33554167,1208925867653405068991702⟩,⟨35717622,137437872127,1208925819626357391011315⟩] .nil .nil)) (.node 8123383 [⟨8123384,2180604019867647,1208925819614630283505214⟩] (.node 6899663 [⟨6899664,1852114183651327,1208925819614630480161132⟩] .nil .nil) (.node 9199543 [⟨9199544,1234741760098303,1208925819614631132890242⟩] .nil .nil)))) (.node 66572383 [⟨66572384,2233798498451455,1208925819614630257100869⟩] (.node 33292033 [⟨33292034,279273814360063,1208925819614634946464966⟩] (.node 18870727 [⟨18870728,1266393051824127,1208925819614631083948837⟩] (.node 16777183 [⟨16777184,2251795384500223,1208925819614630248450113⟩] (.node 16248823 [⟨16248824,2180880105734143,1208925819614630283364847⟩] .nil .nil) .nil) (.node 25161727 [⟨25161728,1688574915248127,1208925819614630606595054⟩] .nil .nil)) (.node 33554167 [⟨33554168,1073733343,1208925820787450841299524⟩,⟨1168231424,2251782029836287,1208925819614630248456481⟩] (.node 33548287 [⟨33548288,2251387429715967,1208925819614630248644677⟩] .nil .nil) (.node 49938431 [⟨49938432,1675655687176191,1208925819614630617634851⟩] .nil .nil))) (.node 1073733343 [⟨1073733344,35184094183423,1208925819614665825383256⟩] (.node 536866807 [⟨536866808,70368206127103,1208925819614648263595671⟩] (.node 100646911 [⟨100646912,12882804607,1208925819716289463585564⟩] (.node 67108351 [⟨67108352,536866807,1208925822039662901214212⟩,⟨579875904,2199006445567,1208925819615224748057294⟩] .nil .nil) .nil) (.node 588775423 [⟨588775424,1234751555895295,1208925819614631132874707⟩] .nil .nil)) (.node 2147483647 [⟨2147483648,2251799812636671,1208925819614630248448001⟩] (.node 2147477503 [⟨2147477504,70368542818303,1208925819614652081263969⟩] .nil .nil) (.node 4261412863 [⟨4261412864,2234207627116543,1208925819614630256902661⟩] .nil .nil))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hotTable_valid : treeValid isComposite hotTable = true := by decide +kernel
def hotLeaf : State → Bool := cachedLeaf isComposite hotTable
theorem hotLeaf_eq (s : State) : hotLeaf s = leafOKLinearDirect isComposite s :=
  cachedLeaf_eq _ _ hotTable_valid s
def hotPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let W := fun q => max (cached isComposite hotTable q s.lower - scale)
    (ceilDiv scale (linearLower s.lower m q - 1))
  let combined := ceilDiv (linearRounded s.tokens W * ShortPureTable.concretePureTable s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

theorem hotPureLeaf_eq (s : State) :
    hotPureLeaf s = leafOKLinearDirect isComposite s := by
  calc
    hotPureLeaf s = hotLeaf s := by
      simp only [hotPureLeaf, hotLeaf, cachedLeaf, ShortPureTable.roundedPure_eq_concretePureTable]
    _ = leafOKLinearDirect isComposite s := hotLeaf_eq s

theorem hotPureLeaf_sound (small : smallPureCheck isComposite = true) (s : State)
    (accepted : hotPureLeaf s = true) : ¬ Counterexample s :=
  leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) small s
    ((hotPureLeaf_eq s).symm.trans accepted)


def hotHybridPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (cacheCoarseIncrement isComposite hotTable s.lower m)).sum
  let P := ShortPureTable.concretePureTable s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem hotHybridPureLeaf_eq (s : State) :
    hotHybridPureLeaf s = cacheCoarseSumLeaf isComposite hotTable s := by
  simp only [hotHybridPureLeaf, cacheCoarseSumLeaf, ShortPureTable.roundedPure_eq_concretePureTable]

theorem hotHybridPureLeaf_sound (small : smallPureCheck isComposite = true) (s : State)
    (accepted : hotHybridPureLeaf s = true) : ¬ Counterexample s :=
  cacheCoarseSumLeaf_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) small
    hotTable hotTable_valid s ((hotHybridPureLeaf_eq s).symm.trans accepted)

end FleetCertificate.SharedPrice

end

section

open scoped BigOperators

namespace FleetFiniteExclusions

def forbiddenFactors : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 53, 59, 67, 71, 83, 139, 157, 199}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem forbiddenFactors_spec :
    ∀ q ∈ forbiddenFactors,
      Nat.Prime q ∧ q ≤ 199 ∧ q ≠ 127 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bounded_candidate_table :
    ∀ r : Fin 414, Nat.Prime r.val → 199 ≤ r.val →
      r.val = 281 ∨ r.val = 383 ∨ ∃ q ∈ forbiddenFactors, q ∣ r.val + 1 := by
  decide +kernel

theorem prime_dvd_product_iff (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ) :
    q ∣ ∏ r ∈ R, r ↔ ∃ r ∈ R, q ∣ r := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a R ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, h⟩
    · rintro ⟨r, hr, h⟩
      rcases hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, h⟩

theorem prime_dvd_product_mem (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r) (hdiv : q ∣ ∏ r ∈ R, r) : q ∈ R := by
  obtain ⟨r, hr, hqr⟩ := (prime_dvd_product_iff q hq R).mp hdiv
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hR r hr)).mp hqr
  simpa [hqeq] using hr

theorem prime_factor_succ_mem (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r q : ℕ} (hr : r ∈ R) (hq : Nat.Prime q)
    (hq2 : ¬ q ∣ 2) (hqC : ¬ q ∣ 1062153) (hqr : q ∣ r + 1) : q ∈ R := by
  have hdprod : q ∣ ∏ s ∈ R, (s + 1) :=
    hqr.trans (Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hr)
  have hdleft : q ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) :=
    dvd_mul_of_dvd_right hdprod _
  rw [heq] at hdleft
  rcases hq.dvd_mul.mp hdleft with hdc | hdR
  · rcases hq.dvd_mul.mp hdc with hd2 | hdC
    · exact (hq2 (hq.dvd_of_dvd_pow hd2)).elim
    · exact (hqC hdC).elim
  · exact prime_dvd_product_mem q hq R hR hdR

theorem no_199 (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) : 199 ∉ R := by
  intro h199
  have h5 : 5 ∈ R := prime_factor_succ_mem p R hR heq h199
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := hlow 5 h5 (by norm_num)
  omega

theorem small_member_candidates (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r : ℕ} (hr : r ∈ R) (hr127 : r ≠ 127) (hr414 : r < 414) :
    r = 281 ∨ r = 383 := by
  have ht := bounded_candidate_table ⟨r, hr414⟩ (hR r hr) (hlow r hr hr127)
  rcases ht with h281 | h383 | ⟨q, hq, hqr⟩
  · exact Or.inl h281
  · exact Or.inr h383
  · obtain ⟨hqp, hqle, hq127, hq2, hqC⟩ := forbiddenFactors_spec q hq
    have hqm := prime_factor_succ_mem p R hR heq hr hqp hq2 hqC hqr
    have hqge := hlow q hqm hq127
    have hqeq : q = 199 := by omega
    subst q
    exact (no_199 p R hR hlow heq hqm).elim

end FleetFiniteExclusions

end

section

open scoped BigOperators

namespace FleetInitialSupport

def no281State : FleetCertificate.State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281State : FleetCertificate.State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

/-- A positive exact balance excludes every element whose individual Euler
    factor exceeds the available ratio. The coefficient check is purely finite
    natural arithmetic and can be reused at other initial cutoffs. -/
theorem member_lower_of_coefficient (p v c N : ℕ) (R : Finset ℕ)
    (vp : v ≤ p) (positive : ∀ r ∈ R, 0 < r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r))
    (coefficient : ∀ r : ℕ, r < N → c * r < 2 ^ v * (r + 1)) :
    ∀ r ∈ R, N ≤ r := by
  classical
  intro r hr
  let A := ∏ s ∈ R.erase r, (s + 1)
  let B := ∏ s ∈ R.erase r, s
  let P := 2 ^ (p - v)
  have bp : 0 < B := Finset.prod_pos
    (fun s hs => positive s (Finset.mem_of_mem_erase hs))
  have pp : 0 < P := by dsimp [P]; positivity
  have ba : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (R.erase r)
  have pb : 0 < P * B := Nat.mul_pos pp bp
  have power : 2 ^ p = 2 ^ v * P := by
    dsimp [P]
    rw [← pow_add]
    congr 1
    omega
  have left : (∏ s ∈ R, (s + 1)) = (r + 1) * A :=
    (Finset.mul_prod_erase R (fun s : ℕ => s + 1) hr).symm
  have right : (∏ s ∈ R, s) = r * B :=
    (Finset.mul_prod_erase R (fun s : ℕ => s) hr).symm
  have scalar : (2 ^ v * P + 1) * ((r + 1) * A) = P * c * (r * B) := by
    simpa only [power, left, right] using balance
  have bound : P * B * (2 ^ v * (r + 1)) ≤ P * B * (c * r) := by
    calc
      P * B * (2 ^ v * (r + 1)) = (2 ^ v * P) * ((r + 1) * B) := by ring
      _ ≤ (2 ^ v * P) * ((r + 1) * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ba)
      _ ≤ (2 ^ v * P + 1) * ((r + 1) * A) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = P * B * (c * r) := by rw [scalar]; ring
  by_contra! small
  have strict := Nat.mul_lt_mul_of_pos_left (coefficient r small) pb
  omega

theorem gap_no281_no383 (p : ℕ) (R : Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime)
    (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (no281 : 281 ∉ R) (no383 : 383 ∉ R) :
    ∀ r ∈ R.erase 127, 414 ≤ r := by
  intro r hr
  by_contra! small
  have member := Finset.mem_of_mem_erase hr
  have ne := Finset.ne_of_mem_erase hr
  rcases FleetFiniteExclusions.small_member_candidates p R primes first_gap
      balance member ne small with a | b
  · exact no281 (a ▸ member)
  · exact no383 (b ▸ member)

theorem balance_after127 (p : ℕ) (R : Finset ℕ) (large : 27 ≤ p)
    (member : 127 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ R.erase 127, (r + 1)) =
      2 ^ (p - 27) * 134893431 * (∏ r ∈ R.erase 127, r) := by
  have reduced := FleetResidualStep.erase_balance p 20 7 1 1062153 127 R
    (by decide) (by omega) member (by norm_num) (by simpa using balance)
  norm_num at reduced
  exact reduced

theorem balance_after127_281 (p : ℕ) (R : Finset ℕ) (large : 28 ≤ p)
    (member127 : 127 ∈ R) (member281 : 281 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ (R.erase 127).erase 281, (r + 1)) =
      2 ^ (p - 28) * 268830171 * (∏ r ∈ (R.erase 127).erase 281, r) := by
  have first := balance_after127 p R (by omega) member127 balance
  have member : 281 ∈ R.erase 127 := by simp [member281]
  have reduced := FleetResidualStep.erase_balance p 27 1 141 956691 281 (R.erase 127)
    (by decide) (by omega) member (by norm_num) (by simpa using first)
  norm_num at reduced
  exact reduced

theorem gap_after127_281 (p : ℕ) (R : Finset ℕ) (large : 28 ≤ p)
    (positive : ∀ r ∈ R, 0 < r) (member127 : 127 ∈ R) (member281 : 281 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    ∀ r ∈ (R.erase 127).erase 281, 681 ≤ r := by
  apply member_lower_of_coefficient p 28 268830171 681 ((R.erase 127).erase 281)
    large (fun r hr => positive r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
    (balance_after127_281 p R large member127 member281 balance)
  intro r hr
  norm_num
  omega

def no281_witness (p : ℕ) (R : Finset ℕ) (z : ℕ)
    (pp : p.Prime) (big : FleetCertificate.huge ≤ p)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (member127 : 127 ∈ R) (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (no281 : 281 ∉ R) (no383 : 383 ∉ R)
    (seed_member : z ∈ R) (seed_large : FleetCertificate.huge ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (unique : ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R,
      r ∣ i + 1 → r ∣ j + 1 → i = j) :
    FleetCertificate.Witness no281State := by
  have cutoff : 1000 ≤ FleetCertificate.huge := by norm_num [FleetCertificate.huge]
  have zne : z ≠ 127 := by omega
  have reduced := balance_after127 p R (by omega) member127 balance
  refine {
    p := p
    support := R.erase 127
    reserved := z
    p_prime := pp
    p_large := big
    exponent_small := by norm_num [no281State, FleetCertificate.huge]
    lower_large := by norm_num [no281State]
    token_primes := by norm_num [no281State]
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne, seed_member⟩
    reserved_large := seed_large
    seed_three := seed
    reserve_three := reserve
    unique_parent := ?_
    balance := ?_
  }
  · intro r hr
    exact ⟨(primes r (Finset.mem_of_mem_erase hr)).1,
      gap_no281_no383 p R (fun r hr => (primes r hr).1) first_gap balance no281 no383 r hr⟩
  · intro r hr i hi j hj first second
    exact unique r (Finset.mem_of_mem_erase hr) i (Finset.mem_of_mem_erase hi)
      j (Finset.mem_of_mem_erase hj) first second
  · exact reduced

def with281_witness (p : ℕ) (R : Finset ℕ) (z : ℕ)
    (pp : p.Prime) (big : FleetCertificate.huge ≤ p)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (member127 : 127 ∈ R) (member281 : 281 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (seed_member : z ∈ R) (seed_large : FleetCertificate.huge ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (unique : ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R,
      r ∣ i + 1 → r ∣ j + 1 → i = j) :
    FleetCertificate.Witness with281State := by
  have cutoff : 1000 ≤ FleetCertificate.huge := by norm_num [FleetCertificate.huge]
  have zne127 : z ≠ 127 := by omega
  have zne281 : z ≠ 281 := by omega
  have reduced := balance_after127_281 p R (by omega) member127 member281 balance
  refine {
    p := p
    support := (R.erase 127).erase 281
    reserved := z
    p_prime := pp
    p_large := big
    exponent_small := by norm_num [with281State, FleetCertificate.huge]
    lower_large := by norm_num [with281State]
    token_primes := by norm_num [with281State]
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne281, Finset.mem_erase.mpr ⟨zne127, seed_member⟩⟩
    reserved_large := seed_large
    seed_three := seed
    reserve_three := reserve
    unique_parent := ?_
    balance := ?_
  }
  · intro r hr
    exact ⟨(primes r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1,
      gap_after127_281 p R (by omega) (fun r hr => (primes r hr).1.pos)
        member127 member281 balance r hr⟩
  · intro r hr i hi j hj first second
    exact unique r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)) first second
  · exact reduced

end FleetInitialSupport

end

section

open scoped BigOperators

namespace FleetInitialSupport

theorem no383_root_split (p : ℕ) (pp : p.Prime) (big : 2 ^ 200 ≤ p)
    (pm : p % 3 = 2) (R : Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (member127 : 127 ∈ R) (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (no383 : 383 ∉ R) :
    (281 ∉ R ∧ FleetCertificate.Counterexample no281State) ∨
      (281 ∈ R ∧ FleetCertificate.Counterexample with281State) := by
  have large : 20000 < p := (show 20000 < 2 ^ 200 by norm_num).trans_le big
  have regular : ∀ r ∈ R, r.Prime ∧ 2 < r ∧ ¬ r ∣ 1062153 := by
    intro r hr
    have rp := (primes r hr).1
    have lower := (primes r hr).2
    refine ⟨rp, by omega, ?_⟩
    intro divisor
    change r ∣ 3 ^ 6 * 31 * 47 at divisor
    rcases rp.dvd_mul.mp divisor with h | h
    · rcases rp.dvd_mul.mp h with h | h
      · have bound := Nat.le_of_dvd (by decide : 0 < 3) (rp.dvd_of_dvd_pow h)
        omega
      · have bound := Nat.le_of_dvd (by decide : 0 < 31) h
        omega
    · have bound := Nat.le_of_dvd (by decide : 0 < 47) h
      omega
  have unique :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.unique_parent
      regular (by decide : 0 < 1062153) (by positivity : 0 < 2 ^ p + 1) balance
  obtain ⟨⟨z, member, _seed_divisor, order, residue, _class⟩, _second⟩ :=
    ResidualRoots.window_support p R pp large pm (fun r hr => (primes r hr).1) balance
  have order_lower := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (primes z member).1.one_lt) order
  have seed_large : FleetCertificate.huge ≤ z := by
    change 2 ^ 200 ≤ z
    omega
  have odd := pp.odd_of_ne_two (by omega)
  have seed : 3 ∣ 2 ^ p + 1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have reserve : 3 ∣ z + 1 := by omega
  by_cases member281 : 281 ∈ R
  · exact Or.inr ⟨member281, ⟨with281_witness p R z pp big primes
      member127 member281 balance member seed_large seed reserve unique⟩⟩
  · exact Or.inl ⟨member281, ⟨no281_witness p R z pp big primes member127 first_gap
      balance member281 no383 member seed_large seed reserve unique⟩⟩

/-- Closing the two concrete finite-certificate roots proves the exact upstream
    H2, including its gap conclusion, with no additional hypothesis on p or R. -/
theorem solution_of_root_exclusions
    (no_left : ¬ FleetCertificate.Counterexample no281State)
    (no_right : ¬ FleetCertificate.Counterexample with281State) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro p pp big pm R primes balance member127 first_gap
  have member383 : 383 ∈ R := by
    by_contra no383
    rcases no383_root_split p pp big pm R primes balance member127 first_gap no383 with
      ⟨_, left⟩ | ⟨_, right⟩
    · exact no_left left
    · exact no_right right
  refine ⟨member383, ?_⟩
  exact FleetGapAfter383.gap_after_383 p R
    ((show 20 ≤ 2 ^ 200 by norm_num).trans big)
    (fun r hr => (primes r hr).1.pos) member127 member383 balance

end FleetInitialSupport

end

section

namespace FleetCertificate.ForestChunks
open W20ShortFactorDispatch
private def Safe (s : State) : Prop := ¬ Counterexample s
private def Every (xs : List State) : Prop := ∀ s ∈ xs, Safe s
private theorem singleton {s : State} (h : Safe s) : Every [s] := by
  intro t ht
  rcases List.mem_singleton.mp ht with rfl
  exact h
private theorem join {xs ys : List State} (a : Every xs) (b : Every ys) :
    Every (xs ++ ys) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact a s h
  · exact b s h
private def B := eagerChildrenWith (childrenCombinedFast isComposite)
private def L0 := SharedPrice.hotHybridPureLeaf
private def L1 := SharedPrice.hotPureLeaf
private theorem B_sound (s : State) (cs : List State)
    (accepted : B s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : B s = children isComposite s :=
    (eagerChildrenWith_eq (childrenCombinedFast isComposite) s).trans (childrenCombinedFast_eq isComposite s)
  exact children_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    s cs (eq.symm.trans accepted) bad
private theorem sm : smallPureCheck isComposite = true := by decide +kernel
private theorem block (ops : List ℕ) (xs : List State)
    (h : checkPlan L0 L1 B ops xs = true) : Every xs :=
  checkPlan_sound Counterexample L0 L1 B
    (SharedPrice.hotHybridPureLeaf_sound sm)
    (SharedPrice.hotPureLeaf_sound sm)
    B_sound ops xs h
private theorem split (s : State) {xs : List State} (h : Every xs)
    (v : B s = some xs) : Safe s := by
  intro bad
  obtain ⟨t, ht, next⟩ := B_sound s xs v bad
  exact h t ht next








/-- Zero occupies one bit. All other opcodes occupy a tag bit and five data bits.
    The explicit count preserves trailing zero opcodes. -/
private def decodeOpcodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, data =>
    if data % 2 = 0 then 0 :: decodeOpcodes n (data / 2)
    else (data / 2 % 32) :: decodeOpcodes n (data / 64)

/-- Compact notation for a proposed child state. Each split checks the whole
    ordered list of children against the actual state transition. -/
private def child (s : State) (r a : ℕ) : State :=
  ⟨r :: removeCost ((r+1) / 2^a) s.tokens, s.exponent+a, r+1⟩


/-- The low six bits record the dyadic exponent. The remaining bits record the
    candidate prime. A split accepts this proposed vector only when the actual
    child function returns precisely these states in this order. -/
private def childVector (s : State) (entries : List ℕ) : List State :=
  entries.map (fun x => child s (x/64) (x%64))

private def siblings (xs : List State) (offset count : ℕ) : List State :=
  (xs.drop offset).take count

/-- Each slice supplies its own kernel decision at the concrete application.
    Taking the slice from a named child vector avoids recomputing successors. -/
private theorem verifyGroup (xs : List State) (offset count size data : ℕ)
    (checked : checkPlan L0 L1 B (decodeOpcodes size data) (siblings xs offset count) = true :=
      by decide +kernel) : Every (siblings xs offset count) :=
  block _ _ checked

private theorem verifySplit (s : State) {xs : List State} (covered : Every xs)
    (checked : B s = some xs := by decide +kernel) : Safe s :=
  split s covered checked

private def a0 : State := no383Initial
private def ca0 := childVector a0 [48068,63429,48705,97474,36034,47555,95172,73671,35649,27588,55237,214210,41411,165829]
private def a1 := child a0 751 4
private def ca1 := childVector a1 [63429,253895,48705,97474,95172,73671,285636,55237,214210,165829]
private def a63 := child a1 761 1
private def ca63 := childVector a63 [63429,253895,393163,95172,73671,285636,55237,214210,384451]
private def a64 := child a63 991 5
private def ca64 := childVector a64 [524237,393163,73671,442312,384451,576706,507331]
private def a67 := child a64 1151 7
private def ca67 := childVector a67 [524237,393163,384451,576706,507331,294594]
private def a84 := child a67 6007 3
private def ca84 := childVector a84 [524237,393163,2337732,507331]
private def a89 := child a84 6143 11
private def ca89 := childVector a89 [524237,507331,1572546]
private def a90 := child a89 8191 13
private def ca90 := childVector a90 [8388561,1572546,16775109]
private def a92 := child a90 24571 2
private def ca92 := childVector a92 [8388561,33554387,75431882,112116545,16775109,67100615,50321349]
private def a93 := child a92 131071 17
private def ca93 := childVector a93 [129892299,75431882,112116545,292004034,67100615,268433349]
private def a118 := child a93 1048447 7
private def ca118 := childVector a118 [1793865669,292004034,3149397965,1170259650,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha118 : Safe a118 := verifySplit a118 (join (verifyGroup ca118 0 4 13 3767591834) (verifyGroup ca118 4 1 88 3413279143621436140432852465988113319064551359423578211551823431050518000487744258517))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha93 : Safe a93 := verifySplit a93 (join (verifyGroup ca93 0 4 24 518114446847085446537) (join (singleton ha118) (verifyGroup ca93 5 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha92 : Safe a92 := verifySplit a92 (join (singleton ha93) (verifyGroup ca92 1 6 85 182830004686778984194826532138779053924988548288072659458604049))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha90 : Safe a90 := verifySplit a90 (join (verifyGroup ca90 0 1 1 0) (join (singleton ha92) (verifyGroup ca90 2 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha89 : Safe a89 := verifySplit a89 (join (singleton ha90) (verifyGroup ca89 1 2 21 158949380826761))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha84 : Safe a84 := verifySplit a84 (join (verifyGroup ca84 0 1 4 905) (join (singleton ha89) (verifyGroup ca84 2 2 22 80938642)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha67 : Safe a67 := verifySplit a67 (join (verifyGroup ca67 0 2 16 19886913193739) (join (singleton ha84) (verifyGroup ca67 3 3 84 35705947695960016570543257753926887873730461280596615879689622)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha64 : Safe a64 := verifySplit a64 (join (verifyGroup ca64 0 2 2 6) (join (singleton ha67) (verifyGroup ca64 3 4 8 794)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha63 : Safe a63 := verifySplit a63 (join (singleton ha64) (join (verifyGroup ca63 1 5 29 13889125569121261612) (verifyGroup ca63 6 3 88 2603439795342895460545828959995238402752666187045407532044420079773325)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1 : Safe a1 := verifySplit a1 (join (verifyGroup ca1 0 2 61 16342197813914268958015970037434069157519) (join (singleton ha63) (verifyGroup ca1 3 7 35 226319399222812544523)))
private def a614 := child a0 563 2
private def ca614 := childVector a614 [63429,253895,48705,97474,47555,95172,73671,285636,55237,214210,144066]
private def a615 := child a614 991 5
private def ca615 := childVector a615 [393163,97474,73671,442312,438849,144066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha615 : Safe a615 := verifySplit a615 (join (verifyGroup ca615 0 2 15 103554590) (verifyGroup ca615 2 4 90 14931400308244209059787099322443900315374586782666725208316078672964841159120647361040659))
private def a722 := child a614 761 1
private def ca722 := childVector a722 [63429,253895,393163,95172,73671,285636,144066]
private def a723 := child a722 991 5
private def ca723 := childVector a723 [524237,393163,73671,144066,576452,648513,876609,507331]
private def a744 := child a723 2251 2
private def ca744 := childVector a744 [524237,393163,876609,507331,1141569,1728706]
private def a754 := child a744 6143 11
private def ca754 := childVector a754 [524237,2337732,507331,1728706,1572546,2358849]
private def a775 := child a754 7927 3
private def ca775 := childVector a775 [524237,2337732,4609989,1728706,1572546,2358849]
private def a776 := child a775 8191 13
private def ca776 := childVector a776 [8388561,2337732,4609989,1728706,1572546,2358849,1048385,12581315]
private def a795 := child a776 24571 2
private def ca795 := childVector a795 [8388561,33554387,2337732,18702279,4609989,16775109,12581315]
private def a817 := child a795 72031 5
private def ca817 := childVector a817 [8388561,33554387,50331602,18702279,37404616,16775109,12581315,50321349,9219905]
private def a818 := child a817 131071 17
private def ca818 := childVector a818 [33554387,50331602,18702279,37404616,97406918,16775109,67100615,12581315,50321349,9219905]
private def a896 := child a818 262111 5
private def ca896 := childVector a896 [33554387,50331602,18702279,37404616,97406918,50321349,268433349,33550145]
private def a897 := child a896 524287 19
private def ca897 := childVector a897 [50331602,37404616,97406918,50321349,301928390,268433349,67108673,201326145]
private def a909 := child a897 786271 5
private def ca909 := childVector a909 [97406918,268433349,67108673,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha909 : Safe a909 := verifySplit a909 (join (verifyGroup ca909 0 4 95 850689175831817210221430433407467875921940777827675561371529284572151751318113399501) (verifyGroup ca909 4 1 2 7))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha897 : Safe a897 := verifySplit a897 (join (verifyGroup ca897 0 3 11 37864587) (join (singleton ha909) (verifyGroup ca897 4 4 18 1476578108)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha896 : Safe a896 := verifySplit a896 (join (singleton ha897) (verifyGroup ca896 1 7 77 132363113667955298266220247942448908736634991080376731847177022478))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha818 : Safe a818 := verifySplit a818 (join (verifyGroup ca818 0 5 77 878517726155457454319742621629778066378562452216530323) (join (singleton ha896) (join (verifyGroup ca818 6 3 21 49592858336970394) (verifyGroup ca818 9 1 89 52135451912211699974612181867501688655937109956230315508085245485084484377031377))))
private def a1243 := child a817 144061 1
private def ca1243 := childVector a1243 [33554387,50331602,18702279,37404616,97406918,16775109,67100615,12581315,50321349]
private def a1287 := child a1243 262111 5
private def ca1287 := childVector a1287 [33554387,50331602,18702279,37404616,97406918,50321349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1287 : Safe a1287 := verifySplit a1287 (join (verifyGroup ca1287 0 6 34 13634273068932775310186533333) (verifyGroup ca1287 6 1 69 120953533539777175876968240549648169360247477548243))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1243 : Safe a1243 := verifySplit a1243 (join (verifyGroup ca1243 0 5 43 203729023276829037030068131345) (join (singleton ha1287) (verifyGroup ca1243 6 3 13 2809080128918)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha817 : Safe a817 := verifySplit a817 (join (singleton ha818) (join (verifyGroup ca817 1 7 31 388075003854096) (singleton ha1243)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha795 : Safe a795 := verifySplit a795 (join (verifyGroup ca795 0 4 21 2764180571155) (join (singleton ha817) (verifyGroup ca795 5 2 2 3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha776 : Safe a776 := verifySplit a776 (join (verifyGroup ca776 0 4 18 7088425750) (join (singleton ha795) (verifyGroup ca776 5 3 75 490523440984751490774223558773502533332826560397202606700733835)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha775 : Safe a775 := verifySplit a775 (join (singleton ha776) (verifyGroup ca775 1 5 8 88))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha754 : Safe a754 := verifySplit a754 (join (verifyGroup ca754 0 2 20 209655961105) (join (singleton ha775) (verifyGroup ca754 3 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha744 : Safe a744 := verifySplit a744 (join (verifyGroup ca744 0 1 9 11279) (join (singleton ha754) (verifyGroup ca744 2 4 16 27313818)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha723 : Safe a723 := verifySplit a723 (join (verifyGroup ca723 0 3 20 2018465400027394755) (join (singleton ha744) (verifyGroup ca723 4 4 12 105064)))
private def a1529 := child a722 1151 7
private def ca1529 := childVector a1529 [524237,253895,144066,576452,294594]
private def a1541 := child a1529 2251 2
private def ca1541 := childVector a1541 [524237,253895,294594]
private def a1543 := child a1541 3967 7
private def ca1543 := childVector a1543 [524237,294594,507713]
private def a1545 := child a1543 4603 2
private def ca1545 := childVector a1545 [524237,4609989,507713]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1545 : Safe a1545 := verifySplit a1545 (join (verifyGroup ca1545 0 2 88 39716710934767015082455293793215819666214784255420147371703003819021011167041614358413) (verifyGroup ca1545 2 1 31 17684856486591111346712552843))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1543 : Safe a1543 := verifySplit a1543 (join (verifyGroup ca1543 0 1 1 0) (join (singleton ha1545) (verifyGroup ca1543 2 1 8 180935)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1541 : Safe a1541 := verifySplit a1541 (join (verifyGroup ca1541 0 1 1 0) (join (singleton ha1543) (verifyGroup ca1541 2 1 2 199)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1529 : Safe a1529 := verifySplit a1529 (join (verifyGroup ca1529 0 2 11 26351130) (join (singleton ha1541) (verifyGroup ca1529 3 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha722 : Safe a722 := verifySplit a722 (join (singleton ha723) (join (verifyGroup ca722 1 3 9 9268) (join (singleton ha1529) (verifyGroup ca722 5 2 6 794))))
private def a1687 := child a614 743 3
private def ca1687 := childVector a1687 [393163,48705,97474,73671,144066,190146,285249]
private def a1689 := child a1687 761 1
private def ca1689 := childVector a1689 [524237,393163,144066,576452,190146,760772,285249]
private def a1708 := child a1689 6143 11
private def ca1708 := childVector a1708 [524237,576452,760772,1572546]
private def a1709 := child a1708 8191 13
private def ca1709 := childVector a1709 [576452,760772,1572546,1048385]
private def a1710 := child a1709 9007 4
private def ca1710 := childVector a1710 [760772,1572546,1048385,1152833]
private def a1711 := child a1710 11887 4
private def ca1711 := childVector a1711 [1572546,1048385,1152833,1521473]
private def a1734 := child a1711 18013 1
private def ca1734 := childVector a1734 [8388561,1572546,1521473,9222595]
private def a1736 := child a1734 24571 2
private def ca1736 := childVector a1736 [8388561,33554387,16775109,67100615,24344517,9222595,50321349]
private def a1737 := child a1736 131071 17
private def ca1737 := childVector a1737 [33554387,16775109,67100615,24344517,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1737 : Safe a1737 := verifySplit a1737 (join (verifyGroup ca1737 0 1 95 26593795645679752126456872925292974752577373002883160851075959753124837368949449421) (verifyGroup ca1737 1 4 66 34973874053201546399800099910285295472555056564488273904329))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1736 : Safe a1736 := verifySplit a1736 (join (singleton ha1737) (verifyGroup ca1736 1 6 68 46540598163946999485830840646210891761534482169978500982906751770))
private def a1967 := child a1734 23773 1
private def ca1967 := childVector a1967 [8388561,33554387,16775109,67100615,9222595]
private def a1968 := child a1967 131071 17
private def ca1968 := childVector a1968 [33554387,100646856,67100615,194748359,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1968 : Safe a1968 := verifySplit a1968 (verifyGroup ca1968 0 5 96 5659676540285335121682095338919275107899135570548843741365780348455338575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1967 : Safe a1967 := verifySplit a1967 (join (singleton ha1968) (verifyGroup ca1967 1 4 53 1630780871906046518588049499797817048518365718))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1734 : Safe a1734 := verifySplit a1734 (join (verifyGroup ca1734 0 1 1 0) (join (singleton ha1736) (join (singleton ha1967) (verifyGroup ca1734 3 1 1 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1711 : Safe a1711 := verifySplit a1711 (join (verifyGroup ca1711 0 2 22 162149533644851990) (join (singleton ha1734) (verifyGroup ca1711 3 1 1 3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1710 : Safe a1710 := verifySplit a1710 (join (singleton ha1711) (verifyGroup ca1710 1 3 5 786))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1709 : Safe a1709 := verifySplit a1709 (join (singleton ha1710) (verifyGroup ca1709 1 3 3 3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1708 : Safe a1708 := verifySplit a1708 (join (singleton ha1709) (verifyGroup ca1708 1 3 3 3))
private def a2131 := child a1689 2251 2
private def ca2131 := childVector a2131 [524237,760772,4564933,2337732,4609989,1728706]
private def a2132 := child a2131 8191 13
private def ca2132 := childVector a2132 [8388561,33554387,12173256,4564933,18702279,37404616,4609989,16775109,12581315]
private def a2133 := child a2132 131071 17
private def ca2133 := childVector a2133 [33554387,50331602,12173256,18702279,37404616,16775109,67100615,12581315]
private def a2136 := child a2133 190207 8
private def ca2136 := childVector a2136 [33554387,50331602,18702279,37404616,16775109,67100615,12581315,73039425]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2136 : Safe a2136 := verifySplit a2136 (join (verifyGroup ca2136 0 7 96 2497534954350509742118154920729675636857014230805824310978483910619383750673) (verifyGroup ca2136 7 1 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2133 : Safe a2133 := verifySplit a2133 (join (verifyGroup ca2133 0 2 2 0) (join (singleton ha2136) (verifyGroup ca2133 3 5 21 56574348604)))
private def a2286 := child a2132 72031 5
private def ca2286 := childVector a2286 [8388561,33554387,50331602,12173256,18702279,37404616,16775109,67100615,12581315,9219905]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2286 : Safe a2286 := verifySplit a2286 (join (verifyGroup ca2286 0 3 72 1278505438930912579590498341293057932257667621283348795149) (join (verifyGroup ca2286 3 3 63 1836494480696129808593849430510171366045817283113761174754385) (verifyGroup ca2286 6 4 64 247902715180957587358286674190693484316383187418016683087)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2132 : Safe a2132 := verifySplit a2132 (join (singleton ha2133) (join (verifyGroup ca2132 1 5 31 766334390093277443422242) (join (singleton ha2286) (verifyGroup ca2132 7 2 6 13))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2131 : Safe a2131 := verifySplit a2131 (join (singleton ha2132) (verifyGroup ca2131 1 5 72 85862262771059739894325130080419855783204044084555728015))
private def a2565 := child a1689 2971 2
private def ca2565 := childVector a2565 [524237,393163,576452,2337732,1521091]
private def a2566 := child a2565 8191 13
private def ca2566 := childVector a2566 [576452,2337732,1521091,6084549,1048385]
private def a2567 := child a2566 9007 4
private def ca2567 := childVector a2567 [8388561,33554387,18702279,37404616,6084549,24338375,9126852,16775109,12581315]
private def a2568 := child a2567 131071 17
private def ca2568 := childVector a2568 [33554387,50331602,18702279,37404616,24338375,9126852,73015239,16775109,67100615,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2568 : Safe a2568 := verifySplit a2568 (join (verifyGroup ca2568 0 7 92 12093394489659303268178190612444110167933372903901227997417430713937935) (verifyGroup ca2568 7 3 88 243812880461903336770666233890743341837734384585378271721332368769875))
private def a2752 := child a2567 95071 5
private def ca2752 := childVector a2752 [8388561,33554387,50331602,18702279,37404616,16775109,67100615,12581315,48676291,73014466]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2752 : Safe a2752 := verifySplit a2752 (join (verifyGroup ca2752 0 3 87 497075596595853431026295076792901260030052638431674616964511478770402125) (join (verifyGroup ca2752 3 2 20 54540763435459275) (join (verifyGroup ca2752 5 2 84 249236328495059500940119710273281329640802614323910265549552376635225299) (verifyGroup ca2752 7 3 19 3439302741373643))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2567 : Safe a2567 := verifySplit a2567 (join (singleton ha2568) (join (verifyGroup ca2567 1 3 3 0) (join (singleton ha2752) (verifyGroup ca2567 5 4 16 6992184082))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2566 : Safe a2566 := verifySplit a2566 (join (singleton ha2567) (verifyGroup ca2566 1 4 45 295383153902635843982292418056831770))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha2565 : Safe a2565 := verifySplit a2565 (join (singleton ha2566) (verifyGroup ca2565 1 4 56 119783116120248662682025419031357131212173))
private def a3081 := child a1689 4457 1
private def ca3081 := childVector a3081 [524237,576452,1140930]
private def a3082 := child a3081 8191 13
private def ca3082 := childVector a3082 [576452,1140930,1048385]
private def a3083 := child a3082 9007 4
private def ca3083 := childVector a3083 [1140930,1048385,1152833]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3083 : Safe a3083 := verifySplit a3083 (join (verifyGroup ca3083 0 1 66 2421379199834649811797821206973210618378096354492983404425) (verifyGroup ca3083 1 2 35 44703974235847947112611915147))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3082 : Safe a3082 := verifySplit a3082 (join (singleton ha3083) (verifyGroup ca3082 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3081 : Safe a3081 := verifySplit a3081 (join (singleton ha3082) (verifyGroup ca3081 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1689 : Safe a1689 := verifySplit a1689 (join (verifyGroup ca1689 0 1 18 217868289783157579) (join (singleton ha1708) (join (singleton ha2131) (join (verifyGroup ca1689 3 1 1 3) (join (singleton ha2565) (join (verifyGroup ca1689 5 1 1 0) (singleton ha3081)))))))
private def a3189 := child a1687 1523 2
private def ca3189 := childVector a3189 [524237,393163,144066,576452,190146,285249,389826,584769]
private def a3192 := child a3189 2251 2
private def ca3192 := childVector a3192 [524237,393163,190146,760772,285249,389826,584769]
private def a3195 := child a3192 2971 2
private def ca3195 := childVector a3195 [524237,393163,389826,584769,1521091]
private def a3231 := child a3195 6091 2
private def ca3231 := childVector a3231 [524237,393163,1728706,1521091]
private def a3283 := child a3231 6143 11
private def ca3283 := childVector a3283 [524237,4609989,1521091,1572546]
private def a3284 := child a3283 8191 13
private def ca3284 := childVector a3284 [8388561,33554387,4609989,6084549,24338375,12474309,16775109]
private def a3285 := child a3284 131071 17
private def ca3285 := childVector a3285 [33554387,24338375,12474309,100646856,16775109,67100615]
private def a3299 := child a3285 194911 5
private def ca3299 := childVector a3299 [33554387,24338375,100646856,67100615,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3299 : Safe a3299 := verifySplit a3299 (verifyGroup ca3299 0 5 96 12866623362232035575792281581857661541735505119297741672955976540210959189901)
private def a3397 := child a3285 262111 5
private def ca3397 := childVector a3397 [33554387,24338375,100646856,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3397 : Safe a3397 := verifySplit a3397 (join (verifyGroup ca3397 0 3 61 426153364329243249202954863759784594046571403072323) (verifyGroup ca3397 3 1 36 62906977430135201662780363))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3285 : Safe a3285 := verifySplit a3285 (join (verifyGroup ca3285 0 2 13 12797590) (join (singleton ha3299) (join (verifyGroup ca3285 3 1 1 0) (join (singleton ha3397) (verifyGroup ca3285 5 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3284 : Safe a3284 := verifySplit a3284 (join (singleton ha3285) (verifyGroup ca3284 1 6 95 2916442503719936800226189681311158718773577830597216856679362488655034202868548707990))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3283 : Safe a3283 := verifySplit a3283 (join (singleton ha3284) (verifyGroup ca3283 1 3 25 216671424815172886))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3231 : Safe a3231 := verifySplit a3231 (join (verifyGroup ca3231 0 1 51 30488115297894475791656463895823) (join (singleton ha3283) (verifyGroup ca3231 2 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3195 : Safe a3195 := verifySplit a3195 (join (verifyGroup ca3195 0 2 35 704865371331105796550656207) (join (singleton ha3231) (verifyGroup ca3195 3 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3192 : Safe a3192 := verifySplit a3192 (join (verifyGroup ca3192 0 2 2 0) (join (singleton ha3195) (verifyGroup ca3192 3 4 10 106456454)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3189 : Safe a3189 := verifySplit a3189 (join (verifyGroup ca3189 0 2 2 0) (join (singleton ha3192) (verifyGroup ca3189 3 5 15 26356766)))
private def a3645 := child a1687 1151 7
private def ca3645 := childVector a3645 [524237,144066,576452,190146,294594]
private def a3647 := child a3645 2251 2
private def ca3647 := childVector a3647 [524237,190146,760772,294594]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3647 : Safe a3647 := verifySplit a3647 (join (verifyGroup ca3647 0 3 92 109520879427227740741980737176311412748355578832995765222895069027609028931818115745430) (verifyGroup ca3647 3 1 13 1213772361))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3645 : Safe a3645 := verifySplit a3645 (join (verifyGroup ca3645 0 1 1 0) (join (singleton ha3647) (verifyGroup ca3645 2 3 19 6908746765846)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha1687 : Safe a1687 := verifySplit a1687 (join (verifyGroup ca1687 0 1 1 0) (join (singleton ha1689) (join (singleton ha3189) (join (singleton ha3645) (verifyGroup ca1687 4 3 11 1181965)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha614 : Safe a614 := verifySplit a614 (join (singleton ha615) (join (verifyGroup ca614 1 1 1 0) (join (singleton ha722) (join (verifyGroup ca614 3 1 4 11) (join (singleton ha1687) (verifyGroup ca614 5 6 23 914254926712004809))))))
private def a3806 := child a0 743 3
private def ca3806 := childVector a3806 [48068,48705,97474,73671,55237,190146]
private def a3807 := child a3806 751 4
private def ca3807 := childVector a3807 [393163,48705,97474,73671,55237,190146,285249,384451]
private def a3912 := child a3807 1151 7
private def ca3912 := childVector a3912 [524237,393163,97474,190146,285249,384451,576706,294594]
private def a3915 := child a3912 1523 2
private def ca3915 := childVector a3915 [524237,190146,760772,384451,294594,389826]
private def a3917 := child a3915 2971 2
private def ca3917 := childVector a3917 [524237,384451,294594,389826,1521091]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3917 : Safe a3917 := verifySplit a3917 (join (verifyGroup ca3917 0 2 91 169655525106849713796310395147722606992817117631709712429935768283899306390) (verifyGroup ca3917 2 3 19 226319696312582861))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3915 : Safe a3915 := verifySplit a3915 (join (verifyGroup ca3915 0 1 1 0) (join (singleton ha3917) (verifyGroup ca3915 2 4 33 1911086860266401278686758534)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3912 : Safe a3912 := verifySplit a3912 (join (verifyGroup ca3912 0 2 2 0) (join (singleton ha3915) (verifyGroup ca3912 3 5 16 103155139343)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3807 : Safe a3807 := verifySplit a3807 (join (verifyGroup ca3807 0 2 91 10589237641981547438197342904826430839702461052894972050441905425194) (join (verifyGroup ca3807 2 1 13 200977) (join (singleton ha3912) (verifyGroup ca3807 4 4 4 195))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha3806 : Safe a3806 := verifySplit a3806 (join (singleton ha3807) (verifyGroup ca3806 1 5 12 13680843))
private def a4097 := child a0 557 1
private def ca4097 := childVector a4097 [48068,48705,97474,36034,73671]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4097 : Safe a4097 := verifySplit a4097 (join (verifyGroup ca4097 0 3 31 2122717875463248381306767) (verifyGroup ca4097 3 2 80 994829654669135762976727850886032426554428703899122830898455691719297295))
private def a4209 := child a0 431 4
private def ca4209 := childVector a4209 [48068,63429,253895,48705,97474,36034,47555,95172,110274,330946]
private def a4210 := child a4209 751 4
private def ca4210 := childVector a4210 [524237,63429,253895,503873,393163,48705,97474,95172,110274,330946,384451,576706]
private def a4212 := child a4210 991 5
private def ca4212 := childVector a4212 [524237,393163,1765318,330946,661955,384451,576706,507331]
private def a4228 := child a4212 6143 11
private def ca4228 := childVector a4228 [524237,1765318,507331,1572546]
private def a4229 := child a4228 8191 13
private def ca4229 := childVector a4229 [8388561,1765318,12208193,1572546,1048385]
private def a4237 := child a4229 24571 2
private def ca4237 := childVector a4237 [8388561,1765318,14012610,12208193,16775109]
private def a4243 := child a4237 27583 6
private def ca4243 := childVector a4243 [33554387,129892299,95262785,67100615,50321349,225959879]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4243 : Safe a4243 := verifySplit a4243 (join (verifyGroup ca4243 0 4 80 38912640183168379231602049143700371450569830796172690674720643358048462485) (verifyGroup ca4243 4 2 43 79296981692496905552129447172089974869951631))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4237 : Safe a4237 := verifySplit a4237 (join (verifyGroup ca4237 0 1 5 13) (join (singleton ha4243) (verifyGroup ca4237 2 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4229 : Safe a4229 := verifySplit a4229 (join (verifyGroup ca4229 0 3 7 410) (join (singleton ha4237) (verifyGroup ca4229 4 1 21 11995771853)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4228 : Safe a4228 := verifySplit a4228 (join (singleton ha4229) (verifyGroup ca4228 1 3 12 1444630))
private def a4425 := child a4212 6007 3
private def ca4425 := childVector a4425 [524237,393163,3121095,1765318,661955,507331]
private def a4426 := child a4425 8191 13
private def ca4426 := childVector a4426 [8388561,3121095,12484553,1765318,12177350,9226691,1048385,12581315]
private def a4489 := child a4426 16381 1
private def ca4489 := childVector a4489 [8388561,33554387,50331602,12484553,49938379,14012610,21018945,12177350,48709576,9226691,36906949,25161155]
private def a4490 := child a4489 131071 17
private def ca4490 := childVector a4490 [33554387,50331602,12484553,49938379,14012610,21018945,129892299,12177350,48709576,9226691,36906949,73813958,25161155]
private def a4578 := child a4490 218947 2
private def ca4578 := childVector a4578 [33554387,50331602,129892299,48709576,36906949,73813958,25161155,268433349]
private def a4579 := child a4578 524287 19
private def ca4579 := childVector a4579 [50331602,129892299,48709576,73813958,268433349,448403397,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4579 : Safe a4579 := verifySplit a4579 (join (verifyGroup ca4579 0 6 71 92187848116354862804136670462767221468543432253054891350062821837) (verifyGroup ca4579 6 2 59 1098089241138628369363186833438727228348476542735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4578 : Safe a4578 := verifySplit a4578 (join (singleton ha4579) (verifyGroup ca4578 1 7 20 15414945409376))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4490 : Safe a4490 := verifySplit a4490 (join (verifyGroup ca4490 0 4 87 1618281648925750224301441223160615036395194807141682837441116335391445) (join (singleton ha4578) (verifyGroup ca4490 5 8 85 29762300544981036020785150025322267620397384123569904274704339465)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4489 : Safe a4489 := verifySplit a4489 (join (singleton ha4490) (verifyGroup ca4489 1 11 44 465614010520171625385573648))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4426 : Safe a4426 := verifySplit a4426 (join (verifyGroup ca4426 0 6 62 958428882289866344979458862885802527696552) (join (singleton ha4489) (verifyGroup ca4426 7 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4425 : Safe a4425 := verifySplit a4425 (join (singleton ha4426) (verifyGroup ca4425 1 5 36 342708423799222482528265))
private def a4897 := child a4212 7927 3
private def ca4897 := childVector a4897 [524237,3121095,1765318,661955,576706]
private def a4898 := child a4897 8191 13
private def ca4898 := childVector a4898 [8388561,3121095,1765318,661955,576706,1048385]
private def a5038 := child a4898 16381 1
private def ca5038 := childVector a5038 [8388561,3121095,12484553,1765318,14012610,12208193]
private def a5047 := child a5038 27583 6
private def ca5047 := childVector a5047 [8388561,33554387,50331602,12484553,49938379,12208193,18456519,25161155,14122435]
private def a5048 := child a5047 131071 17
private def ca5048 := childVector a5048 [33554387,50331602,12484553,49938379,12208193,18456519,73249474,25161155,14122435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5048 : Safe a5048 := verifySplit a5048 (join (verifyGroup ca5048 0 4 68 866174029952725126240491238617142348346030796733714447) (join (verifyGroup ca5048 4 4 45 72819554993546216211210496511411151) (verifyGroup ca5048 8 1 52 1831952871528883344092063065863926997)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5047 : Safe a5047 := verifySplit a5047 (join (singleton ha5048) (verifyGroup ca5047 1 8 23 64430366928))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5038 : Safe a5038 := verifySplit a5038 (join (verifyGroup ca5038 0 3 8 15) (join (singleton ha5047) (verifyGroup ca5038 4 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4898 : Safe a4898 := verifySplit a4898 (join (verifyGroup ca4898 0 4 85 40441055745529654848348521171771651630218333624216879204626763210812) (join (verifyGroup ca4898 4 1 54 842833678396117099143212231050210204516048509690705) (singleton ha5038)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4897 : Safe a4897 := verifySplit a4897 (join (singleton ha4898) (verifyGroup ca4897 1 4 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4212 : Safe a4212 := verifySplit a4212 (join (verifyGroup ca4212 0 1 15 1990170020823823) (join (singleton ha4228) (join (verifyGroup ca4212 2 3 22 81162791063061910) (join (singleton ha4425) (join (verifyGroup ca4212 6 1 1 0) (singleton ha4897))))))
private def a5304 := child a4210 1523 2
private def ca5304 := childVector a5304 [524237,253895,110274,384451,389826]
private def a5306 := child a5304 3967 7
private def ca5306 := childVector a5306 [524237,384451,389826,507713]
private def a5308 := child a5306 6007 3
private def ca5308 := childVector a5308 [524237,1765318,389826,507713]
private def a5311 := child a5308 6091 2
private def ca5311 := childVector a5311 [524237,1765318,507713]
private def a5312 := child a5311 8191 13
private def ca5312 := childVector a5312 [8388561,33554387,8124357,12474309,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5312 : Safe a5312 := verifySplit a5312 (join (verifyGroup ca5312 0 3 94 16682280530339772519681557942331574535701823585651032296086506976617747060466509) (verifyGroup ca5312 3 3 26 42630796023981513474763))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5311 : Safe a5311 := verifySplit a5311 (join (singleton ha5312) (verifyGroup ca5311 1 2 19 7921073198843034))
private def a5452 := child a5308 7933 1
private def ca5452 := childVector a5452 [524237,1765318,4061635]
private def a5453 := child a5452 8191 13
private def ca5453 := childVector a5453 [8388561,1765318,4061635,16775109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5453 : Safe a5453 := verifySplit a5453 (verifyGroup ca5453 0 4 96 1161138537191507674081643797674542405309048705027257536082667480986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5452 : Safe a5452 := verifySplit a5452 (join (singleton ha5453) (verifyGroup ca5452 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5308 : Safe a5308 := verifySplit a5308 (join (verifyGroup ca5308 0 2 2 3) (join (singleton ha5311) (singleton ha5452)))
private def a5552 := child a5306 6091 2
private def ca5552 := childVector a5552 [524237,1765318,507713]
private def a5555 := child a5552 7933 1
private def ca5555 := childVector a5555 [524237,1765318,4061635]
private def a5556 := child a5555 8191 13
private def ca5556 := childVector a5556 [8388561,1765318,12474309,4061635,16775109]
private def a5558 := child a5556 27583 6
private def ca5558 := childVector a5558 [8388561,33554387,12474309,4061635,16775109,14122435]
private def a5559 := child a5558 131071 17
private def ca5559 := childVector a5559 [33554387,12474309,64987079,16775109,67100615,14122435]
private def a5561 := child a5559 194911 5
private def ca5561 := childVector a5561 [33554387,64987079,16775109,67100615,225959879]
private def a5562 := child a5561 524287 19
private def ca5562 := childVector a5562 [393740237,64987079,67100615,225959879,268433349,67108673]
private def a5602 := child a5562 1048447 7
private def ca5602 := childVector a5602 [393740237,225959879,268433349,67108673,1073739717,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5602 : Safe a5602 := verifySplit a5602 (join (verifyGroup ca5602 0 5 15 954207514) (verifyGroup ca5602 5 1 84 3976723586298409413999411683253371260968144996960939892060716049984775823))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5562 : Safe a5562 := verifySplit a5562 (join (verifyGroup ca5562 0 2 39 61390983032641168051998) (join (singleton ha5602) (verifyGroup ca5562 3 3 12 726572)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5561 : Safe a5561 := verifySplit a5561 (join (singleton ha5562) (verifyGroup ca5561 1 4 14 7633830859))
private def a5729 := child a5559 262111 5
private def ca5729 := childVector a5729 [33554387,64987079,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5729 : Safe a5729 := verifySplit a5729 (join (verifyGroup ca5729 0 2 15 492365) (verifyGroup ca5729 2 1 84 4848684378039923990519579280879666440342624503079370567827130004133966872099177549))
private def a5830 := child a5559 220663 3
private def ca5830 := childVector a5830 [33554387,64987079,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5830 : Safe a5830 := verifySplit a5830 (join (verifyGroup ca5830 0 2 96 206712577427980270919667523839575320508007699041367308915729100055429381375887) (verifyGroup ca5830 2 2 8 51979))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5559 : Safe a5559 := verifySplit a5559 (join (verifyGroup ca5559 0 1 1 0) (join (singleton ha5561) (join (verifyGroup ca5559 2 1 1 0) (join (singleton ha5729) (join (verifyGroup ca5559 4 1 1 0) (singleton ha5830))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5558 : Safe a5558 := verifySplit a5558 (join (singleton ha5559) (verifyGroup ca5558 1 5 66 78439744846418244686616579729704856947395190927126026263860766))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5556 : Safe a5556 := verifySplit a5556 (join (verifyGroup ca5556 0 1 1 0) (join (singleton ha5558) (verifyGroup ca5556 2 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5555 : Safe a5555 := verifySplit a5555 (join (singleton ha5556) (verifyGroup ca5555 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5552 : Safe a5552 := verifySplit a5552 (join (verifyGroup ca5552 0 2 2 3) (singleton ha5555))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5306 : Safe a5306 := verifySplit a5306 (join (verifyGroup ca5306 0 1 1 0) (join (singleton ha5308) (join (singleton ha5552) (verifyGroup ca5306 3 1 1 3))))
private def a6007 := child a5304 1723 2
private def ca6007 := childVector a6007 [524237,4063179]
private def a6008 := child a6007 8191 13
private def ca6008 := childVector a6008 [8388561,33554387,16252877,11919811,14114759,16775109]
private def a6009 := child a6008 131071 17
private def ca6009 := childVector a6009 [33554387,16252877,11919811,14114759,16775109,67100615]
private def a6021 := child a6009 253951 13
private def ca6021 := childVector a6021 [33554387,67100615,268433349,32505665]
private def a6022 := child a6021 524287 19
private def ca6022 := childVector a6022 [393740237,67100615,268433349,520091589,67108673]
private def a6024 := child a6022 1048447 7
private def ca6024 := childVector a6024 [393740237,1596981198,268433349,520091589,2080366535,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6024 : Safe a6024 := verifySplit a6024 (join (verifyGroup ca6024 0 2 43 36218428740989756664399893268623) (verifyGroup ca6024 2 4 70 303800480069061459518730268767776051183090176022928704029494635254305873))
private def a6140 := child a6022 1048573 1
private def ca6140 := childVector a6140 [393740237,1596981198,268433349,520091589,2080366535]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6140 : Safe a6140 := verifySplit a6140 (verifyGroup ca6140 0 5 96 44843080206726364622203600343922255340698738813650936411862927448011814623688483802521364365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6022 : Safe a6022 := verifySplit a6022 (join (verifyGroup ca6022 0 1 1 0) (join (singleton ha6024) (join (verifyGroup ca6022 2 2 2 0) (singleton ha6140))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6021 : Safe a6021 := verifySplit a6021 (join (singleton ha6022) (verifyGroup ca6021 1 3 18 89932397161483))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6009 : Safe a6009 := verifySplit a6009 (join (verifyGroup ca6009 0 1 11 117622155) (join (singleton ha6021) (verifyGroup ca6009 2 4 83 2676360819103615533727678611616642898479177594253241535651979849)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6008 : Safe a6008 := verifySplit a6008 (join (singleton ha6009) (verifyGroup ca6008 1 5 84 52693550248155284911883389847384086966858528075820689723964305775272068481583898))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6007 : Safe a6007 := verifySplit a6007 (join (singleton ha6008) (verifyGroup ca6007 1 1 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha5304 : Safe a5304 := verifySplit a5304 (join (verifyGroup ca5304 0 1 1 0) (join (singleton ha5306) (join (singleton ha6007) (verifyGroup ca5304 3 2 6 25737))))
private def a6433 := child a4210 1723 2
private def ca6433 := childVector a6433 [524237,253895,503873,393163,761799,384451,576706,661569]
private def a6435 := child a6433 3967 7
private def ca6435 := childVector a6435 [524237,393163,384451,576706,661569,507713,1523265]
private def a6526 := child a6435 6007 3
private def ca6526 := childVector a6526 [524237,393163,661569,507713,1523265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6526 : Safe a6526 := verifySplit a6526 (join (verifyGroup ca6526 0 3 45 2059103734686215026235727990325647) (verifyGroup ca6526 3 2 82 6404420341777295255839109927902465472072902938184937876356429620173))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6435 : Safe a6435 := verifySplit a6435 (join (verifyGroup ca6435 0 2 90 33076165725820240204106188249096740850747827513603388093475612509119334001677) (join (singleton ha6526) (verifyGroup ca6435 3 4 15 2959183660)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6433 : Safe a6433 := verifySplit a6433 (join (verifyGroup ca6433 0 1 1 3) (join (singleton ha6435) (verifyGroup ca6433 2 6 21 3418039739666182)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4210 : Safe a4210 := verifySplit a4210 (join (verifyGroup ca4210 0 1 1 0) (join (singleton ha4212) (join (verifyGroup ca4210 2 4 61 1686233517961051753551919633242576356911955300070419) (join (singleton ha5304) (join (verifyGroup ca4210 7 1 4 651) (join (singleton ha6433) (verifyGroup ca4210 9 3 3 0)))))))
private def a6750 := child a4209 563 2
private def ca6750 := childVector a6750 [524237,253895,503873,110274,144066,576452]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha6750 : Safe a6750 := verifySplit a6750 (join (verifyGroup ca6750 0 4 35 73186720826750369784758420570739222) (verifyGroup ca6750 4 2 66 2420044468404141072785655934718316095790930166324749355106891))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha4209 : Safe a4209 := verifySplit a4209 (join (singleton ha4210) (join (verifyGroup ca4209 1 4 57 128892659600890691803816151929643235528910823591185) (join (singleton ha6750) (verifyGroup ca4209 6 4 29 6342354892943894157))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev ha0 : Safe a0 := verifySplit a0 (join (singleton ha1) (join (verifyGroup ca0 1 3 20 435444294078992587) (join (singleton ha614) (join (singleton ha3806) (join (verifyGroup ca0 6 2 4 18) (join (singleton ha4097) (join (singleton ha4209) (verifyGroup ca0 10 4 8 197067))))))))
theorem no383_initial_absent : ¬ Counterexample a0 := ha0
private def b0 : State := with281Initial
private def cb0 := childVector b0 [524237,71874,63429,253895,503873,393163,215746,48705,97474,47555,95172,73671,285636,55237,442312,438849,214210]
private def b2 := child b0 1123 2
private def cb2 := childVector b2 [524237,253895,503873,393163,761799,1170372,285636,442312,438849,1755587,214210,1714117,431169,1724867]
private def b15 := child b2 3967 7
private def cb15 := childVector b15 [524237,393163,3121095,1170372,442312,1769418,438849,1755587,431169,1724867,2587330,507713,1523265]
private def b68 := child b15 6143 11
private def cb68 := childVector b68 [524237,3121095,4718541,1170372,431169,1724867,2587330,507713,1523265,1572546,2358849]
private def b69 := child b68 8191 13
private def cb69 := childVector b69 [8388561,3121095,12484553,4718541,18874319,9199559,1724867,2587330,8124357,1523265,9139906,1572546,2358849,7076673,16775109,12581315]
private def b106 := child b69 48767 7
private def cb106 := childVector b106 [8388561,33554387,9199559,8124357,16775109,12581315,18726465]
private def b107 := child b106 131071 17
private def cb107 := childVector b107 [33554387,50331602,9199559,16775109,67100615,12581315,18726465]
private def b114 := child b107 143743 7
private def cb114 := childVector b114 [33554387,50331602,129990601,100646856,150970311,16775109,67100615,12581315,18726465,73596355]
private def b115 := child b114 524287 19
private def cb115 := childVector b115 [50331602,129990601,100646856,150970311,67100615,199749574,73596355,67108673,201326145]
private def b116 := child b115 786431 18
private def cb116 := childVector b116 [129990601,100646856,67100615,199749574,268433349,73596355,67108673]
private def b119 := child b116 1048447 7
private def cb119 := childVector b119 [129990601,100646856,199749574,268433349,73596355,67108673,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb119 : Safe b119 := verifySplit b119 (join (verifyGroup cb119 0 5 36 31775118252472560) (verifyGroup cb119 5 2 85 144862295650115120732068180272280032156453078001746089822493189777))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb116 : Safe b116 := verifySplit b116 (join (verifyGroup cb116 0 2 2 0) (join (singleton hb119) (verifyGroup cb116 3 4 9 120)))
private def b253 := child b115 1048447 7
private def cb253 := childVector b253 [129990601,100646856,150970311,199749574,268433349,73596355,67108673,201326145,134201153]
private def b307 := child b253 1048573 1
private def cb307 := childVector b307 [129990601,100646856,150970311,199749574,299624389,268433349,73596355,134201153]
private def b353 := child b307 1149943 3
private def cb353 := childVector b353 [129990601,100646856,150970311,199749574,299624389,268433349,134201153,402603585,402651969,441578049]
private def b376 := child b353 1572607 8
private def cb376 := childVector b376 [129990601,199749574,299624389,268433349,134201153,402603585,402651969,588770755,441578049,603881025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb376 : Safe b376 := verifySplit b376 (verifyGroup cb376 0 10 96 170274574148526851503318681792149535043163351)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb353 : Safe b353 := verifySplit b353 (join (verifyGroup cb353 0 1 22 1985559) (join (singleton hb376) (verifyGroup cb353 2 8 15 304)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb307 : Safe b307 := verifySplit b307 (join (verifyGroup cb307 0 6 45 4323474354726781971) (join (singleton hb353) (verifyGroup cb307 7 1 6 15)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb253 : Safe b253 := verifySplit b253 (join (verifyGroup cb253 0 6 53 17708917137391987523618) (join (singleton hb307) (verifyGroup cb253 7 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb115 : Safe b115 := verifySplit b115 (join (singleton hb116) (join (verifyGroup cb115 1 3 3 0) (join (singleton hb253) (verifyGroup cb115 5 4 36 1072169879740450))))
private def b536 := child b114 262111 5
private def cb536 := childVector b536 [33554387,50331602,129990601,100646856,150970311,199749574,18726465,299624389,268433349,73596355,33550145]
private def b537 := child b536 524287 19
private def cb537 := childVector b537 [50331602,129990601,100646856,150970311,199749574,299624389,268433349,73596355,441578436,67108673,201326145]
private def b587 := child b537 1572607 8
private def cb587 := childVector b587 [129990601,199749574,299624389,268433349,441578436,1073739717,201326145,603881025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb587 : Safe b587 := verifySplit b587 (join (verifyGroup cb587 0 3 91 625953900186748736156119798831133115102736281457225526999877787453810054229) (verifyGroup cb587 3 5 10 15))
private def b700 := child b537 1149943 3
private def cb700 := childVector b700 [129990601,1559887819,100646856,1610350540,150970311,199749574,299624389,268433349,1073739717,201326145,588770755,441578049]
private def b701 := child b700 2031103 9
private def cb701 := childVector b701 [1610350540,6441402318,4294934473,6441639879,1073739717,588770755,441578049,1039924675]
private def b719 := child b701 9199543 3
private def cb719 := childVector b719 [1610350540,6441402318,4294934473,6441639879,1073739717,1039924675,3532624449,14130497987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb719 : Safe b719 := verifySplit b719 (join (verifyGroup cb719 0 5 83 91395990046797379804539774604672289403590540218743229289334673) (verifyGroup cb719 5 3 48 36381617218705725822642659755820117))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb701 : Safe b701 := verifySplit b701 (join (verifyGroup cb701 0 5 17 76969993) (join (singleton hb719) (verifyGroup cb701 6 2 42 110953700724851228331383747021)))
private def b910 := child b700 3121087 6
private def cb910 := childVector b910 [1559887819,1610350540,268433349,1073739717,201326145,588770755,441578049]
private def b913 := child b910 4194271 5
private def cb913 := childVector b913 [1559887819,1610350540,6441402318,6441639879,1073739717,588770755,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb913 : Safe b913 := verifySplit b913 (join (verifyGroup cb913 0 5 70 210607347194339548830443338212914929742098489946701) (verifyGroup cb913 5 3 40 871786069874513489094653323415))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb910 : Safe b910 := verifySplit b910 (join (verifyGroup cb910 0 2 2 0) (join (singleton hb913) (verifyGroup cb910 3 4 37 557728911500402412809)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb700 : Safe b700 := verifySplit b700 (join (singleton hb701) (join (verifyGroup cb700 1 4 17 30937547674) (join (singleton hb910) (verifyGroup cb700 6 6 80 17268992157667018302291757318404540536889512308904311987750))))
private def b1142 := child b537 1048573 1
private def cb1142 := childVector b1142 [129990601,1559887819,1610350540,150970311,199749574,299624389,268433349,441578436,402651969]
private def b1192 := child b1142 3121087 6
private def cb1192 := childVector b1192 [1559887819,1610350540,268433349,4294934473,441578436,402651969]
private def b1197 := child b1192 4194271 5
private def cb1197 := childVector b1197 [1559887819,1610350540,6441402318,6441639879,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1197 : Safe b1197 := verifySplit b1197 (join (verifyGroup cb1197 0 5 20 1658931678985) (verifyGroup cb1197 5 1 78 7605886148566456026230180033829774826242421568118379812207383038359))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1192 : Safe b1192 := verifySplit b1192 (join (verifyGroup cb1192 0 2 4 18) (join (singleton hb1197) (verifyGroup cb1192 3 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1142 : Safe b1142 := verifySplit b1142 (join (verifyGroup cb1142 0 4 49 1191046455047721343479458421991033311823) (join (singleton hb1192) (verifyGroup cb1142 5 4 22 9818085922)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb537 : Safe b537 := verifySplit b537 (join (verifyGroup cb537 0 2 49 527352016458192218005052692964749) (join (singleton hb587) (join (verifyGroup cb537 3 4 11 2360470) (join (singleton hb700) (join (verifyGroup cb537 8 1 1 0) (join (singleton hb1142) (verifyGroup cb537 10 1 1 0)))))))
private def b1410 := child b536 524221 1
private def cb1410 := childVector b1410 [50331602,129990601,100646856,150970311,199749574,299624389,268433349,73596355,441578436]
private def b1497 := child b1410 1149943 3
private def cb1497 := childVector b1497 [129990601,1559887819,100646856,1610350540,150970311,199749574,299624389,268433349,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1497 : Safe b1497 := verifySplit b1497 (join (verifyGroup cb1497 0 5 74 734414801795053032339609600918593534744353680420236443836989903) (verifyGroup cb1497 5 5 82 3704595677034683482315931581463577781534389728723874075311821071))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1410 : Safe b1410 := verifySplit b1410 (join (verifyGroup cb1410 0 7 86 127410120478687990589437947046131865800923157996020737100901474735096915337) (join (singleton hb1497) (verifyGroup cb1410 8 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb536 : Safe b536 := verifySplit b536 (join (singleton hb537) (join (verifyGroup cb536 1 9 88 9929260800867439477136705080234418411437026093906959) (singleton hb1410)))
private def b1747 := child b114 292601 1
private def cb1747 := childVector b1747 [33554387,129990601,100646856,67100615,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1747 : Safe b1747 := verifySplit b1747 (join (verifyGroup cb1747 0 3 91 693747988727312987260618084845431527246089781913943782900620630807532305) (verifyGroup cb1747 3 2 27 723862569163279))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb114 : Safe b114 := verifySplit b114 (join (singleton hb115) (join (verifyGroup cb114 1 4 4 0) (join (singleton hb536) (join (verifyGroup cb114 6 2 92 648543174681001535888074487569469796449985504436728141689318576396303) (join (singleton hb1747) (verifyGroup cb114 9 1 1 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb107 : Safe b107 := verifySplit b107 (join (verifyGroup cb107 0 2 6 13) (join (singleton hb114) (verifyGroup cb107 3 4 42 276856395007895012305)))
private def b1948 := child b106 126943 5
private def cb1948 := childVector b1948 [8388561,33554387,50331602,9199559,16775109,67100615,12581315,18726465]
private def b1949 := child b1948 131071 17
private def cb1949 := childVector b1949 [33554387,50331602,110395337,100646856,150970311,16775109,67100615,12581315,18726465]
private def b1950 := child b1949 524287 19
private def cb1950 := childVector b1950 [50331602,110395337,100646856,150970311,67100615,199749574,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1950 : Safe b1950 := verifySplit b1950 (join (verifyGroup cb1950 0 4 50 4867832990336278104209962603472783) (verifyGroup cb1950 4 5 92 1382290697118486404977052281154656399279885912471))
private def b2097 := child b1949 262111 5
private def cb2097 := childVector b2097 [33554387,50331602,110395337,100646856,150970311,199749574,299624389,268433349,33550145]
private def b2098 := child b2097 524287 19
private def cb2098 := childVector b2098 [110395337,1766326221,100646856,1610350540,150970311,199749574,299624389,1039916999,268433349,1073739717,201326145]
private def b2110 := child b2098 1572607 8
private def cb2110 := childVector b2110 [137438953439,37681627091,42059781826,84119563715,266218766287,113030650689,51539509193,206158036939,154593558473,226052820545]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2110 : Safe b2110 := verifySplit b2110 (join (verifyGroup cb2110 0 2 93 148398568840898452343792708334548158724346028794499658961142984950351) (verifyGroup cb2110 2 8 67 292607476168161364168795804159926619938865559867318859))
private def b2278 := child b2098 3121087 6
private def cb2278 := childVector b2278 [1766326221,1610350540,1039916999,3119751111,268433349,1073739717]
private def b2308 := child b2278 4194271 5
private def cb2308 := childVector b2308 [1766326221,7065305039,1610350540,6441402318,5298116290,1039916999,3119751111,6441639879,1073739717,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2308 : Safe b2308 := verifySplit b2308 (join (verifyGroup cb2308 0 5 80 17289648039936792444993031144835554094298393816794820431117) (join (verifyGroup cb2308 5 3 33 1309428738519483285) (verifyGroup cb2308 8 3 86 81119055557396922044432652437250751698249968815186861616646489097111)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2278 : Safe b2278 := verifySplit b2278 (join (verifyGroup cb2278 0 4 29 294877805590) (join (singleton hb2308) (verifyGroup cb2278 5 1 10 1679)))
private def b2524 := child b2098 4194271 5
private def cb2524 := childVector b2524 [1766326221,1610350540,299624389,1039916999,3119751111,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2524 : Safe b2524 := verifySplit b2524 (verifyGroup cb2524 0 7 96 24673025447634485222079363288429474118358892347388842426794399146527768030121434684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2098 : Safe b2098 := verifySplit b2098 (join (verifyGroup cb2098 0 2 11 90701) (join (singleton hb2110) (join (verifyGroup cb2098 3 2 7 1174) (join (singleton hb2278) (join (verifyGroup cb2098 6 2 6 13) (join (singleton hb2524) (verifyGroup cb2098 9 2 45 916122894047689004741796973238394390)))))))
private def b2690 := child b2097 524221 1
private def cb2690 := childVector b2690 [110395337,1766326221,100646856,1610350540,150970311,199749574,299624389,1039916999,268433349]
private def b2753 := child b2690 3121087 6
private def cb2753 := childVector b2753 [1766326221,1610350540,1039916999,3119751111,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2753 : Safe b2753 := verifySplit b2753 (join (verifyGroup cb2753 0 4 10 5676) (verifyGroup cb2753 4 1 96 2801739170543964987062692717472937140565594383081975574514573247628853124481879))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2690 : Safe b2690 := verifySplit b2690 (join (verifyGroup cb2690 0 5 62 211014306461034148115569464992339922972339049947725) (join (singleton hb2753) (verifyGroup cb2690 6 3 39 223357818365135134204253351197707)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2097 : Safe b2097 := verifySplit b2097 (join (singleton hb2098) (join (verifyGroup cb2097 1 7 24 320233001226955) (singleton hb2690)))
private def b2934 := child b1949 292601 1
private def cb2934 := childVector b2934 [33554387,100646856,67100615,268433349]
private def b2935 := child b2934 524287 19
private def cb2935 := childVector b2935 [100646856,67100615,1039916999,268433349,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2935 : Safe b2935 := verifySplit b2935 (verifyGroup cb2935 0 6 96 19856525162457880105707829963478908523476618577444172644170054301846726368095117059467)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2934 : Safe b2934 := verifySplit b2934 (join (singleton hb2935) (verifyGroup cb2934 1 3 8 1174))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1949 : Safe b1949 := verifySplit b1949 (join (singleton hb1950) (join (verifyGroup cb1949 1 4 4 0) (join (singleton hb2097) (join (verifyGroup cb1949 6 2 35 213605335613964149631641615) (singleton hb2934)))))
private def b3045 := child b1948 143743 7
private def cb3045 := childVector b3045 [33554387,50331602,100646856,16775109,67100615,12581315,18726465,73596355]
private def b3046 := child b3045 524287 19
private def cb3046 := childVector b3046 [50331602,100646856,150970311,67100615,199749574,73596355,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3046 : Safe b3046 := verifySplit b3046 (join (verifyGroup cb3046 0 3 35 453407150197742166706063) (verifyGroup cb3046 3 5 93 16373965916329204412910875351995050303976552792915))
private def b3177 := child b3045 262111 5
private def cb3177 := childVector b3177 [33554387,50331602,100646856,150970311,199749574,299624389,73596355,33550145]
private def b3178 := child b3177 524287 19
private def cb3178 := childVector b3178 [50331602,100646856,150970311,199749574,299624389,73596355,441578436,67108673,201326145]
private def b3208 := child b3178 1149943 3
private def cb3208 := childVector b3208 [1610350540,150970311,199749574,299624389,1039916999,1073739717,201326145,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3208 : Safe b3208 := verifySplit b3208 (join (verifyGroup cb3208 0 3 81 445575750429108462808374630899732066933834884803891221774) (verifyGroup cb3208 3 6 74 8637977576090633763186653417523713429347451489361349232015))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3178 : Safe b3178 := verifySplit b3178 (join (verifyGroup cb3178 0 5 29 3747034713386406665) (join (singleton hb3208) (verifyGroup cb3178 6 3 36 271482666036314555455524646)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3177 : Safe b3177 := verifySplit b3177 (join (singleton hb3178) (join (verifyGroup cb3177 1 6 28 475695185491315467) (verifyGroup cb3177 7 1 77 1821935708003216983178166459458558653669972444958061571064403)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3045 : Safe b3045 := verifySplit b3045 (join (singleton hb3046) (join (verifyGroup cb3045 1 2 2 0) (join (singleton hb3177) (verifyGroup cb3045 4 4 54 3931206738521924182799402419148672057449944003))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb1948 : Safe b1948 := verifySplit b1948 (join (singleton hb1949) (join (verifyGroup cb1948 1 2 5 11) (join (singleton hb3045) (verifyGroup cb1948 4 4 26 8358309790541))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb106 : Safe b106 := verifySplit b106 (join (singleton hb107) (join (verifyGroup cb106 1 2 39 1269369983306710818338) (join (singleton hb1948) (verifyGroup cb106 4 3 7 13))))
private def b3593 := child b69 73727 13
private def cb3593 := childVector b3593 [8388561,33554387,9199559,8124357,16775109]
private def b3612 := child b3593 126943 5
private def cb3612 := childVector b3612 [8388561,33554387,9199559,16775109]
private def b3613 := child b3612 131071 17
private def cb3613 := childVector b3613 [33554387,9199559,73021891,16775109,67100615]
private def b3615 := child b3613 143743 7
private def cb3615 := childVector b3615 [33554387,100646856,16775109,67100615,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3615 : Safe b3615 := verifySplit b3615 (join (verifyGroup cb3615 0 2 59 7327629456598965950253855281193292049) (verifyGroup cb3615 2 3 67 18560517059830401173219139525982734071323796561))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3613 : Safe b3613 := verifySplit b3613 (join (verifyGroup cb3613 0 1 1 0) (join (singleton hb3615) (verifyGroup cb3613 2 3 14 863258)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3612 : Safe b3612 := verifySplit b3612 (join (singleton hb3613) (verifyGroup cb3612 1 3 10 396566))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3593 : Safe b3593 := verifySplit b3593 (join (verifyGroup cb3593 0 3 18 13195859412619) (join (singleton hb3612) (verifyGroup cb3593 4 1 1 0)))
private def b3773 := child b69 26951 3
private def cb3773 := childVector b3773 [33554387,50331602,12484553,49938379,129990601,193462593,100646856,150970311,16775109,67100615,12581315,41396675,82793412]
private def b3774 := child b3773 524287 19
private def cb3774 := childVector b3774 [50331602,49938379,129990601,193462593,100646856,199721154,150970311,67100615,41396675,82793412,331173830,67108673,201326145]
private def b3895 := child b3774 1048447 7
private def cb3895 := childVector b3895 [129990601,193462593,100646856,199721154,150970311,82793412,331173830,67108673,201326145,134201153,402603585]
private def b3965 := child b3895 1048573 1
private def cb3965 := childVector b3965 [129990601,193462593,100646856,199721154,150970311,599163586,82793412,331173830,134201153,402603585,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3965 : Safe b3965 := verifySplit b3965 (join (verifyGroup cb3965 0 6 89 4745902137765918640068607164586539717978456598089629282421425161438039) (verifyGroup cb3965 6 5 34 5200632872138097359))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3895 : Safe b3895 := verifySplit b3895 (join (verifyGroup cb3895 0 7 69 19562249339521592535314439992191105294039059) (join (singleton hb3965) (verifyGroup cb3895 8 3 8 30)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3774 : Safe b3774 := verifySplit b3774 (join (verifyGroup cb3774 0 1 78 45019853627583646453804321387605922933414257849418940735951) (join (verifyGroup cb3774 1 6 42 5833369621632917645515435494669) (join (singleton hb3895) (verifyGroup cb3774 8 5 81 11699949557687523895522938676519960815193155275939234097593377231))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb3773 : Safe b3773 := verifySplit b3773 (join (singleton hb3774) (join (verifyGroup cb3773 1 11 96 1404658020697672591381464957183710990586440669878138907961439558310413) (verifyGroup cb3773 12 1 1 0)))
private def b4275 := child b69 40427 2
private def cb4275 := childVector b4275 [8388561,33554387,8124357,16775109,41397188]
private def b4276 := child b4275 131071 17
private def cb4276 := childVector b4276 [33554387,100646856,16775109,67100615,41397188]
private def b4288 := child b4276 262111 5
private def cb4288 := childVector b4288 [33554387,129990601,100646856,41397188,33550145]
private def b4318 := child b4288 524221 1
private def cb4318 := childVector b4318 [33554387,129990601,100646856,199721154,41397188]
private def b4319 := child b4318 524287 19
private def cb4319 := childVector b4319 [129990601,100646856,199721154,41397188,268433349,67108673]
private def b4325 := child b4319 646831 4
private def cb4325 := childVector b4325 [129990601,1031800773,100646856,199721154,268433349,1073739717,1324709829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4325 : Safe b4325 := verifySplit b4325 (join (verifyGroup cb4325 0 2 89 12637819627467516481530101856571438441462026027110022262407942027024565967986312527022617863317) (verifyGroup cb4325 2 5 33 29981054259084501969))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4319 : Safe b4319 := verifySplit b4319 (join (verifyGroup cb4319 0 3 5 18) (join (singleton hb4325) (verifyGroup cb4319 4 2 17 61660476409242)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4318 : Safe b4318 := verifySplit b4318 (join (singleton hb4319) (verifyGroup cb4318 1 4 8 104))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4288 : Safe b4288 := verifySplit b4288 (join (verifyGroup cb4288 0 4 29 393153025154577) (singleton hb4318))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4276 : Safe b4276 := verifySplit b4276 (join (verifyGroup cb4276 0 2 11 6671) (join (singleton hb4288) (verifyGroup cb4276 3 2 2 0)))
private def b4476 := child b4275 126943 5
private def cb4476 := childVector b4476 [8388561,33554387,16775109,67100615,41397188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4476 : Safe b4476 := verifySplit b4476 (join (verifyGroup cb4476 0 1 96 350731411044816553231810311917715603757798494987558018081951700928610473041) (verifyGroup cb4476 1 4 35 10888762674145882748801859))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4275 : Safe b4275 := verifySplit b4275 (join (singleton hb4276) (join (verifyGroup cb4275 1 1 1 0) (join (singleton hb4476) (verifyGroup cb4275 3 2 2 3))))
private def b4726 := child b69 24571 2
private def cb4726 := childVector b4726 [50331602,49938379,299630540,73021891,110395337,438131652,164299329,129990601,193462593,570232385,67100615,50321349,399426113,301928390,603856839,113223107]
private def b4822 := child b4726 1048447 7
private def cb4822 := childVector b4822 [1207959509,299630540,110395337,438131652,164299329,129990601,1031800773,1559887819,193462593,570232385,399426113,301928390,603856839,113223107,134201153,402603585]
private def b4847 := child b4822 2031103 9
private def cb4847 := childVector b4847 [3196059601,1207959509,299630540,1766326221,438131652,1752526790,3505053639,399426113,301928390,603856839,1811570631,402603585,1039924675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4847 : Safe b4847 := verifySplit b4847 (join (verifyGroup cb4847 0 11 90 5764050666223925797699735839403401894216529702374443420418986060467303686179086) (verifyGroup cb4847 11 2 40 5739748360791719897908577043347))
private def b5014 := child b4822 2096893 1
private def cb5014 := childVector b5014 [3196059601,1207959509,299630540,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,570232385,399426113,301928390,603856839,1811570631,805206849,2415620673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5014 : Safe b5014 := verifySplit b5014 (join (verifyGroup cb5014 0 12 86 3174320386268167477825084834475113524591851414253368815886934806582482274574) (verifyGroup cb5014 12 4 33 8709221444375857141241763861))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4822 : Safe b4822 := verifySplit b4822 (join (verifyGroup cb4822 0 5 24 17116835793243458530383420) (join (singleton hb4847) (join (verifyGroup cb4822 6 8 36 195586335674193067023142460) (join (singleton hb5014) (verifyGroup cb4822 15 1 8 19)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb4726 : Safe b4726 := verifySplit b4726 (join (verifyGroup cb4726 0 10 95 1018173231027706412311750652479902621740810848527248504824907566358781761055) (join (singleton hb4822) (verifyGroup cb4726 11 5 41 69059904770965455564538783)))
private def b5183 := child b69 36857 1
private def cb5183 := childVector b5183 [8388561,33554387,50331602,12484553,49938379,9199559,8124357,16775109,67100615,12581315,37741508,28306114]
private def b5184 := child b5183 131071 17
private def cb5184 := childVector b5184 [33554387,50331602,12484553,49938379,9199559,73021891,110395337,129990601,16775109,67100615,12581315,37741508,28306114]
private def b5185 := child b5184 524287 19
private def cb5185 := childVector b5185 [50331602,49938379,73021891,110395337,129990601,193462593,67100615,37741508,67108673,201326145]
private def b5245 := child b5185 589711 4
private def cb5245 := childVector b5245 [50331602,49938379,73021891,110395337,129990601,193462593,67100615,268433349,67108673,201326145,75482945]
private def b5246 := child b5245 786431 18
private def cb5246 := childVector b5246 [73021891,129990601,67100615,268433349,67108673,75482945]
private def b5266 := child b5246 1048447 7
private def cb5266 := childVector b5266 [73021891,129990601,570232385,268433349,67108673,75482945,134201153]
private def b5383 := child b5266 1179421 1
private def cb5383 := childVector b5383 [129990601,1031800773,570232385,268433349,1073739717,134201153,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5383 : Safe b5383 := verifySplit b5383 (join (verifyGroup cb5383 0 5 54 239562167553168490225826410387212611916625) (verifyGroup cb5383 5 2 80 47002552103125689872679493188636687192033344022551550060200677139))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5266 : Safe b5266 := verifySplit b5266 (join (verifyGroup cb5266 0 4 32 6595360303740153803471) (join (verifyGroup cb5266 4 1 84 1064687349580847591215524231754468254626299571384243578567357928143) (join (singleton hb5383) (verifyGroup cb5266 6 1 3 9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5246 : Safe b5246 := verifySplit b5246 (join (verifyGroup cb5246 0 2 19 484849175819) (join (singleton hb5266) (join (verifyGroup cb5246 3 2 92 1666610144091314068147243622299016878188094301027149331113356885062188020481164702) (verifyGroup cb5246 5 1 16 77315285581))))
private def b5629 := child b5245 780287 11
private def cb5629 := childVector b5629 [129990601,67100615,268433349,67108673,75482945]
private def b5631 := child b5629 1048447 7
private def cb5631 := childVector b5631 [129990601,570232385,268433349,67108673,75482945,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5631 : Safe b5631 := verifySplit b5631 (join (verifyGroup cb5631 0 4 24 1018940939486627209) (verifyGroup cb5631 4 2 94 807456996748109736025552827380716915868615290872784676054985826915871675345))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5629 : Safe b5629 := verifySplit b5629 (join (verifyGroup cb5629 0 1 1 0) (join (singleton hb5631) (verifyGroup cb5629 2 3 41 15576384380493244877028102845466)))
private def b5810 := child b5245 1048447 7
private def cb5810 := childVector b5810 [73021891,110395337,129990601,193462593,268433349,67108673,201326145,75482945,134201153,402603585]
private def b5811 := child b5810 1140967 3
private def cb5811 := childVector b5811 [129990601,268433349,201326145,75482945,134201153,402603585]
private def b5825 := child b5811 1179421 1
private def cb5825 := childVector b5825 [129990601,268433349,201326145,134201153,402603585,150965825]
private def b5826 := child b5825 2031103 9
private def cb5826 := childVector b5826 [268433349,1073739717,201326145,134201153,402603585,150965825,1039924675]
private def b5834 := child b5826 2096893 1
private def cb5834 := childVector b5834 [268433349,1073739717,201326145,1752525251,2415454149,1039924675,805206849]
private def b5835 := child b5834 4194271 5
private def cb5835 := childVector b5835 [1073739717,1752525251,2415454149,1039924675,805206849,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5835 : Safe b5835 := verifySplit b5835 (join (verifyGroup cb5835 0 3 39 50708234416704410823795098817101) (verifyGroup cb5835 3 3 67 324724134866264856547009878057169548033774384461))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5834 : Safe b5834 := verifySplit b5834 (join (singleton hb5835) (verifyGroup cb5834 1 6 28 824340626339109636873))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5826 : Safe b5826 := verifySplit b5826 (join (verifyGroup cb5826 0 3 7 13) (join (singleton hb5834) (verifyGroup cb5826 4 3 83 30571427492994715618902130860992129671283806855722399128271562320038)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5825 : Safe b5825 := verifySplit b5825 (join (singleton hb5826) (verifyGroup cb5825 1 5 70 40563294242633199475773754745897160163511681791197138695))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5811 : Safe b5811 := verifySplit b5811 (join (verifyGroup cb5811 0 3 13 183053) (join (singleton hb5825) (verifyGroup cb5811 4 2 4 9)))
private def b6139 := child b5810 1048573 1
private def cb6139 := childVector b6139 [73021891,110395337,438131652,129990601,193462593,570232385,268433349,75482945,134201153,402603585,402651969]
private def b6229 := child b6139 1179421 1
private def cb6229 := childVector b6229 [110395337,438131652,129990601,193462593,570232385,268433349,134201153,402603585,402651969,150965825]
private def b6257 := child b6229 2031103 9
private def cb6257 := childVector b6257 [438131652,268433349,134201153,402603585,402651969,150965825,1039924675]
private def b6274 := child b6257 2096893 1
private def cb6274 := childVector b6274 [3196059601,1766326221,438131652,1752526790,3505053639,268433349,4294934473,2130690113,402651969,2415454149,1039924675,805206849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6274 : Safe b6274 := verifySplit b6274 (join (verifyGroup cb6274 0 11 91 7817466424990614429651181244943882635576576666267383212433222708) (verifyGroup cb6274 11 1 8 5645))
private def b6376 := child b6257 2358841 1
private def cb6376 := childVector b6376 [3196059601,1766326221,438131652,1752526790,3505053639,268433349,2130690113,402603585,402651969,1039924675,1207726531]
private def b6382 := child b6376 4194271 5
private def cb6382 := childVector b6382 [3196059601,1766326221,7065305039,1752526790,3505053639,1039924675,1207726531,2147466691]
private def b6391 := child b6382 16248823 3
private def cb6391 := childVector b6391 [3196059601,1766326221,7065305039,1752526790,3505053639,25766633415,2147466691]
private def b6420 := child b6391 33554167 3
private def cb6420 := childVector b6420 [137438953439,51136954325,37681627091,112161718220,25766633415,137438560203,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6420 : Safe b6420 := verifySplit b6420 (join (verifyGroup cb6420 0 7 36 1624900297269014745156) (verifyGroup cb6420 7 2 66 3368947185634383130530199765564273580438225477894865))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6391 : Safe b6391 := verifySplit b6391 (join (verifyGroup cb6391 0 6 28 133039360850542571120519) (singleton hb6420))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6382 : Safe b6382 := verifySplit b6382 (join (verifyGroup cb6382 0 5 8 914) (join (singleton hb6391) (verifyGroup cb6382 6 2 37 2013550967950664157706707859)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6376 : Safe b6376 := verifySplit b6376 (join (verifyGroup cb6376 0 5 5 12) (join (singleton hb6382) (verifyGroup cb6376 6 5 47 673603840228715888715280553498)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6257 : Safe b6257 := verifySplit b6257 (join (verifyGroup cb6257 0 2 16 5778474) (join (singleton hb6274) (join (verifyGroup cb6257 3 2 2 0) (join (singleton hb6376) (verifyGroup cb6257 6 1 1 0)))))
private def b6616 := child b6229 2096893 1
private def cb6616 := childVector b6616 [438131652,1031800773,1559887819,193462593,570232385,268433349,402651969,150965825,805206849]
private def b6647 := child b6616 2358841 1
private def cb6647 := childVector b6647 [3196059601,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,193462593,570232385,268433349,2130690113,402651969,805206849,1207726531]
private def b6681 := child b6647 4194271 5
private def cb6681 := childVector b6681 [3196059601,1766326221,7065305039,1752526790,3505053639,1031800773,1559887819,570232385,805206849,1207726531,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6681 : Safe b6681 := verifySplit b6681 (join (verifyGroup cb6681 0 7 23 257287967288329106) (join (verifyGroup cb6681 7 1 74 341988962635132488883644276932161625720151649506342499) (join (verifyGroup cb6681 8 1 64 16860096770700546026306529663900923698155397857870455751) (verifyGroup cb6681 9 2 39 8047975616094869107648803155))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6647 : Safe b6647 := verifySplit b6647 (join (verifyGroup cb6647 0 9 33 6505969933564572478476) (join (singleton hb6681) (verifyGroup cb6647 10 4 35 5141680071025758144972190)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6616 : Safe b6616 := verifySplit b6616 (join (verifyGroup cb6616 0 7 30 1832614093198920) (join (singleton hb6647) (verifyGroup cb6616 8 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6229 : Safe b6229 := verifySplit b6229 (join (verifyGroup cb6229 0 2 27 736602645573501775) (join (singleton hb6257) (join (verifyGroup cb6229 3 3 8 60) (join (singleton hb6616) (verifyGroup cb6229 7 3 39 240042494316614724692)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6139 : Safe b6139 := verifySplit b6139 (join (verifyGroup cb6139 0 7 89 1317423763965110964143339173198131300110966715888822040720337) (join (singleton hb6229) (verifyGroup cb6139 8 3 12 6671)))
private def b6970 := child b5810 1179421 1
private def cb6970 := childVector b6970 [110395337,438131652,129990601,193462593,570232385,268433349,201326145,134201153,402603585,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb6970 : Safe b6970 := verifySplit b6970 (join (verifyGroup cb6970 0 2 50 1163605981110862991369328720379224781) (verifyGroup cb6970 2 8 90 6515171886605306914396563959027535693688908321586486801))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5810 : Safe b5810 := verifySplit b5810 (join (singleton hb5811) (join (verifyGroup cb5810 1 4 12 11294) (join (singleton hb6139) (join (verifyGroup cb5810 6 1 1 0) (join (singleton hb6970) (verifyGroup cb5810 8 2 6 13))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5245 : Safe b5245 := verifySplit b5245 (join (singleton hb5246) (join (singleton hb5629) (join (verifyGroup cb5245 2 4 19 77385275917) (join (singleton hb5810) (join (verifyGroup cb5245 7 1 1 0) (join (verifyGroup cb5245 8 1 96 424054585195971676781780475824350162034005291146713544927109472770957808467) (verifyGroup cb5245 9 2 22 57186443093410)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5185 : Safe b5185 := verifySplit b5185 (join (verifyGroup cb5185 0 7 59 23367740600650132715146477861211919) (join (singleton hb5245) (verifyGroup cb5185 8 2 9 591)))
private def b7246 := child b5184 195071 9
private def cb7246 := childVector b7246 [33554387,129990601,67100615,37741508,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7246 : Safe b7246 := verifySplit b7246 (join (verifyGroup cb7246 0 3 86 1454618551557639964378010194361778174427259922902452006621812995550901327) (verifyGroup cb7246 3 2 13 303854285))
private def b7432 := child b5184 262111 5
private def cb7432 := childVector b7432 [33554387,50331602,49938379,73021891,110395337,129990601,193462593,37741508,28306114,268433349,33550145]
private def b7433 := child b7432 524287 19
private def cb7433 := childVector b7433 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,570232385,37741508,452898758,268433349,67108673,201326145]
private def b7600 := child b7433 589711 4
private def cb7600 := childVector b7600 [3196059601,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,570232385,4294934473,2130690113,6441639879,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7600 : Safe b7600 := verifySplit b7600 (join (verifyGroup cb7600 0 7 60 937604253358212203370356179033913308204) (verifyGroup cb7600 7 5 77 34557782824013486561058975964408803446775626792174021346449))
private def b7743 := child b7433 1048573 1
private def cb7743 := childVector b7743 [73021891,110395337,438131652,129990601,1031800773,193462593,570232385,452898758,268433349,402651969]
private def b7827 := child b7743 2031103 9
private def cb7827 := childVector b7827 [1766326221,438131652,1752526790,2415460298,452898758,268433349,2130690113,402651969,1039924675]
private def b7836 := child b7827 4194271 5
private def cb7836 := childVector b7836 [3196059601,1766326221,438131652,1752526790,3505053639,2415460298,452898758,3623190473,402651969,1039924675,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7836 : Safe b7836 := verifySplit b7836 (join (verifyGroup cb7836 0 10 87 193309704738103581784092635777605392865162047296538948686062644) (verifyGroup cb7836 10 1 11 6673))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7827 : Safe b7827 := verifySplit b7827 (join (verifyGroup cb7827 0 5 8 6320) (join (singleton hb7836) (verifyGroup cb7827 6 3 14 3937814)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7743 : Safe b7743 := verifySplit b7743 (join (verifyGroup cb7743 0 3 83 138596780427566492514940139286710998145581009058487404784732015272787) (join (singleton hb7827) (verifyGroup cb7743 4 6 21 1242330301842)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7433 : Safe b7433 := verifySplit b7433 (join (verifyGroup cb7433 0 2 90 11215629702908282763766763240991893532270858144686255402807195183641679) (join (verifyGroup cb7433 2 6 76 26344282927466477751138526483749020803651865830479) (join (singleton hb7600) (join (verifyGroup cb7433 9 2 5 22) (join (singleton hb7743) (verifyGroup cb7433 12 1 1 0))))))
private def b7982 := child b7432 589711 4
private def cb7982 := childVector b7982 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,268433349,75482945]
private def b8056 := child b7982 1179421 1
private def cb8056 := childVector b8056 [110395337,438131652,129990601,193462593,570232385,268433349,150965825]
private def b8077 := child b8056 2031103 9
private def cb8077 := childVector b8077 [438131652,268433349,150965825,1039924675]
private def b8085 := child b8077 2358841 1
private def cb8085 := childVector b8085 [3196059601,1766326221,438131652,1752526790,268433349,2130690113,1039924675,1207726531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8085 : Safe b8085 := verifySplit b8085 (join (verifyGroup cb8085 0 4 4 12) (join (verifyGroup cb8085 4 2 95 6633441103505239698608656383202615817101651960213499510625635703432733847) (verifyGroup cb8085 6 2 19 125863953)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8077 : Safe b8077 := verifySplit b8077 (join (verifyGroup cb8077 0 2 7 30) (join (singleton hb8085) (verifyGroup cb8077 3 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8056 : Safe b8056 := verifySplit b8056 (join (verifyGroup cb8056 0 2 20 218914785428301) (join (singleton hb8077) (verifyGroup cb8056 3 4 28 108420681621342252)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7982 : Safe b7982 := verifySplit b7982 (join (verifyGroup cb7982 0 8 73 115743922952935458999449598805457424598189992213483748262712013) (singleton hb8056))
private def b8245 := child b7432 524221 1
private def cb8245 := childVector b8245 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,570232385,37741508,452898758,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8245 : Safe b8245 := verifySplit b8245 (join (verifyGroup cb8245 0 8 85 476169717498740559778245096924842208355981704714172255210473685837) (verifyGroup cb8245 8 3 31 130150671350011169049))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb7432 : Safe b7432 := verifySplit b7432 (join (singleton hb7433) (join (verifyGroup cb7432 1 6 11 9227) (join (singleton hb7982) (join (verifyGroup cb7432 8 2 12 29405773) (singleton hb8245)))))
private def b8363 := child b5184 196583 3
private def cb8363 := childVector b8363 [33554387,73021891,129990601,37741508,268433349,201300932]
private def b8364 := child b8363 524287 19
private def cb8364 := childVector b8364 [129990601,1031800773,570232385,268433349,201300932,1073739717]
private def b8428 := child b8364 3145327 4
private def cb8428 := childVector b8428 [1031800773,570232385,2415460298,268433349,2130690113,1073739717]
private def b8439 := child b8428 4194271 5
private def cb8439 := childVector b8439 [2415460298,9661841356,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8439 : Safe b8439 := verifySplit b8439 (join (verifyGroup cb8439 0 3 30 16735002447570385594501) (verifyGroup cb8439 3 1 71 113257577905840072387361567522577220908256250814330969474955))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8428 : Safe b8428 := verifySplit b8428 (join (verifyGroup cb8428 0 3 10 361283) (join (singleton hb8439) (verifyGroup cb8428 4 2 5 22)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8364 : Safe b8364 := verifySplit b8364 (join (verifyGroup cb8364 0 4 63 32495776210178870470930981882470699395874736734671) (join (singleton hb8428) (verifyGroup cb8364 5 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8363 : Safe b8363 := verifySplit b8363 (join (singleton hb8364) (verifyGroup cb8363 1 5 90 13443637284388371213069217365546713005600736112275472540692012705202677462636013446))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5184 : Safe b5184 := verifySplit b5184 (join (singleton hb5185) (join (verifyGroup cb5184 1 1 1 0) (join (singleton hb7246) (join (verifyGroup cb5184 3 5 86 23626225258777604919775888732918392086799196424923670691386847693738) (join (singleton hb7432) (join (verifyGroup cb5184 9 1 1 0) (join (singleton hb8363) (join (verifyGroup cb5184 11 1 67 2375319291145573012111257243896956299879224951637) (verifyGroup cb5184 12 1 52 14633246401650132748324207661749093325)))))))))
private def b8816 := child b5183 143743 7
private def cb8816 := childVector b8816 [33554387,50331602,12484553,49938379,16775109,67100615,12581315,37741508,28306114,73596355]
private def b8817 := child b8816 524287 19
private def cb8817 := childVector b8817 [50331602,49938379,129990601,67100615,37741508,73596355,67108673]
private def b8852 := child b8817 589711 4
private def cb8852 := childVector b8852 [50331602,49938379,129990601,193462593,67100615,73596355,67108673,201326145,75482945]
private def b8853 := child b8852 786431 18
private def cb8853 := childVector b8853 [129990601,67100615,73596355,67108673,75482945]
private def b8855 := child b8853 1048447 7
private def cb8855 := childVector b8855 [129990601,73596355,67108673,75482945,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8855 : Safe b8855 := verifySplit b8855 (join (verifyGroup cb8855 0 3 90 24409059620089740717892307846038374453046201967934414037610201886987049114432721479066) (verifyGroup cb8855 3 2 21 409890706409469293131))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8853 : Safe b8853 := verifySplit b8853 (join (verifyGroup cb8853 0 1 1 0) (join (singleton hb8855) (verifyGroup cb8853 2 3 45 1619690836331780665447555113995000235187840393)))
private def b9101 := child b8852 1048447 7
private def cb9101 := childVector b9101 [129990601,193462593,73596355,67108673,201326145,75482945,134201153]
private def b9176 := child b9101 1048573 1
private def cb9176 := childVector b9176 [129990601,193462593,73596355,75482945,134201153,402603585,402651969]
private def b9185 := child b9176 1149943 3
private def cb9185 := childVector b9185 [129990601,193462593,75482945,134201153,402603585,402651969,588770755,441578049]
private def b9198 := child b9185 1179421 1
private def cb9198 := childVector b9198 [129990601,1031800773,193462593,134201153,402603585,402651969,588770755,441578049,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9198 : Safe b9198 := verifySplit b9198 (join (verifyGroup cb9198 0 6 96 26828350926126065313468967379193238663241457048789176625231528475273243383605289811) (verifyGroup cb9198 6 3 20 189348383828))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9185 : Safe b9185 := verifySplit b9185 (join (verifyGroup cb9185 0 2 12 975) (join (singleton hb9198) (verifyGroup cb9185 3 5 10 15)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9176 : Safe b9176 := verifySplit b9176 (join (verifyGroup cb9176 0 2 8 1165) (join (singleton hb9185) (verifyGroup cb9176 3 4 46 13313533872218136488567763)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9101 : Safe b9101 := verifySplit b9101 (join (verifyGroup cb9101 0 3 74 1306743128388677898683422325039818230205764) (join (singleton hb9176) (verifyGroup cb9101 4 3 25 193960798947230)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8852 : Safe b8852 := verifySplit b8852 (join (singleton hb8853) (join (verifyGroup cb8852 1 3 89 4935346410731636405726680042342018651223443408378415399100294918360483727) (join (singleton hb9101) (verifyGroup cb8852 5 4 52 2110087109800945337552577566710285))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8817 : Safe b8817 := verifySplit b8817 (join (verifyGroup cb8817 0 4 34 52186074369648671164045) (join (singleton hb8852) (verifyGroup cb8817 5 2 7 4630)))
private def b9511 := child b8816 262111 5
private def cb9511 := childVector b9511 [33554387,50331602,49938379,129990601,193462593,37741508,28306114,73596355,33550145]
private def b9512 := child b9511 524287 19
private def cb9512 := childVector b9512 [50331602,49938379,129990601,193462593,37741508,73596355,441578436,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9512 : Safe b9512 := verifySplit b9512 (join (verifyGroup cb9512 0 7 73 77550992917136116406943362687722080250045657712267) (verifyGroup cb9512 7 2 77 443083288275230830622724019913482075809312698109266363089))
private def b9774 := child b9511 524221 1
private def cb9774 := childVector b9774 [33554387,50331602,49938379,129990601,193462593,37741508,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9774 : Safe b9774 := verifySplit b9774 (join (verifyGroup cb9774 0 6 89 6321646812113883474871111289180788563263649938600984927620928955605) (verifyGroup cb9774 6 1 9 719))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb9511 : Safe b9511 := verifySplit b9511 (join (singleton hb9512) (join (verifyGroup cb9511 1 5 96 140086822109631852916518904756471134201850172937648096967101603794031658447636532725769) (join (verifyGroup cb9511 6 2 15 38806291149) (singleton hb9774))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb8816 : Safe b8816 := verifySplit b8816 (join (singleton hb8817) (join (verifyGroup cb8816 1 3 56 560325754129274254406742163439251112102905758) (join (singleton hb9511) (join (verifyGroup cb8816 5 2 68 9953790166784683881559814854409195039369080231990353329283229342) (verifyGroup cb8816 7 3 66 10581297560309299388951116203516535889235712299606865)))))
private def b10007 := child b5183 126943 5
private def cb10007 := childVector b10007 [33554387,50331602,12484553,49938379,9199559,73021891,110395337,16775109,67100615,12581315,37741508,28306114]
private def b10008 := child b10007 524287 19
private def cb10008 := childVector b10008 [50331602,49938379,73021891,110395337,67100615,37741508,67108673,201326145]
private def b10033 := child b10008 589711 4
private def cb10033 := childVector b10033 [50331602,49938379,73021891,110395337,67100615,67108673,201326145,75482945]
private def b10120 := child b10033 1048447 7
private def cb10120 := childVector b10120 [73021891,110395337,67108673,201326145,75482945,134201153,402603585]
private def b10174 := child b10120 1048573 1
private def cb10174 := childVector b10174 [73021891,110395337,438131652,75482945,134201153,402603585,402651969]
private def b10201 := child b10174 1179421 1
private def cb10201 := childVector b10201 [110395337,438131652,1039916999,134201153,402603585,402651969,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10201 : Safe b10201 := verifySplit b10201 (join (verifyGroup cb10201 0 6 96 22498020198554446766985826664406648082367243339410115430328969) (verifyGroup cb10201 6 1 12 2368531))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10174 : Safe b10174 := verifySplit b10174 (join (verifyGroup cb10174 0 3 26 64593001144902035087) (join (singleton hb10201) (verifyGroup cb10174 4 3 6 11)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10120 : Safe b10120 := verifySplit b10120 (join (verifyGroup cb10120 0 2 53 4768940671520310258662636853826001553037) (join (singleton hb10174) (verifyGroup cb10120 3 4 33 5325354595958049039522)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10033 : Safe b10033 := verifySplit b10033 (join (verifyGroup cb10033 0 4 86 3687321965964293820440482299562570851752435366880055535839006558029627753538939695230371508685) (join (singleton hb10120) (verifyGroup cb10033 5 3 27 5338046863809351029325)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10008 : Safe b10008 := verifySplit b10008 (join (verifyGroup cb10008 0 5 24 2018782671422859) (join (singleton hb10033) (verifyGroup cb10008 6 2 4 329)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10007 : Safe b10007 := verifySplit b10007 (join (singleton hb10008) (join (verifyGroup cb10007 1 6 30 10639812389934574438038) (join (verifyGroup cb10007 7 2 91 7981994561980628721515198613228916824904588495675589668409545859845371221) (verifyGroup cb10007 9 3 59 10270678269643631049074197347729879043158370861901))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb5183 : Safe b5183 := verifySplit b5183 (join (singleton hb5184) (join (verifyGroup cb5183 1 4 60 8558788190675488902636061026675596518769681) (join (singleton hb8816) (join (singleton hb10007) (verifyGroup cb5183 7 5 87 76508327672292792115543936173090437538403912451155)))))
private def b10647 := child b69 110573 1
private def cb10647 := childVector b10647 [8388561,9199559,8124357,16775109]
private def b10657 := child b10647 126943 5
private def cb10657 := childVector b10657 [8388561,33554387,9199559,16775109,28306626]
private def b10658 := child b10657 131071 17
private def cb10658 := childVector b10658 [33554387,9199559,16775109,28306626]
private def b10660 := child b10658 143743 7
private def cb10660 := childVector b10660 [33554387,16775109,67100615,28306626,73596355]
private def b10662 := child b10660 262111 5
private def cb10662 := childVector b10662 [33554387,28306626,113226692,73596355,33550145]
private def b10667 := child b10662 442291 2
private def cb10667 := childVector b10667 [33554387,73596355,33550145]
private def b10679 := child b10667 524221 1
private def cb10679 := childVector b10679 [33554387,268433349,73596355]
private def b10680 := child b10679 524287 19
private def cb10680 := childVector b10680 [1039916999,268433349,73596355,905811909,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10680 : Safe b10680 := verifySplit b10680 (join (verifyGroup cb10680 0 4 31 6553369232335637203772) (verifyGroup cb10680 4 2 86 48127935864358598785635505729073339517105884421796611340938452820429))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10679 : Safe b10679 := verifySplit b10679 (join (singleton hb10680) (verifyGroup cb10679 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10667 : Safe b10667 := verifySplit b10667 (join (verifyGroup cb10667 0 2 11 428299) (singleton hb10679))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10662 : Safe b10662 := verifySplit b10662 (join (verifyGroup cb10662 0 1 4 779) (join (singleton hb10667) (verifyGroup cb10662 2 3 19 767771741484)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10660 : Safe b10660 := verifySplit b10660 (join (verifyGroup cb10660 0 1 1 0) (join (singleton hb10662) (verifyGroup cb10660 2 3 6 406)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10658 : Safe b10658 := verifySplit b10658 (join (verifyGroup cb10658 0 1 1 0) (join (singleton hb10660) (verifyGroup cb10658 2 2 6 781)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10657 : Safe b10657 := verifySplit b10657 (join (singleton hb10658) (verifyGroup cb10657 1 4 7 790))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10647 : Safe b10647 := verifySplit b10647 (join (verifyGroup cb10647 0 2 9 50573) (join (singleton hb10657) (verifyGroup cb10647 3 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb69 : Safe b69 := verifySplit b69 (join (verifyGroup cb69 0 1 36 136313672823748927185618323) (join (singleton hb106) (join (verifyGroup cb69 2 1 1 0) (join (singleton hb3593) (join (verifyGroup cb69 4 2 6 26) (join (singleton hb3773) (join (singleton hb4275) (join (verifyGroup cb69 8 1 96 19585768493017204985460557015561053396802464207444475870553297) (join (verifyGroup cb69 9 2 20 154854175769) (join (singleton hb4726) (join (singleton hb5183) (join (singleton hb10647) (verifyGroup cb69 14 2 2 0)))))))))))))
private def b10844 := child b68 6737 1
private def cb10844 := childVector b10844 [8388561,33554387,50331602,12484553,49938379,8124357,6898628]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb10844 : Safe b10844 := verifySplit b10844 (join (verifyGroup cb10844 0 5 63 191704275630907040030593769440546968783) (join (verifyGroup cb10844 5 1 94 4435254162418227733633711283155353794033073081800878647479653770028369) (verifyGroup cb10844 6 1 33 20268534808499795)))
private def b11039 := child b68 7933 1
private def cb11039 := childVector b11039 [8388561,3121095,12484553,4718541,18874319,9199559,1724867,2587330,2358849,7076673,4061635,12185027]
private def b11060 := child b11039 48767 7
private def cb11060 := childVector b11060 [8388561,33554387,9199559,4061635,12185027,48740293,18726465]
private def b11061 := child b11060 131071 17
private def cb11061 := childVector b11061 [33554387,50331602,9199559,64987079,12185027,48740293,18726465]
private def b11070 := child b11061 143743 7
private def cb11070 := childVector b11070 [33554387,50331602,100646856,150970311,64987079,48740293,199749574,299624389,268433349,73596355]
private def b11071 := child b11070 524287 19
private def cb11071 := childVector b11071 [50331602,100646856,150970311,64987079,48740293,199749574,299624389,268433349,73596355,441578436,67108673,201326145]
private def b11117 := child b11071 1015423 7
private def cb11117 := childVector b11117 [1610350540,199749574,299624389,268433349,441578436,1073739717,201326145,519896515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11117 : Safe b11117 := verifySplit b11117 (join (verifyGroup cb11117 0 4 94 1621518163563213178328584514324510608680225621862686746528184535511185187988638) (verifyGroup cb11117 4 4 15 38957420043))
private def b11263 := child b11071 1149943 3
private def cb11263 := childVector b11263 [1610350540,150970311,199749574,299624389,268433349,1073739717,201326145,588770755,441578049]
private def b11270 := child b11263 3121087 6
private def cb11270 := childVector b11270 [1610350540,4294934473,1073739717,588770755,441578049,4793989571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11270 : Safe b11270 := verifySplit b11270 (join (verifyGroup cb11270 0 4 80 44829434405876703371141762496656802933508420547957578112521) (verifyGroup cb11270 4 2 19 5128152769401423))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11263 : Safe b11263 := verifySplit b11263 (join (verifyGroup cb11263 0 2 6 167446) (join (singleton hb11270) (verifyGroup cb11263 3 6 77 3624241832648887348237360683068763602215272232370360809622797)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11071 : Safe b11071 := verifySplit b11071 (join (verifyGroup cb11071 0 3 45 9516062040670150397711895762445) (join (singleton hb11117) (join (verifyGroup cb11071 4 4 36 2853633146360506442458473718351) (join (singleton hb11263) (verifyGroup cb11071 9 3 37 1628386605136679506920399094007590)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11070 : Safe b11070 := verifySplit b11070 (join (singleton hb11071) (join (verifyGroup cb11070 1 3 36 831221125876893282297743) (join (verifyGroup cb11070 4 1 90 668500363946539236918314542278859329778086690301393012334265425) (verifyGroup cb11070 5 5 28 232821610617357))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11061 : Safe b11061 := verifySplit b11061 (join (verifyGroup cb11061 0 2 8 17) (join (singleton hb11070) (verifyGroup cb11061 3 4 10 1682)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11060 : Safe b11060 := verifySplit b11060 (join (singleton hb11061) (verifyGroup cb11060 1 6 48 3576220821051057154108828663416998))
private def b11809 := child b11039 36857 1
private def cb11809 := childVector b11809 [8388561,33554387,50331602,12484553,49938379,9199559,73021891,64987079,12185027,48740293,37741508,28306114]
private def b11810 := child b11809 131071 17
private def cb11810 := childVector b11810 [33554387,50331602,49938379,73021891,110395337,64987079,48740293,37741508,28306114,268433349]
private def b11811 := child b11810 524287 19
private def cb11811 := childVector b11811 [50331602,49938379,73021891,110395337,438131652,64987079,48740293,37741508,452898758,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11811 : Safe b11811 := verifySplit b11811 (join (verifyGroup cb11811 0 5 28 258582337877627258253) (join (verifyGroup cb11811 5 2 94 62307458179605174814580795639341630647045467293271153540046526427268051) (join (verifyGroup cb11811 7 3 84 299300430289298961840685903196196556138330784244966057983904335373019) (verifyGroup cb11811 10 2 19 155224769231))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11810 : Safe b11810 := verifySplit b11810 (join (singleton hb11811) (join (verifyGroup cb11810 1 6 20 39621813339531) (join (verifyGroup cb11810 7 1 83 1665956297645397889854249684150128156809338108089691219722539168567947735) (verifyGroup cb11810 8 2 28 2656529765998199924363))))
private def b12227 := child b11809 143743 7
private def cb12227 := childVector b12227 [33554387,50331602,49938379,64987079,48740293,37741508,28306114,73596355]
private def b12228 := child b12227 524287 19
private def cb12228 := childVector b12228 [50331602,49938379,64987079,48740293,37741508,73596355,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12228 : Safe b12228 := verifySplit b12228 (join (verifyGroup cb12228 0 3 95 27472225398856346919766640172381613806610609317909958589902623605132439859899597398731) (verifyGroup cb12228 3 5 41 419998361503884440348185276325397321))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12227 : Safe b12227 := verifySplit b12227 (join (singleton hb12228) (join (verifyGroup cb12227 1 5 76 214616958008420256416145705869965483912314525002135398697318376008104986562661487049) (verifyGroup cb12227 6 2 23 782208582463938900854862411)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11809 : Safe b11809 := verifySplit b11809 (join (singleton hb11810) (join (verifyGroup cb11809 1 4 59 573956721796689214102436244170070773177679259667) (join (singleton hb12227) (verifyGroup cb11809 6 6 26 1663603201167771071515436))))
private def b12498 := child b11039 63463 3
private def cb12498 := childVector b12498 [8388561,33554387,12484553,4718541,18874319,9199559,7076673,24369729]
private def b12499 := child b12498 131071 17
private def cb12499 := childVector b12499 [33554387,50331602,12484553,49938379,18874319,9199559,73021891,56613828,24369729,73109313]
private def b12521 := child b12499 143743 7
private def cb12521 := childVector b12521 [33554387,50331602,12484553,49938379,18874319,100646856,56613828,24369729,73109313,73596355]
private def b12595 := child b12521 195071 9
private def cb12595 := childVector b12595 [33554387,50331602,100646856,150970311,24369729,268433349,73596355]
private def b12596 := child b12595 524287 19
private def cb12596 := childVector b12596 [100646856,150970311,268433349,73596355,441578436,799010758,67108673,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12596 : Safe b12596 := verifySplit b12596 (join (verifyGroup cb12596 0 3 40 893143426003894474768962650928211) (join (verifyGroup cb12596 3 2 96 51683051391341755326813499671719035167323015610445073709216808923169158922837) (verifyGroup cb12596 5 4 19 5618119427738)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12595 : Safe b12595 := verifySplit b12595 (join (singleton hb12596) (verifyGroup cb12595 1 6 36 3990415912685707932650763))
private def b12823 := child b12521 380777 1
private def cb12823 := childVector b12823 [33554387,50331602,49938379,100646856,150970311,73596355,97478850]
private def b12824 := child b12823 524287 19
private def cb12824 := childVector b12824 [50331602,49938379,100646856,199721154,150970311,268433349,73596355,97478850,67108673,201326145]
private def b12825 := child b12824 786431 18
private def cb12825 := childVector b12825 [100646856,199721154,268433349,73596355,97478850,67108673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12825 : Safe b12825 := verifySplit b12825 (join (verifyGroup cb12825 0 5 46 744112914526167914469043217012344) (verifyGroup cb12825 5 1 66 3369346579602273905905275353570297003928448364773967))
private def b13024 := child b12824 1048573 1
private def cb13024 := childVector b13024 [100646856,199721154,150970311,268433349,73596355,441578436,97478850,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13024 : Safe b13024 := verifySplit b13024 (join (verifyGroup cb13024 0 6 93 790312217338553781321346003161019818934020197013847985177640136715) (verifyGroup cb13024 6 2 16 45907))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12824 : Safe b12824 := verifySplit b12824 (join (singleton hb12825) (join (verifyGroup cb12824 1 7 86 137733059046120501866991255176842376858522095865203330319) (join (singleton hb13024) (verifyGroup cb12824 9 1 1 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12823 : Safe b12823 := verifySplit b12823 (join (singleton hb12824) (verifyGroup cb12823 1 6 10 25264909))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12521 : Safe b12521 := verifySplit b12521 (join (verifyGroup cb12521 0 2 73 7854397257306754004099034159796877500329985113) (join (singleton hb12595) (join (verifyGroup cb12521 3 4 35 681353015652576550515523) (join (singleton hb12823) (verifyGroup cb12521 8 2 2 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12499 : Safe b12499 := verifySplit b12499 (join (verifyGroup cb12499 0 5 21 77316333585) (join (singleton hb12521) (verifyGroup cb12499 6 4 14 4404)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb12498 : Safe b12498 := verifySplit b12498 (join (singleton hb12499) (verifyGroup cb12498 1 7 96 131865346761428402239983600279384371387614450883650385592832773138078617121814))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb11039 : Safe b11039 := verifySplit b11039 (join (verifyGroup cb11039 0 1 20 39638299739023) (join (singleton hb11060) (join (verifyGroup cb11039 2 5 56 80155161909713879650452568287744239185034396822) (join (verifyGroup cb11039 7 1 57 1220232358936826823560211422158645162827) (join (singleton hb11809) (join (verifyGroup cb11039 9 1 8 74441) (join (singleton hb12498) (verifyGroup cb11039 11 1 1 0))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb68 : Safe b68 := verifySplit b68 (join (singleton hb69) (join (verifyGroup cb68 1 3 3 12) (join (singleton hb10844) (join (verifyGroup cb68 5 2 4 9) (join (singleton hb11039) (verifyGroup cb68 8 3 23 759941959439))))))
private def b13293 := child b15 6857 1
private def cb13293 := childVector b13293 [524237,507713,1755330]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13293 : Safe b13293 := verifySplit b13293 (join (verifyGroup cb13293 0 1 76 114757973417066981777831916588169384523219454946652664995341) (verifyGroup cb13293 1 2 44 424612267346249286823848314323258637))
private def b13415 := child b15 6737 1
private def cb13415 := childVector b13415 [524237,3121095,4718541,1170372,507713,1523265,1724610]
private def b13416 := child b13415 8191 13
private def cb13416 := childVector b13416 [8388561,3121095,12484553,4718541,1170372,8124357,1523265,9139906,1724610,6898628,16775109,12581315]
private def b13423 := child b13416 48767 7
private def cb13423 := childVector b13423 [8388561,8124357,6898628,16775109,12581315,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13423 : Safe b13423 := verifySplit b13423 (join (verifyGroup cb13423 0 2 18 109917197) (verifyGroup cb13423 2 4 84 1245155368979294305259365758781794201570439938118468559))
private def b13566 := child b13416 23801 1
private def cb13566 := childVector b13566 [8388561,33554387,50331602,12484553,49938379,6898628,16775109,12581315,6092994,18279106,36558275]
private def b13567 := child b13566 131071 17
private def cb13567 := childVector b13567 [33554387,50331602,12484553,49938379,16775109,67100615,12581315,18279106,36558275]
private def b13617 := child b13567 262111 5
private def cb13617 := childVector b13617 [33554387,50331602,49938379,165568455,36558275,268433349,33550145]
private def b13618 := child b13617 524287 19
private def cb13618 := childVector b13618 [50331602,49938379,165568455,328549953,584933319,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13618 : Safe b13618 := verifySplit b13618 (join (verifyGroup cb13618 0 6 27 5572591834978057254185648781) (verifyGroup cb13618 6 2 80 99440713324113077396347891175979867324561790139212490888720920639811756629))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13617 : Safe b13617 := verifySplit b13617 (join (singleton hb13618) (verifyGroup cb13617 1 6 21 79225155752455))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13567 : Safe b13567 := verifySplit b13567 (join (verifyGroup cb13567 0 4 49 114812393722516576234948980764095187) (join (singleton hb13617) (verifyGroup cb13567 5 4 49 155515051802118965199256633592822765389462)))
private def b13917 := child b13566 95203 2
private def cb13917 := childVector b13917 [33554387,50331602,49938379,165568455,16775109,67100615,48743875,146231747]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13917 : Safe b13917 := verifySplit b13917 (join (verifyGroup cb13917 0 4 91 1810284005853758748694532328879679385644502551989054020331656672927113659650380126083396185) (verifyGroup cb13917 4 4 27 1367731788581077078311501))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13566 : Safe b13566 := verifySplit b13566 (join (singleton hb13567) (join (verifyGroup cb13566 1 5 96 3668926369895240869699612149894520503623996631346522924209804024503511052081440988491399238188) (join (verifyGroup cb13566 6 2 25 2018077191994344273) (join (singleton hb13917) (verifyGroup cb13566 9 2 2 0)))))
private def b14039 := child b13416 26947 2
private def cb14039 := childVector b14039 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,8124357,9139906,16775109,12581315,37744067]
private def b14040 := child b14039 131071 17
private def cb14040 := childVector b14040 [33554387,50331602,12484553,49938379,18874319,9139906,16775109,67100615,12581315,37744067,62085826]
private def b14052 := child b14040 195071 9
private def cb14052 := childVector b14052 [33554387,50331602,129990601,16775109,67100615,12581315]
private def b14094 := child b14052 262111 5
private def cb14094 := childVector b14094 [33554387,50331602,129990601,165562309,268433349,33550145]
private def b14095 := child b14094 524287 19
private def cb14095 := childVector b14095 [129990601,882999241,165562309,268433349,799010758,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14095 : Safe b14095 := verifySplit b14095 (join (verifyGroup cb14095 0 5 84 9268205213299815719038661089639389564340408484807691809555512076179) (verifyGroup cb14095 5 2 67 845875717482477999915387336105908419430345880372883))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14094 : Safe b14094 := verifySplit b14094 (join (singleton hb14095) (verifyGroup cb14094 1 5 41 1426115560995792144420453367024))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14052 : Safe b14052 := verifySplit b14052 (join (verifyGroup cb14052 0 3 41 207834860018349744694097) (join (singleton hb14094) (verifyGroup cb14052 4 2 5 22)))
private def b14315 := child b14040 262111 5
private def cb14315 := childVector b14315 [33554387,50331602,49938379,18874319,129990601,62085826,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14315 : Safe b14315 := verifySplit b14315 (join (verifyGroup cb14315 0 3 33 5194339599182627797) (join (verifyGroup cb14315 3 3 69 2672132032780327043933552977598861747416158175380171) (verifyGroup cb14315 6 1 83 32989019638231984333815371723714764870161918688302545)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14040 : Safe b14040 := verifySplit b14040 (join (verifyGroup cb14040 0 2 11 721) (join (singleton hb14052) (join (verifyGroup cb14040 3 3 22 126149479754995218) (join (singleton hb14315) (verifyGroup cb14040 7 4 25 128861711002)))))
private def b14571 := child b14039 126943 5
private def cb14571 := childVector b14571 [8388561,33554387,50331602,12484553,49938379,18874319,16775109,67100615,12581315,37744067,62085826]
private def b14572 := child b14571 131071 17
private def cb14572 := childVector b14572 [33554387,50331602,49938379,18874319,16775109,67100615,37744067,165562309,62085826,268433349]
private def b14573 := child b14572 524287 19
private def cb14573 := childVector b14573 [50331602,49938379,299630540,67100615,37744067,165562309,62085826,268433349,67108673,201326145]
private def b14641 := child b14573 1048447 7
private def cb14641 := childVector b14641 [299630540,882999241,165562309,268433349,67108673,201326145,134201153,402603585]
private def b14682 := child b14641 1048573 1
private def cb14682 := childVector b14682 [3196059601,1207959509,299630540,882999241,1752201667,1314151233,1986748359,3942453825,1039916999,3119751111,1169906628,2339813317,268433349,4294934473,2130690113,402603585,402651969,1207956033]
private def b14754 := child b14682 4194271 5
private def cb14754 := childVector b14754 [3196059601,1207959509,1752201667,5297995722,10595991499,1314151233,10513210308,21026420677,1986748359,3942453825,16638672843,3119751111,2339813317,9662487492,1207956033,2147466691]
private def b14760 := child b14754 18874367 21
private def cb14760 := childVector b14760 [137438953439,272730423257,448563642315,266218766287,528277864393,549688180685,272696870853,137438560203]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14760 : Safe b14760 := verifySplit b14760 (join (verifyGroup cb14760 0 7 36 122837878228943473508947) (verifyGroup cb14760 7 1 88 535656260069552597385134208497020018196896840512516722020287839028760353920832981))
private def b15004 := child b14754 33554167 3
private def cb15004 := childVector b15004 [3196059601,51136954325,38352715731,5297995722,10595991499,10513210308,21026420677,3942453825,16638672843,3119751111,25766633415,9662487492,12884800065,51539200451]
private def b15005 := child b15004 49938431 17
private def cb15005 := childVector b15005 [137438953439,16638672843,25766633415,137438560203,68718933957,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15005 : Safe b15005 := verifySplit b15005 (join (verifyGroup cb15005 0 2 92 23505994436270203594448647927016142070613790853551712807946013247594477131475618) (verifyGroup cb15005 2 4 24 269775760284087412245261))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15004 : Safe b15004 := verifySplit b15004 (join (singleton hb15005) (join (verifyGroup cb15004 1 8 68 2614917185690263232459985118836409244523076) (verifyGroup cb15004 9 5 84 1250785272818359777848173456700102437700078620950334233)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14754 : Safe b14754 := verifySplit b14754 (join (verifyGroup cb14754 0 1 5 13) (join (singleton hb14760) (join (verifyGroup cb14754 2 12 60 56144020315743154323625586038209523210023501) (join (verifyGroup cb14754 14 1 59 41243374571851185083621847084160361002770723017941) (singleton hb15004)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14682 : Safe b14682 := verifySplit b14682 (join (verifyGroup cb14682 0 12 71 641939513765713647032705471177882503021690227508) (join (singleton hb14754) (verifyGroup cb14682 13 5 96 1943016306463859456291640054049353625897167612156332864267136957292124)))
private def b15379 := child b14641 2096893 1
private def cb15379 := childVector b15379 [1207959509,299630540,882999241,165562309,1314151233,1039916999,1169906628,268433349,1073739717,201326145,805206849]
private def b15383 := child b15379 2586911 5
private def cb15383 := childVector b15383 [1039916999,268433349,2130690113,1073739717,201326145,805206849,662249154]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15383 : Safe b15383 := verifySplit b15383 (join (verifyGroup cb15383 0 3 96 1999788731452455057302907773380732144034592398452022458812232131554970379) (verifyGroup cb15383 3 4 47 349863621728002152375753227))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15379 : Safe b15379 := verifySplit b15379 (join (verifyGroup cb15379 0 3 3 0) (join (singleton hb15383) (join (verifyGroup cb15379 4 5 31 73014487272) (verifyGroup cb15379 9 2 87 167297439413573995357813192867086873873666147110009520248632021))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14641 : Safe b14641 := verifySplit b14641 (join (verifyGroup cb14641 0 4 40 491301378748369019214404) (join (singleton hb14682) (join (verifyGroup cb14641 5 1 9 3341) (join (singleton hb15379) (verifyGroup cb14641 7 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14573 : Safe b14573 := verifySplit b14573 (join (verifyGroup cb14573 0 3 67 4530308933769222197281142264327435015374487) (join (singleton hb14641) (verifyGroup cb14573 4 6 77 343542621036216426468171494391085253180637841500926221839)))
private def b15770 := child b14572 262111 5
private def cb15770 := childVector b15770 [3196059601,1207959509,299630540,882999241,1752201667,1314151233,1986748359,1039916999,3119751111,1169906628,2339813317,268433349,2130690113,301951809,2415614916]
private def b15823 := child b15770 4194271 5
private def cb15823 := childVector b15823 [3196059601,1207959509,1752201667,5297995722,10595991499,1314151233,10513210308,21026420677,1986748359,3942453825,16638672843,3119751111,2339813317,6441639879,2415614916,4831229893,2147466691]
private def b15919 := child b15823 33554167 3
private def cb15919 := childVector b15919 [3196059601,38352715731,5297995722,10595991499,10513210308,21026420677,3942453825,16638672843,3119751111,6441639879,4831229893,12884800065]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15919 : Safe b15919 := verifySplit b15919 (join (verifyGroup cb15919 0 7 93 499302009393142853145317136010322535334904118925594440164737654354151053) (verifyGroup cb15919 7 5 62 568786722191137118347098819689215889020943))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15823 : Safe b15823 := verifySplit b15823 (join (verifyGroup cb15823 0 16 95 99717841606760167595042298377340872822371123484862054918968141516477905933) (singleton hb15919))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15770 : Safe b15770 := verifySplit b15770 (join (verifyGroup cb15770 0 11 52 123612665256441978307545396) (join (singleton hb15823) (verifyGroup cb15770 12 3 27 2643637687409501086)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14572 : Safe b14572 := verifySplit b14572 (join (singleton hb14573) (join (verifyGroup cb14572 1 3 47 111989114590613927553409602716619) (join (singleton hb15770) (verifyGroup cb14572 5 5 14 9442829))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14571 : Safe b14571 := verifySplit b14571 (join (singleton hb14572) (join (verifyGroup cb14571 1 5 44 22350724455014936917124440081) (verifyGroup cb14571 6 5 70 1686786986414856246972710507807099190260512513897425)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb14039 : Safe b14039 := verifySplit b14039 (join (singleton hb14040) (join (verifyGroup cb14039 1 6 45 128841501662112959102942884110019636) (join (singleton hb14571) (verifyGroup cb14039 8 4 17 1476953225))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13416 : Safe b13416 := verifySplit b13416 (join (verifyGroup cb13416 0 1 6 15) (join (singleton hb13423) (join (verifyGroup cb13416 2 4 40 1023962851306322675110712858) (join (singleton hb13566) (join (verifyGroup cb13416 7 1 1 0) (join (singleton hb14039) (verifyGroup cb13416 9 3 25 511181779)))))))
private def b16275 := child b13415 7933 1
private def cb16275 := childVector b16275 [8388561,3121095,12484553,4718541,1724610,6898628,4061635,12185027]
private def b16318 := child b16275 26947 2
private def cb16318 := childVector b16318 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,12185027,48740293]
private def b16319 := child b16318 131071 17
private def cb16319 := childVector b16319 [33554387,50331602,12484553,49938379,18874319,64987079,12185027,48740293,62085826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16319 : Safe b16319 := verifySplit b16319 (join (verifyGroup cb16319 0 4 87 487183020954963666466602988380098284498038114338281709096261370565461) (verifyGroup cb16319 4 5 64 656775146647808725491547729108373140799152998363849))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16318 : Safe b16318 := verifySplit b16318 (join (singleton hb16319) (verifyGroup cb16318 1 8 33 1968657443251994006986804))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16275 : Safe b16275 := verifySplit b16275 (join (verifyGroup cb16275 0 4 42 7606875842595346188183133685150) (join (singleton hb16318) (verifyGroup cb16275 5 3 38 52263376976142374011597)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb13415 : Safe b13415 := verifySplit b13415 (join (singleton hb13416) (join (verifyGroup cb13415 1 3 3 0) (join (singleton hb16275) (verifyGroup cb13415 5 2 8 296073))))
private def b16552 := child b15 7933 1
private def cb16552 := childVector b16552 [524237,3121095,4718541,1170372,1769418,1755587,1724867,2587330,4061635]
private def b16553 := child b16552 8191 13
private def cb16553 := childVector b16553 [8388561,3121095,12484553,4718541,1170372,1769418,1755587,9199559,1724867,2587330,7762114,4061635,12185027,1048385,12581315]
private def b16593 := child b16553 18287 4
private def cb16593 := childVector b16593 [8388561,33554387,9199559,4061635,12185027,16775109,12581315,7022145,28088771]
private def b16594 := child b16593 131071 17
private def cb16594 := childVector b16594 [33554387,50331602,9199559,12185027,48740293,16775109,12581315,28088771]
private def b16597 := child b16594 143743 7
private def cb16597 := childVector b16597 [33554387,50331602,64987079,12185027,48740293,16775109,67100615,12581315,28088771,73596355]
private def b16656 := child b16597 262111 5
private def cb16656 := childVector b16656 [33554387,50331602,64987079,48740293,28088771,73596355,33550145]
private def b16763 := child b16656 524221 1
private def cb16763 := childVector b16763 [33554387,50331602,64987079,48740293,224710598,73596355]
private def b16764 := child b16763 524287 19
private def cb16764 := childVector b16764 [50331602,64987079,48740293,299614152,224710598,268433349,73596355,441578436,67108673,201326145]
private def b16772 := child b16764 1015423 7
private def cb16772 := childVector b16772 [299614152,224710598,268433349,73596355,441578436,67108673,201326145,519896515]
private def b16786 := child b16772 1149943 3
private def cb16786 := childVector b16786 [299614152,224710598,268433349,1073739717,201326145,519896515,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16786 : Safe b16786 := verifySplit b16786 (join (verifyGroup cb16786 0 5 71 55699259065151862729850170263741304564541347481222440077) (verifyGroup cb16786 5 3 61 67690008343241398133478843129013407116171791))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16772 : Safe b16772 := verifySplit b16772 (join (verifyGroup cb16772 0 3 13 734219) (join (singleton hb16786) (verifyGroup cb16772 4 4 24 162517852855788454)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16764 : Safe b16764 := verifySplit b16764 (join (verifyGroup cb16764 0 1 7 2317) (join (singleton hb16772) (join (verifyGroup cb16764 2 6 36 26379511684364635572493) (verifyGroup cb16764 8 2 96 273722547233937885616715857864363801823318013194931318335136693818913293997835649617))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16763 : Safe b16763 := verifySplit b16763 (join (singleton hb16764) (verifyGroup cb16763 1 5 20 756132774093))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16656 : Safe b16656 := verifySplit b16656 (join (verifyGroup cb16656 0 4 84 18401189841057740058025279469988285244074303946436441045) (join (verifyGroup cb16656 4 2 22 645423064724301) (singleton hb16763)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16597 : Safe b16597 := verifySplit b16597 (join (verifyGroup cb16597 0 5 58 1652761388474178031009859775089878738681128071377) (join (singleton hb16656) (verifyGroup cb16597 6 4 78 38926593632415473869033934701320430747356678371366021270)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16594 : Safe b16594 := verifySplit b16594 (join (verifyGroup cb16594 0 2 2 0) (join (singleton hb16597) (verifyGroup cb16594 3 5 23 65297482123)))
private def b17213 := child b16593 63463 3
private def cb17213 := childVector b17213 [8388561,33554387,50331602,9199559,16775109,67100615,12581315,28088771,24369729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17213 : Safe b17213 := verifySplit b17213 (join (verifyGroup cb17213 0 4 58 26900879851931102277181045814436975464153103786575) (verifyGroup cb17213 4 5 71 162565387084259186219848388966961853839562986531312498281897563217))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16593 : Safe b16593 := verifySplit b16593 (join (singleton hb16594) (join (verifyGroup cb16593 1 2 17 142807590) (join (singleton hb17213) (verifyGroup cb16593 4 5 92 343286042661163486581318576652521635210210350273792381343045591453354846230))))
private def b17435 := child b16553 27647 10
private def cb17435 := childVector b17435 [8388561,9199559,4061635,16775109,7077570]
private def b17438 := child b17435 63463 3
private def cb17438 := childVector b17438 [8388561,9199559,16775109,7077570]
private def b17454 := child b17438 110587 2
private def cb17454 := childVector b17454 [8388561,33554387,9199559,16775109,14155073]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17454 : Safe b17454 := verifySplit b17454 (join (verifyGroup cb17454 0 2 85 7701077143380183760347587337578541383781550363106784070154132760209) (verifyGroup cb17454 2 3 36 57482256618137682217941324875990415))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17438 : Safe b17438 := verifySplit b17438 (join (verifyGroup cb17438 0 3 15 825476957835) (singleton hb17454))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17435 : Safe b17435 := verifySplit b17435 (join (verifyGroup cb17435 0 2 2 0) (join (singleton hb17438) (verifyGroup cb17435 3 2 21 26402292418202)))
private def b17612 := child b16553 26951 3
private def cb17612 := childVector b17612 [8388561,3121095,12484553,4718541,18874319,4061635,12185027,16775109,12581315]
private def b17623 := child b17612 48767 7
private def cb17623 := childVector b17623 [8388561,33554387,4061635,12185027,16775109,12581315,41396675,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17623 : Safe b17623 := verifySplit b17623 (join (verifyGroup cb17623 0 2 68 12031252220571129169906333067201479897) (join (verifyGroup cb17623 2 2 95 329424422848188639464718391952268101518800060491173372987762119849175) (verifyGroup cb17623 4 4 10 17)))
private def b17804 := child b17612 63463 3
private def cb17804 := childVector b17804 [8388561,33554387,12484553,4718541,18874319,16775109,12581315,37744067,24369729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17804 : Safe b17804 := verifySplit b17804 (join (verifyGroup cb17804 0 3 94 152868862482639386589434257289467971000106789687807513369) (verifyGroup cb17804 3 6 39 106456349191579256799146701))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb17612 : Safe b17612 := verifySplit b17612 (join (verifyGroup cb17612 0 1 10 3343) (join (singleton hb17623) (join (verifyGroup cb17612 2 3 7 1170) (join (singleton hb17804) (verifyGroup cb17612 6 3 3 0)))))
private def b18003 := child b16553 16381 1
private def cb18003 := childVector b18003 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,28311502,56180680,9199559,7762114,4061635,12185027,48740293,25161155,56612673]
private def b18004 := child b18003 131071 17
private def cb18004 := childVector b18004 [33554387,50331602,12484553,49938379,18874319,28311502,56180680,9199559,73021891,110395337,64987079,12185027,48740293,25161155,56612673]
private def b18081 := child b18004 195071 9
private def cb18081 := childVector b18081 [33554387,50331602,18874319,110395337,64987079,48740293,146220997,25161155]
private def b18082 := child b18081 524287 19
private def cb18082 := childVector b18082 [50331602,110395337,64987079,48740293,146220997,268433349,67108673,201326145]
private def b18083 := child b18082 786431 18
private def cb18083 := childVector b18083 [110395337,64987079,268433349,67108673,201326145]
private def b18085 := child b18083 1015423 7
private def cb18085 := childVector b18085 [110395337,268433349,799010758,67108673,1073739717,201326145,603978946,519896515]
private def b18116 := child b18085 1048573 1
private def cb18116 := childVector b18116 [1766326221,2147090379,4294934473,799010758,2397032390,603978946,1207957955,519896515,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18116 : Safe b18116 := verifySplit b18116 (join (verifyGroup cb18116 0 8 79 9520601614711091147353037689833292219364238876508669932159630320236566) (verifyGroup cb18116 8 1 20 12125062629259))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18085 : Safe b18085 := verifySplit b18085 (join (verifyGroup cb18085 0 3 30 7502434205922919373) (join (singleton hb18116) (verifyGroup cb18085 4 4 7 22)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18083 : Safe b18083 := verifySplit b18083 (join (verifyGroup cb18083 0 1 1 0) (join (singleton hb18085) (verifyGroup cb18083 2 3 12 3358)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18082 : Safe b18082 := verifySplit b18082 (join (singleton hb18083) (verifyGroup cb18082 1 7 63 24466103996364440662931293351727779593))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18081 : Safe b18081 := verifySplit b18081 (join (singleton hb18082) (verifyGroup cb18081 1 7 66 16464222093491371876596981368936699613156200275444875))
private def b18441 := child b18004 143743 7
private def cb18441 := childVector b18441 [33554387,50331602,49938379,18874319,299630540,28311502,56180680,64987079,48740293,146220997,25161155,56612673,268433349,73596355]
private def b18442 := child b18441 524287 19
private def cb18442 := childVector b18442 [50331602,49938379,299630540,56180680,449445835,64987079,48740293,146220997,798868545,56612673,268433349,73596355,441578436,67108673,201326145]
private def b18443 := child b18442 786431 18
private def cb18443 := childVector b18443 [3196059601,1207959509,299630540,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,1073739717,2415914435,4831828932,603978946,1207957955,3623873987]
private def b18491 := child b18443 4194271 5
private def cb18491 := childVector b18491 [3196059601,8253366215,12477530061,2339536841,2147090379,4260632517,3195474371,4830953417,14020117186,2415914435,4831828932,19327328199,3623873987,14495496133,2147466691]
private def b18622 := child b18491 33554167 3
private def cb18622 := childVector b18622 [3196059601,51136954325,38352715731,8253366215,12477530061,4260632517,3195474371,4830953417,66534642115,37386979269,56522047435,14020117186,51539509193,51136856770,4831828932,19327328199,3623873987,14495496133,12884800065,51539200451]
private def b18692 := child b18622 66572383 5
private def cb18692 := childVector b18692 [137438953439,12477530061,56522047435,84783071178,145960091969,51539509193,206158036939,19327328199,154618625994,14495496133,68718933957,12884800065,51539200451,25563795009,76691385153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18692 : Safe b18692 := verifySplit b18692 (join (verifyGroup cb18692 0 11 91 15820901690657291743644871715213483780119885328424018560108474494872590047479710) (join (verifyGroup cb18692 11 2 34 84571023225639427141678490701) (verifyGroup cb18692 13 2 82 2353741437648408455461233479898866255679860337818733160664374751959)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18622 : Safe b18622 := verifySplit b18622 (join (verifyGroup cb18622 0 5 69 210867584242245953756733346761580444301068579955789) (join (singleton hb18692) (join (verifyGroup cb18622 6 9 90 1217745465549193600031120825019247661801347198400308802013020580515210449) (verifyGroup cb18622 15 5 56 468390450466914824830644095757708443669))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18491 : Safe b18491 := verifySplit b18491 (join (verifyGroup cb18491 0 4 11 1444105) (join (verifyGroup cb18491 4 1 95 99332738839415347569613455391888092799100860605751651409035892809590723809) (join (verifyGroup cb18491 5 9 24 317279304173583) (singleton hb18622))))
private def b19048 := child b18443 6899663 4
private def cb19048 := childVector b19048 [3196059601,8253366215,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,603978946,1207957955,2649470529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19048 : Safe b19048 := verifySplit b19048 (join (verifyGroup cb19048 0 8 21 765592748092) (join (verifyGroup cb19048 8 2 96 6215214257429544808338543355031880859105604064296344286817763090547616285) (verifyGroup cb19048 10 2 9 1167)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18443 : Safe b18443 := verifySplit b18443 (join (verifyGroup cb18443 0 9 47 460491872326556892717411263723655198) (join (singleton hb18491) (join (verifyGroup cb18443 10 2 2 0) (join (singleton hb19048) (verifyGroup cb18443 13 6 89 49695041928733834999213847847649428357054258505627)))))
private def b19264 := child b18442 780287 11
private def cb19264 := childVector b19264 [1207959509,2339536841,2147090379,268433349,4294934473,441578436,1073739717,2415914435,599260354]
private def b19268 := child b19264 4194271 5
private def cb19268 := childVector b19268 [12477530061,2339536841,2147090379,4830953417,2415914435,4831828932,12784222152,2147466691]
private def b19325 := child b19268 33554167 3
private def cb19325 := childVector b19325 [12477530061,66534642115,56522047435,84783071178,51539509193,12784222152,76705333193,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19325 : Safe b19325 := verifySplit b19325 (join (verifyGroup cb19325 0 5 36 16860595005519238175257) (join (verifyGroup cb19325 5 3 75 302196669058132588364911795843293509507246495313473963755161) (verifyGroup cb19325 8 2 24 1512576648339)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19268 : Safe b19268 := verifySplit b19268 (join (verifyGroup cb19268 0 7 56 208839098279701833867587895842706764) (singleton hb19325))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19264 : Safe b19264 := verifySplit b19264 (join (verifyGroup cb19264 0 3 3 0) (join (singleton hb19268) (verifyGroup cb19264 4 5 66 415033749894078929141257808856844942183928038814)))
private def b19549 := child b18442 1015423 7
private def cb19549 := childVector b19549 [1207959509,299630540,449445835,2147090379,798868545,1811607494,268433349,2130690113,905962690,441578436,1987103171,1073739717,201326145,2415914435,519896515,2339534530]
private def b19583 := child b19549 4194271 5
private def cb19583 := childVector b19583 [3196059601,1207959509,299630540,449445835,2147090379,798868545,3195474371,1811607494,441578436,1987103171,1073739717,2415914435,519896515,2339534530,2147466691]
private def b19669 := child b19583 6899663 4
private def cb19669 := childVector b19669 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1073739717,2415914435,4831828932,519896515,2339534530,2147466691,2649470529]
private def b19782 := child b19669 8123383 3
private def cb19782 := childVector b19782 [3196059601,1207959509,2147090379,4260632517,3195474371,4830953417,1073739717,2415914435,4831828932,2147466691,2649470529,10597882307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19782 : Safe b19782 := verifySplit b19782 (join (verifyGroup cb19782 0 2 10 481354887) (join (verifyGroup cb19782 2 1 95 126081539385190513047131565182036755253556038863812613538513) (verifyGroup cb19782 3 9 85 21718992553739007784748908109038121991271753907826657033)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19669 : Safe b19669 := verifySplit b19669 (join (verifyGroup cb19669 0 7 39 1623382100121705547802) (join (verifyGroup cb19669 7 3 73 579901050458693377220614049869160178869969369) (join (singleton hb19782) (verifyGroup cb19669 11 3 11 42))))
private def b20003 := child b19583 8123383 3
private def cb20003 := childVector b20003 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1811607494,1987103171,1073739717,2415914435,4831828932,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20003 : Safe b20003 := verifySplit b20003 (join (verifyGroup cb20003 0 9 51 3486214222469386690421391133474) (verifyGroup cb20003 9 4 87 465882111156496482343127564731442252875203608037715855771))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19583 : Safe b19583 := verifySplit b19583 (join (verifyGroup cb19583 0 8 85 1287288600536652769228955748860842253639694884295826747350685338327439091494942) (join (singleton hb19669) (join (verifyGroup cb19583 9 3 19 102706) (join (singleton hb20003) (verifyGroup cb19583 13 2 2 0)))))
private def b20190 := child b19549 3145721 1
private def cb20190 := childVector b20190 [3196059601,1207959509,299630540,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,519896515,2339534530,2415913666]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20190 : Safe b20190 := verifySplit b20190 (join (verifyGroup cb20190 0 11 85 138588650800226412111943489242288309299971028310441595275572) (join (verifyGroup cb20190 11 1 33 3170998681516296343) (verifyGroup cb20190 12 3 68 720986630951268954405508223836637864477658647375782361)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb19549 : Safe b19549 := verifySplit b19549 (join (verifyGroup cb19549 0 6 33 1648795338599348964634) (join (singleton hb19583) (join (verifyGroup cb19549 7 5 46 26522309731628360796) (join (singleton hb20190) (verifyGroup cb19549 13 3 22 79697454)))))
private def b20399 := child b18442 761567 5
private def cb20399 := childVector b20399 [3196059601,1207959509,299630540,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,1073739717,2415914435,4831828932,3119378374,292441665,584883394,1169766851]
private def b20491 := child b20399 6899663 4
private def cb20491 := childVector b20491 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,3119378374,1169766851,2649470529,10597882307]
private def b20550 := child b20491 16777183 5
private def cb20550 := childVector b20550 [3196059601,2147090379,4260632517,3195474371,4294934473,2130690113,25769607114,3119378374,18716270535,2649470529,10597882307,6442438209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20550 : Safe b20550 := verifySplit b20550 (join (verifyGroup cb20550 0 9 95 2244150412279011605900268585613524255215394952566955796084774) (verifyGroup cb20550 9 3 11 172277965257))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20491 : Safe b20491 := verifySplit b20491 (join (verifyGroup cb20491 0 7 58 5290864533227330748594549042185309736997108715424030) (join (singleton hb20550) (verifyGroup cb20491 8 4 36 1122865192070718891280170034577)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20399 : Safe b20399 := verifySplit b20399 (join (verifyGroup cb20399 0 11 91 43245461040315427598935795192268037324451124684760129570) (join (singleton hb20491) (join (verifyGroup cb20399 12 4 54 2976451757506771997054131019802779) (join (verifyGroup cb20399 16 2 90 35064551994648583148557216297708202648978918969568338780629) (verifyGroup cb20399 18 1 10 1425)))))
private def b20872 := child b18442 1149943 3
private def cb20872 := childVector b20872 [1207959509,299630540,449445835,146220997,798868545,1811607494,268433349,905962690,1073739717,201326145,588770755,441578049]
private def b20882 := child b20872 2284703 5
private def cb20882 := childVector b20882 [3196059601,2147090379,4260632517,798868545,3195474371,268433349,4294934473,2130690113,1073739717,588770755,441578049,2339535812,877325889]
private def b20909 := child b20882 9199543 3
private def cb20909 := childVector b20909 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,2339535812,877325889,3532624449]
private def b20937 := child b20909 16777183 5
private def cb20937 := childVector b20937 [3196059601,2147090379,4260632517,3195474371,4294934473,2130690113,2339535812,3532624449,6442438209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20937 : Safe b20937 := verifySplit b20937 (join (verifyGroup cb20937 0 6 73 97095398391575787948013165026256245276800716070) (verifyGroup cb20937 6 3 28 497540822886037))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20909 : Safe b20909 := verifySplit b20909 (join (verifyGroup cb20909 0 7 27 4041498393228351002) (join (singleton hb20937) (verifyGroup cb20909 8 3 21 1000796176156687)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20882 : Safe b20882 := verifySplit b20882 (join (verifyGroup cb20882 0 9 26 28236382752) (join (singleton hb20909) (verifyGroup cb20882 10 3 67 83654968664766086479670089279579294263499576694428552545247955)))
private def b21129 := child b20872 4194271 5
private def cb21129 := childVector b21129 [1207959509,299630540,449445835,2339536841,2147090379,798868545,1811607494,1073739717,2415914435,588770755,441578049,2649468610,2147466691]
private def b21131 := child b21129 4681727 12
private def cb21131 := childVector b21131 [2147090379,1073739717,588770755,441578049,2147466691,4794088388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21131 : Safe b21131 := verifySplit b21131 (join (verifyGroup cb21131 0 3 81 882980935718120027735670557478784659641096761272262796694) (verifyGroup cb21131 3 3 28 8348163611734839169743))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21129 : Safe b21129 := verifySplit b21129 (join (verifyGroup cb21129 0 1 1 0) (join (singleton hb21131) (verifyGroup cb21129 2 11 93 146785416769115579856150843328120724739391624)))
private def b21336 := child b20872 3145721 1
private def cb21336 := childVector b21336 [3196059601,1207959509,299630540,2339536841,2147090379,798868545,3195474371,268433349,2130690113,588770755,441578049,2649468610,2415913666]
private def b21363 := child b21336 4194271 5
private def cb21363 := childVector b21363 [3196059601,1207959509,8253366215,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,588770755,2649468610,2415913666,2147466691]
private def b21446 := child b21363 9199543 3
private def cb21446 := childVector b21446 [3196059601,38352715731,8253366215,12477530061,4260632517,3195474371,4830953417,12884873158,3532624449,14130497987,28260996036]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21446 : Safe b21446 := verifySplit b21446 (join (verifyGroup cb21446 0 4 51 19754927334578308551129857468631466813482133) (join (verifyGroup cb21446 4 1 79 9095407729434389501115772476923492812640109202914163598201349587) (verifyGroup cb21446 5 6 87 6191733068289062952479517165963098093463579984528609249359441309447775635)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21363 : Safe b21363 := verifySplit b21363 (join (verifyGroup cb21363 0 9 82 15636945171868244792242627593569364410099547960617575493) (join (singleton hb21446) (verifyGroup cb21363 10 3 27 854875662282782)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21336 : Safe b21336 := verifySplit b21336 (join (verifyGroup cb21336 0 7 26 64577275314490258484) (join (singleton hb21363) (verifyGroup cb21336 8 5 33 2886264164154)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb20872 : Safe b20872 := verifySplit b20872 (join (verifyGroup cb20872 0 3 9 4634) (join (singleton hb20882) (join (verifyGroup cb20872 4 2 2 0) (join (singleton hb21129) (join (verifyGroup cb20872 7 2 2 0) (join (singleton hb21336) (verifyGroup cb20872 10 2 17 557079)))))))
private def b21742 := child b18442 1048573 1
private def cb21742 := childVector b21742 [1207959509,299630540,449445835,146220997,2147090379,798868545,1811607494,268433349,2130690113,905962690,441578436,1987103171,402651969,1207956033]
private def b21792 := child b21742 4194271 5
private def cb21792 := childVector b21792 [3196059601,1207959509,299630540,449445835,2339536841,2147090379,798868545,3195474371,1811607494,441578436,1987103171,402651969,1207956033,2147466691]
private def b21856 := child b21792 6291437 1
private def cb21856 := childVector b21856 [3196059601,1207959509,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,441578436,2147466691]
private def b21885 := child b21856 6899663 4
private def cb21885 := childVector b21885 [3196059601,8253366215,12477530061,2147090379,4260632517,3195474371,2147466691,2649470529,10597882307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21885 : Safe b21885 := verifySplit b21885 (join (verifyGroup cb21885 0 6 83 7584365397382059134708445820782866174675528712842169349287908484248) (verifyGroup cb21885 6 3 38 174170432330967483999765079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21856 : Safe b21856 := verifySplit b21856 (join (verifyGroup cb21856 0 8 28 4098372796072215962) (join (singleton hb21885) (verifyGroup cb21856 9 1 6 15)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21792 : Safe b21792 := verifySplit b21792 (join (verifyGroup cb21792 0 11 63 361820159120932034012760969040324880410) (join (singleton hb21856) (verifyGroup cb21792 12 2 6 13)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb21742 : Safe b21742 := verifySplit b21742 (join (verifyGroup cb21742 0 7 49 12233315786507795585225926031595853846) (join (singleton hb21792) (verifyGroup cb21742 8 6 25 2282815564)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18442 : Safe b18442 := verifySplit b18442 (join (singleton hb18443) (join (singleton hb19264) (join (verifyGroup cb18442 2 3 22 8040320068291866) (join (singleton hb19549) (join (singleton hb20399) (join (verifyGroup cb18442 7 4 25 8304763379405031055) (join (singleton hb20872) (join (verifyGroup cb18442 12 1 1 0) (join (singleton hb21742) (verifyGroup cb18442 14 1 9 3341))))))))))
private def b22053 := child b18441 786431 18
private def cb22053 := childVector b22053 [299630540,64987079,146220997,268433349,73596355,441578436]
private def b22055 := child b22053 1015423 7
private def cb22055 := childVector b22055 [299630540,798868545,268433349,73596355,441578436,603978946,519896515]
private def b22066 := child b22055 1149943 3
private def cb22066 := childVector b22066 [3196059601,1207959509,299630540,2147090379,798868545,3195474371,268433349,2130690113,603978946,1207957955,3623873987,519896515,2339534530,588770755,441578049,2649468610]
private def b22084 := child b22066 4194271 5
private def cb22084 := childVector b22084 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1207957955,3623873987,2339534530,2649468610,10597874628,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22084 : Safe b22084 := verifySplit b22084 (join (verifyGroup cb22084 0 10 96 261553887985139690591388638376909956082443882655945227985757966533040336835525) (verifyGroup cb22084 10 3 24 159292217690476))
private def b22220 := child b22066 8123383 3
private def cb22220 := childVector b22220 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,4294934473,2130690113,603978946,1207957955,3623873987,588770755,2649468610]
private def b22263 := child b22220 9199543 3
private def cb22263 := childVector b22263 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,4294934473,2130690113,603978946,1207957955,3623873987,3532624449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22263 : Safe b22263 := verifySplit b22263 (join (verifyGroup cb22263 0 10 95 21718629360998334569874463853175856968898350779201694793575641416004397154761) (verifyGroup cb22263 10 3 57 452291800430726361615505432116128747704854935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22220 : Safe b22220 := verifySplit b22220 (join (verifyGroup cb22220 0 12 42 3364719049489777229563526) (join (singleton hb22263) (verifyGroup cb22220 13 1 1 0)))
private def b22466 := child b22066 6899657 1
private def cb22466 := childVector b22466 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,603978946,1207957955,519896515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22466 : Safe b22466 := verifySplit b22466 (join (verifyGroup cb22466 0 9 24 128860798994) (verifyGroup cb22466 9 1 73 357037878489569237842695483785388372950583632370308083165077))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22066 : Safe b22066 := verifySplit b22066 (join (verifyGroup cb22066 0 6 17 120335768636) (join (singleton hb22084) (join (verifyGroup cb22066 7 4 15 213030) (join (singleton hb22220) (join (verifyGroup cb22066 12 2 49 31045895432907522070594) (join (singleton hb22466) (verifyGroup cb22066 15 1 1 0)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22055 : Safe b22055 := verifySplit b22055 (join (verifyGroup cb22055 0 3 10 76) (join (singleton hb22066) (verifyGroup cb22055 4 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22053 : Safe b22053 := verifySplit b22053 (join (verifyGroup cb22053 0 1 1 0) (join (singleton hb22055) (verifyGroup cb22053 2 4 19 251892300)))
private def b22587 := child b18441 780287 11
private def cb22587 := childVector b22587 [50331602,64987079,146220997,268433349,73596355,441578436]
private def b22628 := child b22587 1015423 7
private def cb22628 := childVector b22628 [268433349,73596355,441578436,599260354,519896515]
private def b22633 := child b22628 1149943 3
private def cb22633 := childVector b22633 [1207959509,2147090379,268433349,599260354,519896515,2339534530,588770755,441578049,2649468610]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22633 : Safe b22633 := verifySplit b22633 (join (verifyGroup cb22633 0 7 92 494562165273943099247805376568347345679599112578028439755918365805900) (verifyGroup cb22633 7 2 55 6321385344731854915557672653178533736520205))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22628 : Safe b22628 := verifySplit b22628 (join (verifyGroup cb22628 0 1 4 11) (join (singleton hb22633) (verifyGroup cb22628 2 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb22587 : Safe b22587 := verifySplit b22587 (join (verifyGroup cb22587 0 1 40 5501582348500532959576913) (join (singleton hb22628) (verifyGroup cb22587 2 4 12 5692)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18441 : Safe b18441 := verifySplit b18441 (join (singleton hb18442) (join (singleton hb22053) (join (singleton hb22587) (join (verifyGroup cb18441 3 3 74 311710361015184483192636395199344927376374625877598747) (join (verifyGroup cb18441 6 2 51 708915534253840099352411762035630795) (join (verifyGroup cb18441 8 2 74 245343768114235417451628853735028384361244115) (verifyGroup cb18441 10 4 77 1581535921190875654361942510057784884758537647614683007506997987089)))))))
private def b23075 := child b18004 190391 3
private def cb23075 := childVector b23075 [33554387,50331602,12484553,49938379,18874319,73021891,110395337,164299329,25161155,146220226]
private def b23076 := child b23075 524287 19
private def cb23076 := childVector b23076 [50331602,49938379,299630540,73021891,110395337,164299329,268433349,146220226,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23076 : Safe b23076 := verifySplit b23076 (join (verifyGroup cb23076 0 8 87 540492350111109453452671656106402644853771685998643688277) (verifyGroup cb23076 8 2 23 1548490808288661))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23075 : Safe b23075 := verifySplit b23075 (join (singleton hb23076) (join (verifyGroup cb23075 1 7 64 336921073676803328056535446256611995033247352611013197) (verifyGroup cb23075 8 2 37 348852764395086733833712723)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18004 : Safe b18004 := verifySplit b18004 (join (verifyGroup cb18004 0 2 76 19000012690220851764095795447098271999935969199195) (join (singleton hb18081) (join (verifyGroup cb18004 3 4 77 17121059158403633201672669707852285342206779020450835114) (join (singleton hb18441) (join (verifyGroup cb18004 8 3 3 0) (join (singleton hb23075) (verifyGroup cb18004 12 3 93 4316388932080761490099384804868888254674843502322198391974)))))))
private def b23399 := child b18003 73727 13
private def cb23399 := childVector b23399 [33554387,50331602,49938379,73021891,110395337,64987079,48740293,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23399 : Safe b23399 := verifySplit b23399 (join (verifyGroup cb23399 0 2 96 209585959344896536887684694447325753865731827745392056920407980361709283671384791) (verifyGroup cb23399 2 6 15 31406726138122))
private def b23520 := child b18003 143743 7
private def cb23520 := childVector b23520 [33554387,50331602,12484553,49938379,18874319,28311502,56180680,64987079,12185027,48740293,25161155,56612673,73596355]
private def b23548 := child b23520 195071 9
private def cb23548 := childVector b23548 [33554387,50331602,18874319,64987079,48740293,146220997,25161155,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23548 : Safe b23548 := verifySplit b23548 (join (verifyGroup cb23548 0 2 94 33644479205450948168467744342099933690076134260173457215389504339) (verifyGroup cb23548 2 6 65 61517951536635913795084059189365940065348345603303719499))
private def b23750 := child b23520 190391 3
private def cb23750 := childVector b23750 [33554387,50331602,12484553,49938379,18874319,25161155,73596355,146220226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23750 : Safe b23750 := verifySplit b23750 (join (verifyGroup cb23750 0 5 80 43773965709608285867037823136855854044733160923242492753) (verifyGroup cb23750 5 3 35 8908225641619924895832403637455))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23520 : Safe b23520 := verifySplit b23520 (join (verifyGroup cb23520 0 2 27 1295226201191253) (join (singleton hb23548) (join (verifyGroup cb23520 3 5 42 2046419284375205172963440771091877423270) (join (singleton hb23750) (verifyGroup cb23520 9 4 40 15637991616390767552851268490340770)))))
private def b23949 := child b18003 63463 3
private def cb23949 := childVector b23949 [33554387,50331602,49938379,299630540,28311502,56180680,449445835,73021891,110395337,438131652,164299329,56612673,73109313]
private def b23950 := child b23949 524287 19
private def cb23950 := childVector b23950 [3196059601,1207959509,299630540,449445835,1766326221,438131652,1752526790,164299329,985796290,2147090379,798868545,3195474371,1811607494,877312451,1073739717,201326145,2415914435]
private def b24019 := child b23950 3145721 1
private def cb24019 := childVector b24019 [3196059601,1207959509,1766326221,7065305039,1752526790,3505053639,2147090379,4260632517,3195474371,4830953417,6189927106,9284890689,12884873158,2415913666]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24019 : Safe b24019 := verifySplit b24019 (join (verifyGroup cb24019 0 4 85 1022578363927687520983806301739032582451828601669440295504563065532807679241) (verifyGroup cb24019 4 10 92 3099790718363132682749557523182654260224697062909195488221287999597593551))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23950 : Safe b23950 := verifySplit b23950 (join (verifyGroup cb23950 0 15 68 374146446892710590340266471978776343463558) (join (singleton hb24019) (verifyGroup cb23950 16 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb23949 : Safe b23949 := verifySplit b23949 (join (singleton hb23950) (verifyGroup cb23949 1 12 82 4569712441949128328622617582930723102970824066164467502627042483725552277))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb18003 : Safe b18003 := verifySplit b18003 (join (singleton hb18004) (join (verifyGroup cb18003 1 4 18 54529348) (join (singleton hb23399) (join (verifyGroup cb18003 6 3 9 17) (join (singleton hb23520) (join (verifyGroup cb18003 10 1 43 4117340543139194450679317224018765) (join (singleton hb23949) (verifyGroup cb18003 12 4 34 2162643851873485651))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16553 : Safe b16553 := verifySplit b16553 (join (verifyGroup cb16553 0 4 39 4427225720122962968998) (join (singleton hb16593) (join (singleton hb17435) (join (verifyGroup cb16553 6 2 15 828558093) (join (singleton hb17612) (join (verifyGroup cb16553 9 4 62 577103581630869761363267325488350268954461585) (join (singleton hb18003) (verifyGroup cb16553 14 1 1 0))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb16552 : Safe b16552 := verifySplit b16552 (join (singleton hb16553) (verifyGroup cb16552 1 8 10 36))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb15 : Safe b15 := verifySplit b15 (join (verifyGroup cb15 0 1 52 16495048181200053768388536961303) (join (singleton hb68) (join (verifyGroup cb15 2 4 12 102107940) (join (singleton hb13293) (join (verifyGroup cb15 7 1 1 0) (join (singleton hb13415) (join (verifyGroup cb15 9 2 2 0) (join (singleton hb16552) (verifyGroup cb15 12 1 1 0)))))))))
private def b24339 := child b2 6143 11
private def cb24339 := childVector b24339 [524237,503873,761799,1170372,431169,1724867,1572546,2358849]
private def b24377 := child b24339 7873 1
private def cb24377 := childVector b24377 [524237,1724867,2587330,1572546,2358849,3023169]
private def b24378 := child b24377 8191 13
private def cb24378 := childVector b24378 [4718541,1724867,2587330,1572546,2358849,4030915,3023169,1048385]
private def b24394 := child b24378 16381 1
private def cb24394 := childVector b24394 [8388561,4718541,9199559,1724867,2587330,1572546,2358849,7076673,4030915,3023169]
private def b24405 := child b24394 24571 2
private def cb24405 := childVector b24405 [8388561,4718541,9199559,1724867,2587330,4030915,3023169]
private def b24409 := child b24405 26951 3
private def cb24409 := childVector b24409 [8388561,4030915,3023169,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24409 : Safe b24409 := verifySplit b24409 (join (verifyGroup cb24409 0 1 4 11) (join (verifyGroup cb24409 1 1 94 12638812893845993830186581813610238142890149663272116528037121070289) (verifyGroup cb24409 2 2 5 11)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24405 : Safe b24405 := verifySplit b24405 (join (verifyGroup cb24405 0 3 3 0) (join (singleton hb24409) (verifyGroup cb24405 4 3 18 80421119898435)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24394 : Safe b24394 := verifySplit b24394 (join (verifyGroup cb24394 0 5 10 461928) (join (singleton hb24405) (verifyGroup cb24394 6 4 10 36877)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24378 : Safe b24378 := verifySplit b24378 (join (verifyGroup cb24378 0 7 15 364294) (singleton hb24394))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24377 : Safe b24377 := verifySplit b24377 (join (singleton hb24378) (verifyGroup cb24377 1 5 5 0))
private def b24548 := child b24339 6737 1
private def cb24548 := childVector b24548 [524237,503873,3121095,761799,1572546,2358849,1724610]
private def b24549 := child b24548 8191 13
private def cb24549 := childVector b24549 [4063179,3121095,761799,6094794,1572546,2358849,1724610,6898628,1048385]
private def b24552 := child b24549 11903 7
private def cb24552 := childVector b24552 [8388561,1572546,1724610,6898628,1048385]
private def b24554 := child b24552 24571 2
private def cb24554 := childVector b24554 [8388561,33554387,6898628,16775109]
private def b24566 := child b24554 107791 4
private def cb24566 := childVector b24566 [8388561,33554387,16775109,67100615,50321349]
private def b24567 := child b24566 131071 17
private def cb24567 := childVector b24567 [33554387,16775109,67100615,195018696,50321349]
private def b24568 := child b24567 524287 19
private def cb24568 := childVector b24568 [67100615,195018696,50321349,399426113,268433349,67108673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24568 : Safe b24568 := verifySplit b24568 (join (verifyGroup cb24568 0 2 88 2317205988998815654991586882449841170654293516216512536124401884687) (verifyGroup cb24568 2 4 61 535029106198460168151118967695873416907440613530588111))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24567 : Safe b24567 := verifySplit b24567 (join (singleton hb24568) (verifyGroup cb24567 1 4 30 6753049091231064622674765))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24566 : Safe b24566 := verifySplit b24566 (join (singleton hb24567) (verifyGroup cb24566 1 4 12 12947990))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24554 : Safe b24554 := verifySplit b24554 (join (verifyGroup cb24554 0 2 11 6587789) (join (singleton hb24566) (verifyGroup cb24554 3 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24552 : Safe b24552 := verifySplit b24552 (join (verifyGroup cb24552 0 1 1 0) (join (singleton hb24554) (verifyGroup cb24552 2 3 13 15092548171)))
private def b24800 := child b24549 16381 1
private def cb24800 := childVector b24800 [8388561,4063179,3121095,6094794,1572546,2358849,1724610,6898628]
private def b24808 := child b24800 24571 2
private def cb24808 := childVector b24808 [8388561,4063179,16252877,3121095,12484553,6094794,1724610,6898628]
private def b24921 := child b24808 26947 2
private def cb24921 := childVector b24921 [33554387,16252877,50331602,12484553,49938379,48377798,25161155,50321349]
private def b24946 := child b24921 253951 13
private def cb24946 := childVector b24946 [33554387,50331602,49938379,25161155,50321349,301928390,165562309,32505665,195034306]
private def b24947 := child b24946 524287 19
private def cb24947 := childVector b24947 [50331602,49938379,798868545,50321349,399426113,301928390,603856839,882999241,165562309,520091589,195034306,780137412,67108673,201326145]
private def b24996 := child b24947 1048573 1
private def cb24996 := childVector b24996 [3196059601,2147090379,798868545,3195474371,399426113,301928390,603856839,882999241,1752201667,1314151233,520091589,2080366535,195034306,780137412,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24996 : Safe b24996 := verifySplit b24996 (join (verifyGroup cb24996 0 10 81 10700239628654426195939770584228992295258480602094006580410210608) (join (verifyGroup cb24996 10 4 90 33668133825808787293207620115234110140520840226707780179632672051017952039900699) (verifyGroup cb24996 14 1 33 271010435148069195922082577)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24947 : Safe b24947 := verifySplit b24947 (join (verifyGroup cb24947 0 12 48 16881347997471786509581544269603657) (join (singleton hb24996) (verifyGroup cb24947 13 1 4 11)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24946 : Safe b24946 := verifySplit b24946 (join (singleton hb24947) (verifyGroup cb24946 1 8 27 1268974011815433))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24921 : Safe b24921 := verifySplit b24921 (join (verifyGroup cb24921 0 1 24 340213669384926674571733) (join (singleton hb24946) (verifyGroup cb24921 2 6 43 393199967441793239694105834189214292945042)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24808 : Safe b24808 := verifySplit b24808 (join (verifyGroup cb24808 0 3 39 6226097872608779) (join (verifyGroup cb24808 3 3 73 441391650721721090644258846759227851877668304352428360399) (join (singleton hb24921) (verifyGroup cb24808 7 1 12 90957))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24800 : Safe b24800 := verifySplit b24800 (join (verifyGroup cb24800 0 4 7 3094) (join (singleton hb24808) (join (verifyGroup cb24800 5 1 6 1163) (verifyGroup cb24800 6 2 96 25345725793761515538451397970476534101220880960552484650135926958983777452755))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24549 : Safe b24549 := verifySplit b24549 (join (verifyGroup cb24549 0 2 2 0) (join (singleton hb24552) (join (verifyGroup cb24549 3 5 26 1697097006221346) (singleton hb24800))))
private def b25389 := child b24548 7873 1
private def cb25389 := childVector b25389 [524237,1572546,2358849,1724610,4030915,3023169]
private def b25390 := child b25389 8191 13
private def cb25390 := childVector b25390 [8388561,33554387,6898628,4030915,16775109,12581315]
private def b25441 := child b25390 107791 4
private def cb25441 := childVector b25441 [8388561,33554387,50331602,16775109,67100615,12581315,82783426]
private def b25442 := child b25441 131071 17
private def cb25442 := childVector b25442 [33554387,50331602,100646856,150970311,67100615,82783426,268433349]
private def b25443 := child b25442 524287 19
private def cb25443 := childVector b25443 [1610350540,6441402318,1031929803,3095789515,883023815,4294934473,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25443 : Safe b25443 := verifySplit b25443 (join (verifyGroup cb25443 0 4 47 500519285303609231386940474661379593) (join (verifyGroup cb25443 4 2 94 106292020910846413104382882851206459657138063948037939362014319462949853608678638289) (verifyGroup cb25443 6 1 14 361423)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25442 : Safe b25442 := verifySplit b25442 (join (singleton hb25443) (join (verifyGroup cb25442 1 3 14 302064333) (join (verifyGroup cb25442 4 1 95 366872884883328835538219227293489053844977499958316861503830339348776306523847025747) (verifyGroup cb25442 5 2 5 203))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25441 : Safe b25441 := verifySplit b25441 (join (singleton hb25442) (verifyGroup cb25441 1 6 63 143438658197944080768748519572882911264126603279))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25390 : Safe b25390 := verifySplit b25390 (join (verifyGroup cb25390 0 2 50 217305229361047962883064655) (join (singleton hb25441) (verifyGroup cb25390 3 3 62 61356996312853721780751021922046109099816147)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25389 : Safe b25389 := verifySplit b25389 (join (singleton hb25390) (verifyGroup cb25389 1 5 15 5767885))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24548 : Safe b24548 := verifySplit b24548 (join (singleton hb24549) (join (singleton hb25389) (verifyGroup cb24548 2 5 5 6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb24339 : Safe b24339 := verifySplit b24339 (join (verifyGroup cb24339 0 1 37 17299733599666603925) (join (singleton hb24377) (join (verifyGroup cb24339 2 2 2 3) (join (singleton hb24548) (verifyGroup cb24339 5 3 3 0)))))
private def b25863 := child b2 4463 4
private def cb25863 := childVector b25863 [524237,393163,431169,1724867,1142466,1713729]
private def b25878 := child b25863 6143 11
private def cb25878 := childVector b25878 [524237,1142466,1572546]
private def b25879 := child b25878 8191 13
private def cb25879 := childVector b25879 [8388561,9199559,1142466,1572546,1048385]
private def b25882 := child b25879 17851 2
private def cb25882 := childVector b25882 [8388561,33554387,9199559,16775109,36558789]
private def b25883 := child b25882 131071 17
private def cb25883 := childVector b25883 [33554387,73021891,100646856,16775109,67100615,36558789]
private def b25962 := child b25883 262111 5
private def cb25962 := childVector b25962 [33554387,73021891,100646856,199721154,36558789,268433349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25962 : Safe b25962 := verifySplit b25962 (join (verifyGroup cb25962 0 6 91 30374223777571830440769544636890813350942425362114822292052653339208825456093028461516276976255825) (verifyGroup cb25962 6 1 11 5383684813))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25883 : Safe b25883 := verifySplit b25883 (join (verifyGroup cb25883 0 3 78 730367520104990979785256046625275238516730805522492946315223569) (join (singleton hb25962) (verifyGroup cb25883 4 2 6 26)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25882 : Safe b25882 := verifySplit b25882 (join (singleton hb25883) (join (verifyGroup cb25882 1 2 94 9959914916550841812601121017433308051938664092641315051354147521508139059106) (verifyGroup cb25882 3 2 18 3503505613)))
private def b26183 := child b25879 24571 2
private def cb26183 := childVector b26183 [8388561,9199559,18280390,16775109]
private def b26184 := child b26183 131071 17
private def cb26184 := childVector b26184 [33554387,9199559,18280390,16775109]
private def b26186 := child b26184 143743 7
private def cb26186 := childVector b26186 [33554387,18280390,16775109,67100615,50321349]
private def b26203 := child b26186 262111 5
private def cb26203 := childVector b26203 [33554387,18280390,50321349,73596355,33550145]
private def b26205 := child b26203 285631 6
private def cb26205 := childVector b26205 [33554387,50321349,73596355,33550145,36560705]
private def b26228 := child b26205 524221 1
private def cb26228 := childVector b26228 [33554387,50321349,73596355,36560705,146243011]
private def b26229 := child b26228 524287 19
private def cb26229 := childVector b26229 [50321349,268433349,73596355,36560705,146243011,67108673]
private def b26252 := child b26229 571261 1
private def cb26252 := childVector b26252 [50321349,399426113,268433349,73596355,67108673,292485571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26252 : Safe b26252 := verifySplit b26252 (join (verifyGroup cb26252 0 4 38 4026088796042673906201049306550477) (verifyGroup cb26252 4 2 63 5374467990040642162361496143473082575980375162457788173))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26229 : Safe b26229 := verifySplit b26229 (join (verifyGroup cb26229 0 3 22 62833410049421) (join (singleton hb26252) (verifyGroup cb26229 4 2 5 790)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26228 : Safe b26228 := verifySplit b26228 (join (singleton hb26229) (verifyGroup cb26228 1 4 9 2852))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26205 : Safe b26205 := verifySplit b26205 (join (verifyGroup cb26205 0 3 22 13514287878873295) (join (singleton hb26228) (verifyGroup cb26205 4 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26203 : Safe b26203 := verifySplit b26203 (join (verifyGroup cb26203 0 1 1 0) (join (singleton hb26205) (verifyGroup cb26203 2 3 6 812)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26186 : Safe b26186 := verifySplit b26186 (join (verifyGroup cb26186 0 2 16 26019742) (join (singleton hb26203) (verifyGroup cb26186 3 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26184 : Safe b26184 := verifySplit b26184 (join (verifyGroup cb26184 0 1 1 0) (join (singleton hb26186) (verifyGroup cb26184 2 2 10 199962)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26183 : Safe b26183 := verifySplit b26183 (join (singleton hb26184) (verifyGroup cb26183 1 3 9 101131))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25879 : Safe b25879 := verifySplit b25879 (join (verifyGroup cb25879 0 2 2 0) (join (singleton hb25882) (join (singleton hb26183) (verifyGroup cb25879 4 1 82 2317508376690380967098341114376903166630401858896469545871506969551))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25878 : Safe b25878 := verifySplit b25878 (join (singleton hb25879) (verifyGroup cb25878 1 2 2 3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb25863 : Safe b25863 := verifySplit b25863 (join (verifyGroup cb25863 0 1 14 303696143) (join (singleton hb25878) (verifyGroup cb25863 2 4 83 648934432355454026651873380465072782011889592597124500290009162146763)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb2 : Safe b2 := verifySplit b2 (join (verifyGroup cb2 0 1 12 851) (join (singleton hb15) (join (verifyGroup cb2 2 1 13 852939) (join (singleton hb24339) (join (verifyGroup cb2 4 2 2 0) (join (singleton hb25863) (verifyGroup cb2 7 7 47 8513603195183629006733372434792905)))))))
private def b26610 := child b0 991 5
private def cb26610 := childVector b26610 [524237,393163,215746,863172,1294787,1170372,442312,1769418,971073,1942210,438849,1755587,507331,1141569]
private def b26638 := child b26610 6143 11
private def cb26638 := childVector b26638 [524237,863172,3121095,1294787,1170372,507331,1141569,1572546,2358849]
private def b26639 := child b26638 8191 13
private def cb26639 := childVector b26639 [863172,3452870,3121095,4718541,1294787,1170372,1141569,1572546,2358849,1048385]
private def b26640 := child b26639 13487 4
private def cb26640 := childVector b26640 [8388561,3121095,1572546,2358849,1048385]
private def b26650 := child b26640 16381 1
private def cb26650 := childVector b26650 [8388561,3121095,12484553,12177350,1572546,2358849]
private def b26695 := child b26650 36857 1
private def cb26695 := childVector b26695 [8388561,33554387,37741508]
private def b26696 := child b26695 131071 17
private def cb26696 := childVector b26696 [33554387,129892299,37741508]
private def b26697 := child b26696 524287 19
private def cb26697 := childVector b26697 [129892299,220970952,37741508,268433349,67108673]
private def b26700 := child b26697 589711 4
private def cb26700 := childVector b26700 [129892299,220970952,268433349,67108673,75482945]
private def b26704 := child b26700 1048573 1
private def cb26704 := childVector b26704 [129892299,220970952,268433349,75482945]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26704 : Safe b26704 := verifySplit b26704 (verifyGroup cb26704 0 4 96 349255209165454988448364571969166855824973203748151853172336527515151013700096450749249136117191113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26700 : Safe b26700 := verifySplit b26700 (join (verifyGroup cb26700 0 3 3 0) (join (singleton hb26704) (verifyGroup cb26700 4 1 63 13806189579826180664015435862486161759032904416853005133)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26697 : Safe b26697 := verifySplit b26697 (join (verifyGroup cb26697 0 2 2 0) (join (singleton hb26700) (verifyGroup cb26697 3 2 2 6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26696 : Safe b26696 := verifySplit b26696 (join (singleton hb26697) (verifyGroup cb26696 1 2 5 1558))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26695 : Safe b26695 := verifySplit b26695 (join (singleton hb26696) (verifyGroup cb26695 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26650 : Safe b26650 := verifySplit b26650 (join (verifyGroup cb26650 0 5 44 198922171019732480053146738701) (singleton hb26695))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26640 : Safe b26640 := verifySplit b26640 (join (verifyGroup cb26640 0 4 9 60) (singleton hb26650))
private def b26890 := child b26639 16381 1
private def cb26890 := childVector b26890 [8388561,3452870,6905799,3121095,4718541,1294787,1170372,1141569,1572546,2358849,7076673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26890 : Safe b26890 := verifySplit b26890 (join (verifyGroup cb26890 0 9 95 51800668795068764204842500182526884259681651434230715580985515286468110) (verifyGroup cb26890 9 2 6 13))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26639 : Safe b26639 := verifySplit b26639 (join (singleton hb26640) (join (verifyGroup cb26639 1 8 17 503915544) (singleton hb26890)))
private def b26999 := child b26638 7927 3
private def cb26999 := childVector b26999 [524237,863172,3452870,3121095,4718541,1294787,1170372,1572546,2358849]
private def b27000 := child b26999 8191 13
private def cb27000 := childVector b27000 [8388561,3452870,6905799,3121095,12484553,4718541,18874319,1294787,20717511,1572546,2358849,7076673,16775109,12581315]
private def b27030 := child b27000 48767 7
private def cb27030 := childVector b27030 [8388561,33554387,3452870,6905799,16775109,12581315,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27030 : Safe b27030 := verifySplit b27030 (join (verifyGroup cb27030 0 2 12 3855) (join (verifyGroup cb27030 2 1 95 1097969133407580248301873058411257334133012457782371531703212764389047554945749677005) (verifyGroup cb27030 3 4 30 13835252021934023501)))
private def b27179 := child b27000 24571 2
private def cb27179 := childVector b27179 [8388561,33554387,36543428,50331602,55246794,12484553,49938379,54815171,18874319,20717511,97406918,36527555,16775109,67100615,12581315,37744067,50321349,113223107]
private def b27180 := child b27179 131071 17
private def cb27180 := childVector b27180 [50331602,55246794,49938379,54815171,219260869,662962124,299630540,128861249,97406918,855354945,386583873,67100615,50321349,399426113,301928390,603856839,113223107,268433349]
private def b27181 := child b27180 786431 18
private def cb27181 := childVector b27181 [3196059601,3508174793,7016349642,855354945,3421419971,386583873,3092671428,1767683266,1597834691,399426113,603856839,4294934473,2130690113,603978946,1207957955]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27181 : Safe b27181 := verifySplit b27181 (join (verifyGroup cb27181 0 10 90 144813305363654525396321334966948688988795834298093171986454339672) (verifyGroup cb27181 10 5 25 64798781576862697741))
private def b27297 := child b27180 863231 10
private def cb27297 := childVector b27297 [3196059601,386583873,3092671428,1597834691,399426113,301928390,603856839,268433349,2130690113,220987074,3535794118]
private def b27318 := child b27297 4194271 5
private def cb27318 := childVector b27318 [3196059601,8247123911,3092671428,1597834691,8311047233,9661710283,19323420620,3535794118,2147466691]
private def b27339 := child b27318 33554167 3
private def cb27339 := childVector b27339 [3196059601,8247123911,32988495817,3092671428,8311047233,9661710283,19323420620,3535794118,12884800065]
private def b27368 := child b27339 55246783 6
private def cb27368 := childVector b27368 [51136954325,8247123911,32988495817,103066632144,8311047233,132976756677,9661710283,19323420620,76689825735,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27368 : Safe b27368 := verifySplit b27368 (join (verifyGroup cb27368 0 10 84 2058394471543194127412877713977820091285869463235774629488483411477700600726) (verifyGroup cb27368 10 2 14 5920491791))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27339 : Safe b27339 := verifySplit b27339 (join (verifyGroup cb27339 0 7 28 252836150910137357) (join (singleton hb27368) (verifyGroup cb27339 8 1 2 7)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27318 : Safe b27318 := verifySplit b27318 (join (verifyGroup cb27318 0 8 20 317924231447433) (singleton hb27339))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27297 : Safe b27297 := verifySplit b27297 (join (verifyGroup cb27297 0 7 20 757392609798) (join (singleton hb27318) (verifyGroup cb27297 8 3 51 207293062350378969786782146759482)))
private def b27629 := child b27180 1048447 7
private def cb27629 := childVector b27629 [219260869,1207959509,662962124,299630540,128861249,855354945,386583873,399426113,301928390,603856839,1811570631,268433349,2130690113,134201153,402603585]
private def b27644 := child b27629 2013457 1
private def cb27644 := childVector b27644 [137438953439,56572772308,84859158483,339436634069,154587365327,84841893830,169683787719,57970261964,25769607114,42429255489,25766633415,65976958921,49482719175,296896315336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27644 : Safe b27644 := verifySplit b27644 (join (verifyGroup cb27644 0 8 53 10192684703662629075380617939786251121812505485) (join (verifyGroup cb27644 8 2 56 4136488835921752388669925752404973271197330039876064399852852691) (join (verifyGroup cb27644 10 2 95 15254110811671019264000612652935035297491086264908845398818446098389850051174678574558338910820051) (verifyGroup cb27644 12 2 23 320511175353169))))
private def b27904 := child b27629 4194271 5
private def cb27904 := childVector b27904 [3196059601,3508174793,1207959509,662962124,299630540,855354945,3421419971,386583873,3092671428,399426113,301928390,603856839,1811570631,402603585,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27904 : Safe b27904 := verifySplit b27904 (join (verifyGroup cb27904 0 10 79 1893098829141412209891109904286610430116289863148633414353495076) (join (verifyGroup cb27904 10 3 77 407236118167258930323168959169993730266357887200887125) (verifyGroup cb27904 13 2 22 23018675225)))
private def b28084 := child b27629 2096893 1
private def cb28084 := childVector b28084 [3196059601,51136954325,3508174793,7016349642,56130797517,38352715731,36495146952,8247123911,32988495817,3421419971,3092671428,18556028869,37112057798,9661710283,19323420620,10605236675,4294934473,25769607114,42429255489,34087092545]
private def b28274 := child b28084 67108351 9
private def cb28274 := childVector b28274 [137438953439,56572772308,51136954325,56130797517,84859158483,38352715731,36495146952,8247123911,32988495817,82114080710,18556028869,37112057798,74224115655,9661710283,19323420620,154587365327,10605236675,84841893830,76689825735,57970261964,34087092545,34359475651,51539213506]
private def b28442 := child b28274 301928447 12
private def cb28442 := childVector b28442 [137438953439,56572772308,51136954325,56130797517,36495146952,32988495817,34087092545,206132969417,204522555586,34359475651,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb28442 : Safe b28442 := verifySplit b28442 (join (verifyGroup cb28442 0 6 63 81545768241535570765759598907150877416087888918) (join (verifyGroup cb28442 6 3 76 4583007724429919130726915863825535696805341402747136438732767825) (verifyGroup cb28442 9 2 81 74148904884092573315650021957579646975397288233967429849683483427801)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb28274 : Safe b28274 := verifySplit b28274 (join (verifyGroup cb28274 0 10 95 1819840820352126577906135222935354437562506072729601046) (join (verifyGroup cb28274 10 4 72 4058052940452653421508368170919758322745939186471852114825) (join (singleton hb28442) (join (verifyGroup cb28274 15 6 76 22448828284963551608700372514002655454424027153639334) (verifyGroup cb28274 21 2 56 3991254119405227347705535662247)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb28084 : Safe b28084 := verifySplit b28084 (join (verifyGroup cb28084 0 9 80 5788260815383137456124327386966632067230396827605526190707999445) (join (verifyGroup cb28084 9 5 96 4642381511316479805586624412310860495465950106508331541570523896016700573) (join (verifyGroup cb28084 14 2 13 106515) (join (singleton hb28274) (verifyGroup cb28084 17 3 3 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27629 : Safe b27629 := verifySplit b27629 (join (verifyGroup cb27629 0 4 14 44058245915213) (join (singleton hb27644) (join (verifyGroup cb27629 5 6 32 2666717596368334620950) (join (singleton hb27904) (join (verifyGroup cb27629 12 1 1 0) (join (singleton hb28084) (verifyGroup cb27629 14 1 8 4623)))))))
private def b28806 := child b27180 786271 5
private def cb28806 := childVector b28806 [3196059601,3508174793,7016349642,1207959509,662962124,855354945,3421419971,386583873,3092671428,1767683266,1597834691,4294934473,2130690113,2415424452,905784129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb28806 : Safe b28806 := verifySplit b28806 (join (verifyGroup cb28806 0 10 96 28532332797575693200082666036032709594892931551663449186489772269299068327405064312) (verifyGroup cb28806 10 5 21 3862253806603))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27180 : Safe b27180 := verifySplit b27180 (join (singleton hb27181) (join (singleton hb27297) (join (verifyGroup cb27180 2 6 59 628964592258788235234205803755426978667763217) (join (verifyGroup cb27180 8 3 50 299909349662013739915920848078009324369) (join (singleton hb27629) (join (singleton hb28806) (verifyGroup cb27180 13 5 20 633974246810642)))))))
private def b28944 := child b27179 524287 19
private def cb28944 := childVector b28944 [36543428,50331602,55246794,49938379,54815171,128861249,97406918,36527555,67100615,37744067,50321349,113223107,67108673]
private def b29171 := child b28944 786271 5
private def cb29171 := childVector b29171 [50331602,55246794,54815171,128861249,97406918,67100615,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29171 : Safe b29171 := verifySplit b29171 (join (verifyGroup cb29171 0 6 93 24157427772300693167473942430426969851204090538999037979370325) (verifyGroup cb29171 6 2 5 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb28944 : Safe b28944 := verifySplit b28944 (join (verifyGroup cb28944 0 1 86 56579777289321622551221847791164159375284476310693949334357) (join (verifyGroup cb28944 1 6 93 71058165388026057235680080561744130238710010745892777985418067) (join (verifyGroup cb28944 7 3 47 98937254296088895121536334436914107790159) (join (singleton hb29171) (verifyGroup cb28944 11 2 5 22)))))
private def b29296 := child b27179 195071 9
private def cb29296 := childVector b29296 [33554387,50331602,55246794,97406918,16775109,67100615,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29296 : Safe b29296 := verifySplit b29296 (join (verifyGroup cb29296 0 5 93 23066661517653016065444443892315506116107948904850217735343677565380510293) (verifyGroup cb29296 5 2 29 10901789112433623114684939))
private def b29490 := child b27179 262111 5
private def cb29490 := childVector b29490 [33554387,36543428,50331602,55246794,49938379,54815171,18874319,20717511,128861249,97406918,36527555,50321349,113223107,33550145]
private def b29491 := child b29490 524287 19
private def cb29491 := childVector b29491 [36543428,50331602,55246794,49938379,54815171,219260869,299630540,128861249,97406918,36527555,50321349,301928390,113223107,301951809,67108673,201326145]
private def b29706 := child b29491 786271 5
private def cb29706 := childVector b29706 [50331602,55246794,54815171,219260869,299630540,128861249,97406918,386583873,301951809,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29706 : Safe b29706 := verifySplit b29706 (join (verifyGroup cb29706 0 9 82 38231521896922710708876233595007441064191950790100449999584811938817943) (verifyGroup cb29706 9 2 35 1401147991463619042865119833))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29491 : Safe b29491 := verifySplit b29491 (join (verifyGroup cb29491 0 1 58 12582318806907256820193328064486822104908887) (join (verifyGroup cb29491 1 2 90 47080211863676442663644238785160544637852258799320345645917) (join (verifyGroup cb29491 3 7 66 173565761625294690667464838105098946363636672883509502419) (join (singleton hb29706) (verifyGroup cb29491 11 5 24 17848520)))))
private def b29927 := child b29490 524221 1
private def cb29927 := childVector b29927 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,299630540,128861249,97406918,36527555,50321349,301928390,113223107]
private def b29928 := child b29927 524287 19
private def cb29928 := childVector b29928 [50331602,55246794,49938379,54815171,219260869,662962124,299630540,128861249,97406918,855354945,386583873,50321349,399426113,301928390,603856839,113223107,603902529,67108673,201326145]
private def b30165 := child b29928 786271 5
private def cb30165 := childVector b30165 [3196059601,3508174793,7016349642,1207959509,662962124,855354945,3421419971,386583873,3092671428,603902529,4831220676,1073739717,2415914435,4831828932,2415424452,905784129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30165 : Safe b30165 := verifySplit b30165 (join (verifyGroup cb30165 0 14 96 9276432670676529620624935101934358757638487805947856716222539249826949192) (verifyGroup cb30165 14 2 10 1853455))
private def b30282 := child b29928 1048573 1
private def cb30282 := childVector b30282 [219260869,1207959509,662962124,299630540,128861249,855354945,386583873,399426113,301928390,603856839,1811570631,603902529,402651969,1207956033]
private def b30292 := child b30282 2013457 1
private def cb30292 := childVector b30292 [137438953439,56572772308,84859158483,339436634069,154587365327,84841893830,169683787719,57970261964,137438560203,75430147266,412315680715,65976958921,49482719175,296896315336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30292 : Safe b30292 := verifySplit b30292 (join (verifyGroup cb30292 0 7 84 7675104935712410549978770748623177988363706012609915841009292641427) (join (verifyGroup cb30292 7 4 51 581651210473892467911034641207099983) (join (verifyGroup cb30292 11 1 96 31822528167395722128707121567357450394338721551000247247993495438793917787) (verifyGroup cb30292 12 2 40 277840583893103028175233934553))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30282 : Safe b30282 := verifySplit b30282 (join (verifyGroup cb30282 0 4 9 1345888715) (join (singleton hb30292) (verifyGroup cb30282 5 9 36 99540240260855240129046972182)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29928 : Safe b29928 := verifySplit b29928 (join (verifyGroup cb29928 0 1 48 18714834173736274305895906048873828893) (join (verifyGroup cb29928 1 1 84 463075722393088875351267460021810359775565493170290585487041943) (join (verifyGroup cb29928 2 6 81 127311446972626522741423157946552604794978869755857916387091405494713070159) (join (verifyGroup cb29928 8 3 23 1033666023190991059) (join (singleton hb30165) (join (verifyGroup cb29928 12 5 10 467986) (join (singleton hb30282) (verifyGroup cb29928 18 1 7 17))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29927 : Safe b29927 := verifySplit b29927 (join (singleton hb29928) (join (verifyGroup cb29927 1 10 69 483808447981329199347599127664939332020141363495763) (verifyGroup cb29927 11 3 38 1434787544207084952851375547605)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb29490 : Safe b29490 := verifySplit b29490 (join (singleton hb29491) (join (verifyGroup cb29490 1 12 79 2957795372782713210727542168173863827269775340366410532156225192525) (singleton hb29927)))
private def b30715 := child b27179 196583 3
private def cb30715 := childVector b30715 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,128861249,97406918,50321349,201300932]
private def b30716 := child b30715 524287 19
private def cb30716 := childVector b30716 [36543428,50331602,55246794,49938379,54815171,219260869,128861249,97406918,386583873,50321349,399426113,301928390,201300932,67108673,201326145]
private def b30792 := child b30716 786271 5
private def cb30792 := childVector b30792 [219260869,128861249,97406918,855354945,386583873,201300932,1207805893,1073739717,201326145]
private def b30794 := child b30792 2013457 1
private def cb30794 := childVector b30794 [201300932,1207805893,1073739717,201326145,2415424452]
private def b30795 := child b30794 3145327 4
private def cb30795 := childVector b30795 [137438953439,56572772308,37715109570,51539509193,206158036939,226290657731,103058112459,339367143875,65976958921,49482719175,103066075081]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30795 : Safe b30795 := verifySplit b30795 (join (verifyGroup cb30795 0 8 65 1724535601660130762840679369576887001279563535282045133) (verifyGroup cb30795 8 3 54 6216556699459029524748059394255668437971))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30794 : Safe b30794 := verifySplit b30794 (join (singleton hb30795) (verifyGroup cb30794 1 4 28 98872451663406948092713490))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30792 : Safe b30792 := verifySplit b30792 (join (verifyGroup cb30792 0 1 1 0) (join (singleton hb30794) (verifyGroup cb30792 2 7 15 88304961737161)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30716 : Safe b30716 := verifySplit b30716 (join (verifyGroup cb30716 0 9 75 21298939764244784246410554005214710055757195062211749325242612562136337) (join (singleton hb30792) (verifyGroup cb30716 10 5 44 102128041781553904248895348031556)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb30715 : Safe b30715 := verifySplit b30715 (join (singleton hb30716) (verifyGroup cb30715 1 10 36 951228833466294606430837295375))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27179 : Safe b27179 := verifySplit b27179 (join (singleton hb27180) (join (singleton hb28944) (join (verifyGroup cb27179 2 3 21 257774977617) (join (singleton hb29296) (join (verifyGroup cb27179 6 6 71 72413512868107756034113333324769049695459486181443554373719478076) (join (singleton hb29490) (join (verifyGroup cb27179 13 1 1 0) (join (singleton hb30715) (verifyGroup cb27179 15 3 14 1954)))))))))
private def b31052 := child b27000 36857 1
private def cb31052 := childVector b31052 [8388561,33554387,36543428,3452870,6905799,3121095,12484553,16775109,12581315,37741508,28306114]
private def b31053 := child b31052 131071 17
private def cb31053 := childVector b31053 [33554387,36543428,50331602,55246794,12484553,49938379,54815171,16775109,67100615,12581315,37741508,28306114]
private def b31148 := child b31053 262111 5
private def cb31148 := childVector b31148 [33554387,36543428,50331602,55246794,49938379,54815171,97406918,37741508,28306114,33550145]
private def b31206 := child b31148 524221 1
private def cb31206 := childVector b31206 [33554387,36543428,50331602,55246794,49938379,54815171,97406918,37741508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31206 : Safe b31206 := verifySplit b31206 (join (verifyGroup cb31206 0 7 96 2218173699873613403693215943485880805468972474810935459202007) (verifyGroup cb31206 7 1 8 19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31148 : Safe b31148 := verifySplit b31148 (join (verifyGroup cb31148 0 9 57 906424669076876045191706078036823) (singleton hb31206))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31053 : Safe b31053 := verifySplit b31053 (join (verifyGroup cb31053 0 7 94 61135636736584100024594388174755641459181570907318350206071583769559) (join (singleton hb31148) (verifyGroup cb31053 8 4 14 362134)))
private def b31367 := child b31052 107903 7
private def cb31367 := childVector b31367 [8388561,33554387,16775109,37741508,27623106]
private def b31368 := child b31367 131071 17
private def cb31368 := childVector b31368 [33554387,128861249,16775109,67100615,37741508,27623106,110492612]
private def b31369 := child b31368 524287 19
private def cb31369 := childVector b31369 [128861249,67100615,37741508,110492612,268433349,67108673]
private def b31403 := child b31369 589711 4
private def cb31403 := childVector b31403 [128861249,67100615,110492612,268433349,67108673,75482945]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31403 : Safe b31403 := verifySplit b31403 (join (verifyGroup cb31403 0 2 94 504696158697326536737404659278130727861250082110825364249864647525828002) (join (verifyGroup cb31403 2 3 37 44779296266975579193816265739) (verifyGroup cb31403 5 1 81 29477297466302509719335887968994864522877624666627146836525773)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31369 : Safe b31369 := verifySplit b31369 (join (verifyGroup cb31369 0 2 33 688367974961232394521886) (join (singleton hb31403) (verifyGroup cb31369 3 3 6 1580)))
private def b31751 := child b31368 431611 2
private def cb31751 := childVector b31751 [33554387,128861249,67100615,37741508,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31751 : Safe b31751 := verifySplit b31751 (join (verifyGroup cb31751 0 3 88 304163291550843330904275692601202351961942709467964367259586438719710861) (verifyGroup cb31751 3 2 26 269867371077243504747917))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31368 : Safe b31368 := verifySplit b31368 (join (singleton hb31369) (join (verifyGroup cb31368 1 3 75 477615092875751188386184839689532279715623691359955428537383880610) (join (verifyGroup cb31368 4 1 54 4459301807652453504690981043438407527516797454221) (join (singleton hb31751) (verifyGroup cb31368 6 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31367 : Safe b31367 := verifySplit b31367 (join (singleton hb31368) (verifyGroup cb31367 1 4 70 34528675286992384464181570150293969541341707104309295138458))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31052 : Safe b31052 := verifySplit b31052 (join (singleton hb31053) (join (verifyGroup cb31052 1 3 42 441740268784700202019577909873555882216764) (join (singleton hb31367) (verifyGroup cb31052 5 6 30 6650495739531729247986253))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb27000 : Safe b27000 := verifySplit b27000 (join (verifyGroup cb27000 0 3 29 534912844851215) (join (singleton hb27030) (join (verifyGroup cb27000 4 5 11 928786) (join (singleton hb27179) (join (singleton hb31052) (verifyGroup cb27000 11 3 5 9))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26999 : Safe b26999 := verifySplit b26999 (join (singleton hb27000) (verifyGroup cb26999 1 8 19 3495955213))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26638 : Safe b26638 := verifySplit b26638 (join (singleton hb26639) (join (verifyGroup cb26638 1 4 7 11) (join (singleton hb26999) (verifyGroup cb26638 6 3 3 0))))
private def b31994 := child b26610 3371 2
private def cb31994 := childVector b31994 [524237,393163,3121095,4718541,1170372,507331,1141569]
private def b31995 := child b31994 8191 13
private def cb31995 := childVector b31995 [8388561,3121095,12484553,4718541,18874319,12177350,10355652,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31995 : Safe b31995 := verifySplit b31995 (join (verifyGroup cb31995 0 1 17 3935507) (join (verifyGroup cb31995 1 4 96 31543186965868337523947579024344120570534076518178531607385457966503379) (verifyGroup cb31995 5 4 4 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb31994 : Safe b31994 := verifySplit b31994 (join (singleton hb31995) (join (verifyGroup cb31994 1 4 84 141626039130890317451500450580117428951034132688016531637146304137205531611) (verifyGroup cb31994 5 2 32 1033067841812424852433)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb26610 : Safe b26610 := verifySplit b26610 (join (verifyGroup cb26610 0 1 27 180389053273) (join (singleton hb26638) (join (singleton hb31994) (verifyGroup cb26610 3 11 85 452031146683856156540942332367831978143946373273655911717960))))
private def b32337 := child b0 761 1
private def cb32337 := childVector b32337 [524237,4063179,2229954,863172,3452870,761799,4718541,1294787,2337732,876609]
private def b32338 := child b32337 8191 13
private def cb32338 := childVector b32338 [8388561,4063179,16252877,2229954,3452870,6905799,6094794,13380035,4718541,18874319,20717511,10035009,27371585,2337732,18702279,7013316,16775109,12581315]
private def b32407 := child b32338 63487 11
private def cb32407 := childVector b32407 [8388561,33554387,50331602,6905799,55246794,4718541,18874319,20717511,27371585,18702279,37404616,7013316,16775109,12581315,37744067]
private def b32408 := child b32407 131071 17
private def cb32408 := childVector b32408 [33554387,50331602,55246794,18874319,20717511,27371585,18702279,37404616,16775109,67100615,12581315,37744067]
private def b32506 := child b32408 262111 5
private def cb32506 := childVector b32506 [33554387,50331602,55246794,18874319,20717511,27371585,18702279,37404616,112213960,33550145]
private def b32569 := child b32506 427681 1
private def cb32569 := childVector b32569 [33554387,50331602,33550145,218972611]
private def b32646 := child b32569 524221 1
private def cb32646 := childVector b32646 [33554387,50331602,268433349,218972611]
private def b32647 := child b32646 524287 19
private def cb32647 := childVector b32647 [1207959509,780128198,268433349,218972611,656917955,1313835972,603902529,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32647 : Safe b32647 := verifySplit b32647 (join (verifyGroup cb32647 0 3 14 13388) (join (verifyGroup cb32647 3 5 89 539703907776640366249636098099122438751552345896118502291) (verifyGroup cb32647 8 1 26 198792013974636689)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32646 : Safe b32646 := verifySplit b32646 (join (singleton hb32647) (verifyGroup cb32646 1 3 18 54952653))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32569 : Safe b32569 := verifySplit b32569 (join (verifyGroup cb32569 0 2 76 3367374660926152252500639199297002453291187962995921) (join (singleton hb32646) (verifyGroup cb32569 3 1 1 0)))
private def b32857 := child b32506 524221 1
private def cb32857 := childVector b32857 [33554387,50331602,55246794,37404616,112213960,224427977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32857 : Safe b32857 := verifySplit b32857 (join (verifyGroup cb32857 0 1 96 7689876727135288607421078356020144203810392854947404254604581601523002029143) (verifyGroup cb32857 1 5 12 723209))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32506 : Safe b32506 := verifySplit b32506 (join (verifyGroup cb32506 0 5 62 10812132194537980205537854984484969263991319322837955413) (join (singleton hb32569) (join (verifyGroup cb32506 6 3 61 53959465067940844162920463445717325074108890233476175) (singleton hb32857))))
private def b32967 := child b32408 196583 3
private def cb32967 := childVector b32967 [33554387,50331602,55246794,27371585,18702279,37404616]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32967 : Safe b32967 := verifySplit b32967 (join (verifyGroup cb32967 0 3 30 3173079518952964819) (join (verifyGroup cb32967 3 1 91 304058092863705217353924638096387344681127076122917928986228925991531727) (verifyGroup cb32967 4 2 31 68082998792012969649148491)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32408 : Safe b32408 := verifySplit b32408 (join (verifyGroup cb32408 0 7 96 17700121772286909408280785806442689931351134527839303904081772909797384915) (join (verifyGroup cb32408 7 1 1 0) (join (singleton hb32506) (join (verifyGroup cb32408 9 1 1 0) (join (singleton hb32967) (verifyGroup cb32408 11 1 1 0))))))
private def b33123 := child b32407 107903 7
private def cb33123 := childVector b33123 [8388561,33554387,50331602,18702279,37404616,16775109,67100615,12581315,27623106,41434689]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33123 : Safe b33123 := verifySplit b33123 (join (verifyGroup cb33123 0 5 47 607644173424845803194717701379468648909) (verifyGroup cb33123 5 5 93 1276714499025120245785640899013642580850357708335827496710399364992191304195235242520908885))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32407 : Safe b32407 := verifySplit b32407 (join (singleton hb32408) (join (verifyGroup cb32407 1 2 2 0) (join (singleton hb33123) (verifyGroup cb32407 4 11 95 3845023712613281830224890930149796402962288152558802447637969269359069701274))))
private def b33360 := child b32338 34843 2
private def cb33360 := childVector b33360 [33554387,50331602,18874319,18702279,37404616,112213960,16775109,67100615,12581315,37744067,17839555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33360 : Safe b33360 := verifySplit b33360 (join (verifyGroup cb33360 0 4 96 1314544368133751783376706858682452125650971168344567034524414116667708046884270805) (verifyGroup cb33360 4 7 55 2577832624201440064053814517460638799997857858441))
private def b33512 := child b32338 53951 6
private def cb33512 := childVector b33512 [8388561,33554387,16252877,50331602,6094794,18702279,37404616,36235715,16775109,12581315]
private def b33513 := child b33512 131071 17
private def cb33513 := childVector b33513 [33554387,16252877,50331602,18702279,37404616,36235715,16775109,67100615,12581315,82868675]
private def b33544 := child b33513 253951 13
private def cb33544 := childVector b33544 [33554387,50331602,18702279,37404616,16775109,67100615,82868675,32505665,195034306]
private def b33545 := child b33544 524287 19
private def cb33545 := childVector b33545 [50331602,37404616,67100615,82868675,268433349,520091589,195034306,67108673,201326145]
private def b33574 := child b33545 1048447 7
private def cb33574 := childVector b33574 [82868675,268433349,520091589,195034306,780137412,67108673,201326145,134201153,402603585]
private def b33612 := child b33574 1048573 1
private def cb33612 := childVector b33612 [3535732682,1325899719,4294934473,520091589,2080366535,780137412,6241099719]
private def b33616 := child b33612 8126431 5
private def cb33616 := childVector b33616 [3535732682,4294934473,25769607114,25766633415,4160732611,16642930629]
private def b33640 := child b33616 65011447 3
private def cb33640 := childVector b33640 [42428792780,4294934473,25769607114,25766633415,49928791234]
private def b33642 := child b33640 67108351 9
private def cb33642 := childVector b33642 [137438953439,204279381974,612838146006,42428792780,549688180685,204254250690,306381376065,137438560203,412315680715,133143443397,49928791234,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33642 : Safe b33642 := verifySplit b33642 (join (verifyGroup cb33642 0 9 66 803219302149850969331609602932246837923152595) (join (verifyGroup cb33642 9 1 82 90893126593172232456791921891413977616338392968567148843160791) (verifyGroup cb33642 10 2 77 272607734035711348519989034891285284717231802388506238258807508009809)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33640 : Safe b33640 := verifySplit b33640 (join (verifyGroup cb33640 0 1 1 0) (join (singleton hb33642) (verifyGroup cb33640 2 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33616 : Safe b33616 := verifySplit b33616 (join (verifyGroup cb33616 0 4 23 224345656077) (join (singleton hb33640) (verifyGroup cb33616 5 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33612 : Safe b33612 := verifySplit b33612 (join (verifyGroup cb33612 0 3 3 6) (join (singleton hb33616) (verifyGroup cb33612 4 3 8 2825)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33574 : Safe b33574 := verifySplit b33574 (join (verifyGroup cb33574 0 5 37 129935280705382358235892805038927) (join (singleton hb33612) (verifyGroup cb33574 6 3 89 43903918494663827713430870203704635489728692089220003328589971145161)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33545 : Safe b33545 := verifySplit b33545 (join (verifyGroup cb33545 0 2 28 3633353887793322234229451) (join (singleton hb33574) (verifyGroup cb33545 3 6 34 7853449248104557643663312905)))
private def b34018 := child b33544 262111 5
private def cb34018 := childVector b34018 [3535732682,1325899719,4294934473,520091589,2080366535,780137412,6241099719,6441639879]
private def b34022 := child b34018 8126431 5
private def cb34022 := childVector b34022 [3535732682,4294934473,25769607114,6441639879,4160732611,16642930629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34022 : Safe b34022 := verifySplit b34022 (join (verifyGroup cb34022 0 4 62 10731593150183053001765965226147442791803962203933574541) (verifyGroup cb34022 4 2 38 54605835791022842710975932815))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34018 : Safe b34018 := verifySplit b34018 (join (verifyGroup cb34018 0 3 3 6) (join (singleton hb34022) (verifyGroup cb34018 4 4 9 4619)))
private def b34138 := child b33544 507901 1
private def cb34138 := childVector b34138 [33554387,50331602,37404616,67100615,82868675,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34138 : Safe b34138 := verifySplit b34138 (join (verifyGroup cb34138 0 2 87 483804743001054055589724949708604210306222615179689930111120410395217931954252796347171326932316753) (verifyGroup cb34138 2 4 39 486852687855756040728181013553735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33544 : Safe b33544 := verifySplit b33544 (join (singleton hb33545) (join (verifyGroup cb33544 1 3 15 1237802615497) (join (singleton hb34018) (join (verifyGroup cb33544 5 2 6 13) (join (singleton hb34138) (verifyGroup cb33544 8 1 1 0))))))
private def b34293 := child b33513 262111 5
private def cb34293 := childVector b34293 [33554387,50331602,195035087,18702279,37404616,36235715,82868675,33550145]
private def b34351 := child b34293 524221 1
private def cb34351 := childVector b34351 [33554387,50331602,195035087,37404616,36235715,289886150,82868675,268433349]
private def b34352 := child b34351 524287 19
private def cb34352 := childVector b34352 [1560281042,3120562131,1546059722,289886150,3535732682,1325899719,268433349,520089665,1073739717,2080370753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34352 : Safe b34352 := verifySplit b34352 (join (verifyGroup cb34352 0 6 8 72) (join (verifyGroup cb34352 6 1 90 593494920886024749131575507082320902272351920740514953822797623305103) (verifyGroup cb34352 7 3 29 174427839227251174938888973)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34351 : Safe b34351 := verifySplit b34351 (join (singleton hb34352) (verifyGroup cb34351 1 7 15 19336937801))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34293 : Safe b34293 := verifySplit b34293 (join (verifyGroup cb34293 0 7 57 2453139282235486282681689773472407032468185) (singleton hb34351))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33513 : Safe b33513 := verifySplit b33513 (join (verifyGroup cb33513 0 1 30 1328400816401667371601) (join (singleton hb33544) (join (verifyGroup cb33513 2 4 27 665387784189331482002) (join (singleton hb34293) (verifyGroup cb33513 7 3 19 3516982934)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb33512 : Safe b33512 := verifySplit b33512 (join (singleton hb33513) (join (verifyGroup cb33512 1 7 90 270351698072453570667203965679600932765717440264874411934518986606118) (verifyGroup cb33512 8 2 25 1793070918448974097)))
private def b34629 := child b32338 107903 7
private def cb34629 := childVector b34629 [8388561,33554387,16252877,18702279,16775109,12581315,27623106]
private def b34630 := child b34629 131071 17
private def cb34630 := childVector b34630 [33554387,16252877,50331602,18702279,37404616,36235715,16775109,12581315,27623106,41434689]
private def b34632 := child b34630 253951 13
private def cb34632 := childVector b34632 [33554387,50331602,18702279,37404616,16775109,67100615,27623106,41434689,32505665]
private def b34646 := child b34632 262111 5
private def cb34646 := childVector b34646 [33554387,50331602,18702279,37404616,27623106,41434689,32505665,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34646 : Safe b34646 := verifySplit b34646 (join (verifyGroup cb34646 0 4 57 25574971834789616321116695828772245628055567) (join (verifyGroup cb34646 4 2 71 2108213570305329470968805961644514074628194289035019215) (verifyGroup cb34646 6 2 66 3291810211637172830627485351241973780267145823313)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34632 : Safe b34632 := verifySplit b34632 (join (verifyGroup cb34632 0 4 13 2370612) (join (singleton hb34646) (verifyGroup cb34632 5 4 32 1212762211485342)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34630 : Safe b34630 := verifySplit b34630 (join (verifyGroup cb34630 0 1 1 0) (join (singleton hb34632) (verifyGroup cb34630 2 8 67 804402430965248008464420893168615160389446150)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34629 : Safe b34629 := verifySplit b34629 (join (singleton hb34630) (verifyGroup cb34629 1 6 21 53601293325350))
private def b34961 := child b32338 95231 10
private def cb34961 := childVector b34961 [8388561,33554387,6905799,27371585,18702279,37404616,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb34961 : Safe b34961 := verifySplit b34961 (join (verifyGroup cb34961 0 2 40 21764561708974504970366997) (verifyGroup cb34961 2 6 67 150797603550373613222670364470073422696514026294639190127565))
private def b35070 := child b32338 73727 13
private def cb35070 := childVector b35070 [8388561,33554387,16252877,27371585,16775109]
private def b35071 := child b35070 131071 17
private def cb35071 := childVector b35071 [33554387,16252877,27371585,16775109,67100615]
private def b35073 := child b35071 253951 13
private def cb35073 := childVector b35073 [33554387,27371585,16775109,67100615,32505665]
private def b35115 := child b35073 262111 5
private def cb35115 := childVector b35115 [33554387,27371585,32505665,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35115 : Safe b35115 := verifySplit b35115 (join (verifyGroup cb35115 0 3 95 106845561912990062339729869105165630871169235594162368597734864170046393204973224841) (verifyGroup cb35115 3 1 42 18540191043926094540156722659672777))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35073 : Safe b35073 := verifySplit b35073 (join (verifyGroup cb35073 0 2 41 4546473657323865435409873027795721) (join (singleton hb35115) (verifyGroup cb35073 3 2 9 91282)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35071 : Safe b35071 := verifySplit b35071 (join (verifyGroup cb35071 0 1 1 0) (join (singleton hb35073) (verifyGroup cb35071 2 3 18 8004824098554774)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35070 : Safe b35070 := verifySplit b35070 (join (singleton hb35071) (verifyGroup cb35070 1 4 15 23635106330))
private def b35299 := child b32338 36527 4
private def cb35299 := childVector b35299 [33554387,16252877,50331602,55246794,13380035,16775109,67100615,12581315,56105411]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35299 : Safe b35299 := verifySplit b35299 (join (verifyGroup cb35299 0 4 93 111498093440158292809416838058735804290154876099985361117668733828423594024742932256961235) (verifyGroup cb35299 4 5 44 383571855383485650516961889935055700425))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32338 : Safe b32338 := verifySplit b32338 (join (verifyGroup cb32338 0 1 68 12726350085780392796389973494543944865) (join (singleton hb32407) (join (verifyGroup cb32338 2 1 1 3) (join (singleton hb33360) (join (singleton hb33512) (join (singleton hb34629) (join (singleton hb34961) (join (verifyGroup cb32338 7 1 1 0) (join (singleton hb35070) (join (verifyGroup cb32338 9 4 4 0) (join (singleton hb35299) (verifyGroup cb32338 14 4 21 158572631737750))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb32337 : Safe b32337 := verifySplit b32337 (join (singleton hb32338) (verifyGroup cb32337 1 9 20 848306479156))
private def b35478 := child b0 1523 2
private def cb35478 := childVector b35478 [524237,253895,393163,215746,863172,761799,285636,389826,584769]
private def b35480 := child b35478 3967 7
private def cb35480 := childVector b35480 [524237,393163,863172,1294787,389826,584769,507713,1523265]
private def b35490 := child b35480 6143 11
private def cb35490 := childVector b35490 [524237,863172,584769,507713,1523265,1572546]
private def b35509 := child b35490 7933 1
private def cb35509 := childVector b35509 [524237,863172,584769,2339267,1572546,2358849]
private def b35510 := child b35509 8191 13
private def cb35510 := childVector b35510 [863172,3452870,584769,2339267,1572546,2358849,4061635,1048385]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35510 : Safe b35510 := verifySplit b35510 (join (verifyGroup cb35510 0 7 96 6785374424489639862249739150392626385980443367439534157585213191344115336589) (verifyGroup cb35510 7 1 61 3288628522635477866513025838701435004221521430035))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35509 : Safe b35509 := verifySplit b35509 (join (singleton hb35510) (verifyGroup cb35509 1 5 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35490 : Safe b35490 := verifySplit b35490 (join (verifyGroup cb35490 0 3 18 38780559573) (join (singleton hb35509) (verifyGroup cb35490 4 2 2 0)))
private def b35677 := child b35480 6091 2
private def cb35677 := childVector b35677 [524237,393163,863172,1294787,507713,1523265]
private def b35693 := child b35677 6143 11
private def cb35693 := childVector b35693 [524237,863172,3452870,507713,1523265,1572546,2358849]
private def b35694 := child b35693 8191 13
private def cb35694 := childVector b35694 [8388561,863172,3452870,6905799,8124357,1523265,4677826,1572546,2358849,1048385]
private def b35704 := child b35694 23801 1
private def cb35704 := childVector b35704 [8388561,12474309,1572546,6092994]
private def b35707 := child b35704 24571 2
private def cb35707 := childVector b35707 [8388561,12474309,16775109,6092994]
private def b35717 := child b35707 95203 2
private def cb35717 := childVector b35717 [8388561,33554387,12474309,16775109]
private def b35718 := child b35717 131071 17
private def cb35718 := childVector b35718 [33554387,12474309,16775109,67100615,50321349,48743875]
private def b35720 := child b35718 194911 5
private def cb35720 := childVector b35720 [33554387,16775109,67100615,50321349,48743875]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35720 : Safe b35720 := verifySplit b35720 (join (verifyGroup cb35720 0 1 93 595873684597681883151860964569855778937817753530609892033204066714346819434044707484526281423) (verifyGroup cb35720 1 4 23 10457437742003536591))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35718 : Safe b35718 := verifySplit b35718 (join (verifyGroup cb35718 0 1 1 3) (join (singleton hb35720) (verifyGroup cb35718 2 4 43 1703002557466846117518467789)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35717 : Safe b35717 := verifySplit b35717 (join (singleton hb35718) (verifyGroup cb35717 1 3 17 206252150042))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35707 : Safe b35707 := verifySplit b35707 (join (verifyGroup cb35707 0 3 9 50571) (singleton hb35717))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35704 : Safe b35704 := verifySplit b35704 (join (verifyGroup cb35704 0 2 2 0) (join (singleton hb35707) (verifyGroup cb35704 3 1 1 0)))
private def b35908 := child b35694 16381 1
private def cb35908 := childVector b35908 [8388561,3452870,6905799,8124357,1523265,12474309,4677826,18711492,1572546,2358849]
private def b35950 := child b35908 24571 2
private def cb35950 := childVector b35950 [8388561,33554387,50331602,6905799,55246794,8124357,12474309,18711492,25161155,50321349]
private def b35951 := child b35950 131071 17
private def cb35951 := childVector b35951 [33554387,50331602,55246794,129990601,438162114,50321349,301928390,268433349]
private def b35952 := child b35951 524287 19
private def cb35952 := childVector b35952 [129990601,1559887819,798359499,438162114,1197539274,301928390,603856839,268433349,1073739717,201326145]
private def b35953 := child b35952 2031103 9
private def cb35953 := childVector b35953 [798359499,1197539274,2147090379,603856839,9661710283,4294934473,1073739717,1039924675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35953 : Safe b35953 := verifySplit b35953 (join (verifyGroup cb35953 0 4 96 31224270365673312777084160034174491928584842260451123392418580053157327) (join (verifyGroup cb35953 4 3 52 35442680856941199248629031981459007817540) (verifyGroup cb35953 7 1 54 38170402423838346809653165216224297923153)))
private def b36178 := child b35952 4194271 5
private def cb36178 := childVector b36178 [1559887819,798359499,438162114,1197539274,2147090379,301928390,603856839,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36178 : Safe b36178 := verifySplit b36178 (join (verifyGroup cb36178 0 6 88 631584151043155715166334801330626581318728518291951620788402463447236227969205607601690) (verifyGroup cb36178 6 3 18 55910146765))
private def b36286 := child b35952 3145721 1
private def cb36286 := childVector b36286 [798359499,438162114,2147090379,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36286 : Safe b36286 := verifySplit b36286 (join (verifyGroup cb36286 0 3 5 9) (verifyGroup cb36286 3 1 96 150301963919376705175166757191500040942149845516726936871588049220174185632893179205821254582989))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35952 : Safe b35952 := verifySplit b35952 (join (singleton hb35953) (join (verifyGroup cb35952 1 6 22 3024892212246) (join (singleton hb36178) (join (verifyGroup cb35952 8 1 1 0) (singleton hb36286)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35951 : Safe b35951 := verifySplit b35951 (join (singleton hb35952) (join (verifyGroup cb35951 1 4 23 96866008286029) (verifyGroup cb35951 5 3 81 30330274576747293696378178063929853562723131300709563455718670512975)))
private def b36514 := child b35950 126943 5
private def cb36514 := childVector b36514 [33554387,50331602,55246794,438162114,50321349,301928390]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36514 : Safe b36514 := verifySplit b36514 (join (verifyGroup cb36514 0 2 96 146812560025464684830753157675848134610219500231399700784018385974919109561394431558377612119) (verifyGroup cb36514 2 4 6 36))
private def b36617 := child b35950 194911 5
private def cb36617 := childVector b36617 [33554387,50331602,55246794,129990601,25161155,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36617 : Safe b36617 := verifySplit b36617 (join (verifyGroup cb36617 0 5 95 106344631400757179153679940168282236310957061202860345330159328033942558647437025875) (verifyGroup cb36617 5 1 4 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35950 : Safe b35950 := verifySplit b35950 (join (singleton hb35951) (join (verifyGroup cb35950 1 4 22 1517757143567) (join (singleton hb36514) (join (singleton hb36617) (verifyGroup cb35950 7 3 11 1180363)))))
private def b36728 := child b35908 36857 1
private def cb36728 := childVector b36728 [8388561,33554387,8124357,12474309,37741508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36728 : Safe b36728 := verifySplit b36728 (join (verifyGroup cb36728 0 2 7 1163) (verifyGroup cb36728 2 3 94 4269090656923609681485459234943379228556406472862270452070929918487297008150549197))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35908 : Safe b35908 := verifySplit b35908 (join (verifyGroup cb35908 0 8 41 1949998551733655225317117147579915) (join (singleton hb35950) (singleton hb36728)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35694 : Safe b35694 := verifySplit b35694 (join (verifyGroup cb35694 0 5 9 794) (join (singleton hb35704) (join (verifyGroup cb35694 6 3 10 38) (singleton hb35908))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35693 : Safe b35693 := verifySplit b35693 (join (singleton hb35694) (verifyGroup cb35693 1 6 34 3748767307586538316))
private def b36866 := child b35677 7933 1
private def cb36866 := childVector b36866 [524237,863172,1294787]
private def b36867 := child b36866 8191 13
private def cb36867 := childVector b36867 [863172,3452870,4718541,1294787,4677826,4061635,1048385]
private def b36868 := child b36867 13487 4
private def cb36868 := childVector b36868 [8388561,4677826,4061635,1048385]
private def b36876 := child b36868 16381 1
private def cb36876 := childVector b36876 [8388561,33554387,50331602,12474309,18711492,64987079,12185027,48740293,25161155]
private def b36877 := child b36876 131071 17
private def cb36877 := childVector b36877 [33554387,50331602,12474309,18711492,64987079,12185027,48740293,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36877 : Safe b36877 := verifySplit b36877 (join (verifyGroup cb36877 0 5 74 65839769440803721115413945503442138399600773938731269044946654035) (verifyGroup cb36877 5 3 62 1162969604795972122545904769823689190183905398830171531))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36876 : Safe b36876 := verifySplit b36876 (join (singleton hb36877) (verifyGroup cb36876 1 8 25 159586103332156))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36868 : Safe b36868 := verifySplit b36868 (join (verifyGroup cb36868 0 3 7 52) (singleton hb36876))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36867 : Safe b36867 := verifySplit b36867 (join (singleton hb36868) (verifyGroup cb36867 1 6 42 7463909832577629747765375584))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb36866 : Safe b36866 := verifySplit b36866 (join (singleton hb36867) (verifyGroup cb36866 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35677 : Safe b35677 := verifySplit b35677 (join (verifyGroup cb35677 0 1 15 251732559) (join (singleton hb35693) (join (verifyGroup cb35677 2 2 2 0) (join (singleton hb36866) (verifyGroup cb35677 5 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35480 : Safe b35480 := verifySplit b35480 (join (verifyGroup cb35480 0 1 9 2831) (join (singleton hb35490) (join (verifyGroup cb35480 2 2 2 0) (join (singleton hb35677) (verifyGroup cb35480 5 3 26 58626070061066138)))))
private def b37120 := child b35478 3371 2
private def cb37120 := childVector b37120 [524237,253895,393163,761799,389826,584769]
private def b37125 := child b37120 3967 7
private def cb37125 := childVector b37125 [524237,393163,389826,584769,2339267,507713,1523265]
private def b37175 := child b37125 7933 1
private def cb37175 := childVector b37175 [524237,584769,2339267,4061635]
private def b37176 := child b37175 8191 13
private def cb37176 := childVector b37176 [8388561,33554387,50331602,10355652,4061635,12185027,48740293,16775109,12581315]
private def b37177 := child b37176 131071 17
private def cb37177 := childVector b37177 [33554387,50331602,10355652,64987079,12185027,48740293,16775109,67100615,12581315]
private def b37254 := child b37177 262111 5
private def cb37254 := childVector b37254 [33554387,50331602,149716937,64987079,48740293,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37254 : Safe b37254 := verifySplit b37254 (join (verifyGroup cb37254 0 5 73 205559936598358375169708093502597730386088350419) (verifyGroup cb37254 5 1 37 831238429587726462780497))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37177 : Safe b37177 := verifySplit b37177 (join (verifyGroup cb37177 0 6 76 271443789515335931010743601332350745416961048289751764241) (join (singleton hb37254) (verifyGroup cb37177 7 2 56 24524798309470306597673997946572353169046)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37176 : Safe b37176 := verifySplit b37176 (join (singleton hb37177) (verifyGroup cb37176 1 8 43 8172480325442381210299149364))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37175 : Safe b37175 := verifySplit b37175 (join (singleton hb37176) (verifyGroup cb37175 1 3 17 22476105524875))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37125 : Safe b37125 := verifySplit b37125 (join (verifyGroup cb37125 0 5 49 197194878025457847953963388958726517994317) (join (singleton hb37175) (verifyGroup cb37125 6 1 1 0)))
private def b37488 := child b37120 6091 2
private def cb37488 := childVector b37488 [524237,393163,761799]
private def b37494 := child b37488 6143 11
private def cb37494 := childVector b37494 [524237,1572546]
private def b37495 := child b37494 8191 13
private def cb37495 := childVector b37495 [8388561,4063179,12474309,1572546,1048385]
private def b37499 := child b37495 24571 2
private def cb37499 := childVector b37499 [8388561,33554387,4063179,16252877,12474309,16775109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37499 : Safe b37499 := verifySplit b37499 (join (verifyGroup cb37499 0 2 78 72431579516025024762553698974771308938516780689342003394075740047) (verifyGroup cb37499 2 4 75 593356912038318071898965735802940360238642902076621182243105016443729))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37495 : Safe b37495 := verifySplit b37495 (join (verifyGroup cb37495 0 3 3 0) (join (singleton hb37499) (verifyGroup cb37495 4 1 38 53723264447431576043766479)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37494 : Safe b37494 := verifySplit b37494 (join (singleton hb37495) (verifyGroup cb37494 1 1 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37488 : Safe b37488 := verifySplit b37488 (join (verifyGroup cb37488 0 1 5 1161) (join (singleton hb37494) (verifyGroup cb37488 2 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37120 : Safe b37120 := verifySplit b37120 (join (verifyGroup cb37120 0 1 4 11) (join (singleton hb37125) (join (verifyGroup cb37120 2 2 6 25161) (join (singleton hb37488) (verifyGroup cb37120 5 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb35478 : Safe b35478 := verifySplit b35478 (join (verifyGroup cb35478 0 1 1 3) (join (singleton hb35480) (join (verifyGroup cb35478 2 1 10 973) (join (singleton hb37120) (verifyGroup cb35478 4 5 24 211537021325068)))))
private def b37718 := child b0 743 3
private def cb37718 := childVector b37718 [524237,863172,3452870,6905799,3121095,4718541,1294787,1170372,760772,4564933]
private def b37719 := child b37718 8191 13
private def cb37719 := childVector b37719 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,299630540,292159435,320690627,438239178,240517953,108703809,67100615,37744067]
private def b37720 := child b37719 524287 19
private def cb37720 := childVector b37720 [219260869,1207959509,662962124,299630540,292159435,320690627,2319015879,438239178,240517953,1767683266,1597834691,2336990529,1073739717,201326145,2415914435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37720 : Safe b37720 := verifySplit b37720 (verifyGroup cb37720 0 15 96 4963328581386505357681976306908997803465269458326394866729754648790168890184350991755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37719 : Safe b37719 := verifySplit b37719 (join (singleton hb37720) (verifyGroup cb37719 1 14 86 8426835663961533511162798874878521541227667391147674124295894172555))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb37718 : Safe b37718 := verifySplit b37718 (join (singleton hb37719) (join (verifyGroup cb37718 1 7 12 98319) (verifyGroup cb37718 8 2 91 2346494327621902212629802349316058685450440731936431573797395366871)))
private def b38006 := child b0 1487 4
private def cb38006 := childVector b38006 [524237,393163,215746,863172,97474]
private def b38023 := child b38006 1523 2
private def cb38023 := childVector b38023 [524237,863172,3452870,584769,2339267]
private def b38024 := child b38023 8191 13
private def cb38024 := childVector b38024 [8388561,33554387,3452870,6905799,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38024 : Safe b38024 := verifySplit b38024 (join (verifyGroup cb38024 0 3 63 206512578766588330486981603441432394263453500241) (verifyGroup cb38024 3 3 56 622816782152398343773034136234739364244165336836973391))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38023 : Safe b38023 := verifySplit b38023 (join (singleton hb38024) (verifyGroup cb38023 1 4 7 50980))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38006 : Safe b38006 := verifySplit b38006 (join (verifyGroup cb38006 0 4 16 1679936922637) (singleton hb38023))
private def b38151 := child b0 1151 7
private def cb38151 := childVector b38151 [524237,253895,503873,393163,215746,863172,761799,294594]
private def b38156 := child b38151 3967 7
private def cb38156 := childVector b38156 [524237,393163,863172,294594,507713,1523265]
private def b38166 := child b38156 6143 11
private def cb38166 := childVector b38166 [524237,507713,1572546]
private def b38167 := child b38166 8191 13
private def cb38167 := childVector b38167 [8388561,8124357,1572546,1048385]
private def b38170 := child b38167 24571 2
private def cb38170 := childVector b38170 [8388561,33554387,36543428,37421250,8124357,16775109]
private def b38198 := child b38170 126943 5
private def cb38198 := childVector b38198 [8388561,33554387,36543428,37421250,16775109,50321349]
private def b38199 := child b38198 131071 17
private def cb38199 := childVector b38199 [33554387,36543428,75431882,37421250,16775109,67100615,50321349]
private def b38277 := child b38199 262111 5
private def cb38277 := childVector b38277 [33554387,36543428,75431882,37421250,50321349,268433349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38277 : Safe b38277 := verifySplit b38277 (join (verifyGroup cb38277 0 4 93 13546814490711350235785470520532554182581591447619596320714753105702871727929926355) (verifyGroup cb38277 4 3 93 219774115821619176408493747563979565829150332544399116995200512628607635704597759754697))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38199 : Safe b38199 := verifySplit b38199 (join (verifyGroup cb38199 0 4 77 14126993175374010074097325252910148207717606567191436092369) (join (singleton hb38277) (verifyGroup cb38199 5 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38198 : Safe b38198 := verifySplit b38198 (join (singleton hb38199) (verifyGroup cb38198 1 5 21 15974536))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38170 : Safe b38170 := verifySplit b38170 (join (verifyGroup cb38170 0 4 27 207315018257) (join (singleton hb38198) (verifyGroup cb38170 5 1 1 3)))
private def b38488 := child b38167 16381 1
private def cb38488 := childVector b38488 [33554387,36543428,75431882,37421250,129990601,100646856,199721154]
private def b38489 := child b38488 524287 19
private def cb38489 := childVector b38489 [75431882,129990601,1031800773,100646856,199721154,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38489 : Safe b38489 := verifySplit b38489 (join (verifyGroup cb38489 0 5 49 38180781663846422048167956472160648729553) (verifyGroup cb38489 5 2 54 5243331268793332101617277248130313764344338693997017))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38488 : Safe b38488 := verifySplit b38488 (join (singleton hb38489) (verifyGroup cb38488 1 6 34 18682623208031745523158219963104461387))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38167 : Safe b38167 := verifySplit b38167 (join (verifyGroup cb38167 0 2 2 0) (join (singleton hb38170) (singleton hb38488)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38166 : Safe b38166 := verifySplit b38166 (join (singleton hb38167) (verifyGroup cb38166 1 2 41 73521401939753870010954804168894347))
private def b38669 := child b38156 4603 2
private def cb38669 := childVector b38669 [524237,863172,3452870,3121095,507713,1523265,1767489]
private def b38670 := child b38669 8191 13
private def cb38670 := childVector b38670 [8388561,33554387,36543428,50331602,6905799,55246794,12484553,49938379,54815171,8124357,28280773,16775109,67100615,12581315]
private def b38671 := child b38670 131071 17
private def cb38671 := childVector b38671 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,129990601,193462593,452493257,67100615,268433349]
private def b38672 := child b38671 524287 19
private def cb38672 := childVector b38672 [3196059601,3508174793,7016349642,33277607889,6848882629,5297942470,42052418754,3619946444,7239892941,3973456836,28733325256,4294934473,25769607114,37715109570]
private def b38724 := child b38672 67108351 9
private def cb38724 := childVector b38724 [56572772308,51136954325,7016349642,56130797517,33277607889,6848882629,54363006273,42052418754,7239892941,28733325256,103066632144,37715109570,51539509193,51136856770,34359475651,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38724 : Safe b38724 := verifySplit b38724 (join (verifyGroup cb38724 0 8 85 740124432644016828427430326065877403145722250683151363314347776572) (verifyGroup cb38724 8 8 68 55179943380547794056392037423586294841838890926763855123))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38672 : Safe b38672 := verifySplit b38672 (join (verifyGroup cb38672 0 11 51 1466043505817983247743876892133011) (join (singleton hb38724) (verifyGroup cb38672 12 2 2 0)))
private def b38948 := child b38671 1048447 7
private def cb38948 := childVector b38948 [219260869,129990601,1031800773,193462593,452493257,268433349,134201153,402603585]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38948 : Safe b38948 := verifySplit b38948 (join (verifyGroup cb38948 0 6 93 24304512249771936738224636432118160640065647699006818373298719380014510) (verifyGroup cb38948 6 2 54 12604994858269451621655467094482673887117785))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38671 : Safe b38671 := verifySplit b38671 (join (singleton hb38672) (join (verifyGroup cb38671 1 9 68 176837991521719841756802589420541312249689005718564669285263) (join (singleton hb38948) (verifyGroup cb38671 11 1 1 0))))
private def b39228 := child b38670 262111 5
private def cb39228 := childVector b39228 [33554387,36543428,50331602,55246794,49938379,54815171,129990601,28280773,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb39228 : Safe b39228 := verifySplit b39228 (join (verifyGroup cb39228 0 8 72 179293177015235556880192181946795737439553886757229664703449) (verifyGroup cb39228 8 1 89 999938156163921491271446778446657850403418175549963598213191369155475159))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38670 : Safe b38670 := verifySplit b38670 (join (singleton hb38671) (join (verifyGroup cb38670 1 8 74 1776295719544803045813358077863428347578372618829338723157) (join (verifyGroup cb38670 9 2 57 405248240602652839174373304879229576252826067) (join (singleton hb39228) (verifyGroup cb38670 12 2 20 256221600043067030)))))
private def b39413 := child b38669 7933 1
private def cb39413 := childVector b39413 [33554387,36543428,50331602,55246794,12484553,49938379,54815171,28280773,64987079,12185027,48740293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb39413 : Safe b39413 := verifySplit b39413 (join (verifyGroup cb39413 0 7 66 1445458076239999673384732132211566122648137354795341982347588697) (verifyGroup cb39413 7 4 35 53586811260939685674094391051384828619))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38669 : Safe b38669 := verifySplit b38669 (join (singleton hb38670) (join (verifyGroup cb38669 1 3 3 3) (join (singleton hb39413) (verifyGroup cb38669 5 2 2 0))))
private def b39517 := child b38156 7933 1
private def cb39517 := childVector b39517 [524237,863172,3452870,3121095]
private def b39518 := child b39517 8191 13
private def cb39518 := childVector b39518 [8388561,863172,3452870,6905799,3121095,4061635,1048385]
private def b39520 := child b39518 13487 4
private def cb39520 := childVector b39520 [8388561,33554387,4061635,16775109]
private def b39526 := child b39520 63463 3
private def cb39526 := childVector b39526 [8388561,33554387,75431882,37421250,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb39526 : Safe b39526 := verifySplit b39526 (join (verifyGroup cb39526 0 3 96 365097170127460377159278780921672332786718377422068642225208947857805364964314895313) (verifyGroup cb39526 3 3 21 7072902971917722))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb39520 : Safe b39520 := verifySplit b39520 (join (verifyGroup cb39520 0 2 5 779) (join (singleton hb39526) (verifyGroup cb39520 3 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb39518 : Safe b39518 := verifySplit b39518 (join (verifyGroup cb39518 0 1 1 0) (join (singleton hb39520) (verifyGroup cb39518 2 5 96 24064791556482368202291358903570034637865568029987501929993445484616)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb39517 : Safe b39517 := verifySplit b39517 (join (singleton hb39518) (verifyGroup cb39517 1 3 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38156 : Safe b38156 := verifySplit b38156 (join (verifyGroup cb38156 0 1 9 360655) (join (singleton hb38166) (join (verifyGroup cb38156 2 1 1 0) (join (singleton hb38669) (join (singleton hb39517) (verifyGroup cb38156 5 1 1 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb38151 : Safe b38151 := verifySplit b38151 (join (verifyGroup cb38151 0 1 4 11) (join (singleton hb38156) (join (verifyGroup cb38151 2 5 31 22371026521516940837140136521) (verifyGroup cb38151 7 1 95 127234882915090941021202422842929852918288813520777290538218656279274005715))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev hb0 : Safe b0 := verifySplit b0 (join (verifyGroup cb0 0 1 1 0) (join (singleton hb2) (join (singleton hb26610) (join (verifyGroup cb0 3 4 23 13506365621647) (join (singleton hb32337) (join (singleton hb35478) (join (singleton hb37718) (join (singleton hb38006) (join (singleton hb38151) (verifyGroup cb0 12 5 32 12194481028576848394946206))))))))))
theorem with281_initial_absent : ¬ Counterexample b0 := hb0
end FleetCertificate.ForestChunks

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  apply FleetInitialSupport.solution_of_root_exclusions
  · change ¬ FleetCertificate.Counterexample FleetCertificate.no383Initial
    exact FleetCertificate.ForestChunks.no383_initial_absent
  · change ¬ FleetCertificate.Counterexample FleetCertificate.with281Initial
    exact FleetCertificate.ForestChunks.with281_initial_absent
