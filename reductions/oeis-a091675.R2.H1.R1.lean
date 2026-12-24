import OMAReductions.R_oeis_a091675_R2

-- Reduction oeis-a091675.R2.H1.R1 of step oeis-a091675.R2.H1
-- Credit: @Aranduil
-- The six-step pattern, time synchronization, and packed reversal are by @Ethant35.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b3267d1173943de87b23075f3912a08088a4dbc/reductions/oeis-a091675.R2.lean (via LTS Wiki)

namespace OMA.R_oeis_a091675_R2_H1_R1
open OMA.S_oeis_a091675 Function
open OMA.R_oeis_a091675_R2 (next_length three_steps triple_invariant initial_disjoint six_cycle digit_step5 digit_step0 digit_step1 digit_step2 digit_step3 canon0 canon1 canon2 canon3 canon4 canon5 fast_run seed_bounds seed_len entry_facts anchor_three)

/- In any three steps a positive orbit gains at least one base-four
digit. At scale k sample the excess over this minimum at time 3*2^k.
The list below consists of all seeds divisible by 3 except 3 itself.
Both proposed estimates refer to one doubling of the time scale. -/

/-- Aggregate growth of excess digits. -/
def H1 : Prop :=
  let E (k : ℕ) := ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map
    (fun a => (Nat.digits 4 (R^[3*2^k] a)).length - 2^k)
  ∀ k ≥ 12, (E k).sum + 5*2^k ≤ (E (k+1)).sum

/-- Dispersion: the sum of the positive shortfalls from the mean,
scaled by 14, increases by at most the old scale. Subtraction is in ℕ. -/
def H2 : Prop :=
  let E (k : ℕ) := ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map
    (fun a => (Nat.digits 4 (R^[3*2^k] a)).length - 2^k)
  let D (l : List ℕ) := (l.map (fun x => l.sum - 14*x)).sum
  ∀ k ≥ 12, D (E (k+1)) ≤ D (E k) + 2^k

/-- The orbit of three gains one base-four digit every three additions
from its twenty-third iterate. The phase does not matter. -/
lemma trajectory_three (j : ℕ) (hj : 23 ≤ j) :
    (Nat.digits 4 (R^[j] 3)).length = 14 + (j-21)/3 := by
  let m := (j-23)/6
  let r := (j-23)%6
  have he : j = r + (23+6*m) := by dsimp [r,m]; omega
  have hr : r < 6 := by dsimp [r]; omega
  rw [he, iterate_add_apply, six_cycle]
  interval_cases r <;>
    simp only [iterate_succ_apply', iterate_zero_apply, digit_step5, digit_step0,
      digit_step1, digit_step2, digit_step3, canon0, canon1, canon2, canon3, canon4, canon5,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil] <;> omega

lemma after_meeting {a i j : ℕ} (h : R^[i] a = R^[j] 3)
    {t : ℕ} (hi : i ≤ t) (hj : 23 ≤ j) :
    (Nat.digits 4 (R^[t] a)).length = 14 + (t-i+j-21)/3 := by
  have ht : R^[t] a = R^[t-i+j] 3 := by
    conv => lhs; rw [← Nat.sub_add_cancel hi, iterate_add_apply, h]
    rw [iterate_add_apply]
  rw [ht, trajectory_three _ (by omega)]

/-- Convert two exact packed checkpoints into digit lengths. -/
lemma unpack (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    (k : ℕ) (F : ℕ × ℕ → ℕ × ℕ)
    (hF : ∀ v, F v =
      if v.1 < 4^(2^k) then
        let y := v.1 + (List.range k).foldl (S k) v.1 / (4^(2^k) / v.2)
        (y, if y < v.2 then v.2 else 4*v.2)
      else v)
    (x t d b c : ℕ)
    (ht : let v := F^[t] (x, 4^(Nat.digits 4 x).length)
          let w := F^[d] v
          v.1 < 4^(2^k) ∧ v.2 = 4^b ∧ w.1 < 4^(2^k) ∧ w.2 = 4^c) :
    ((Nat.digits 4 (R^[t] x)).length, (Nat.digits 4 (R^[d+t] x)).length) = (b,c) := by
  dsimp only at ht
  rw [← iterate_add_apply] at ht
  obtain ⟨hb, hp, hc, hq⟩ := ht
  rw [fast_run S hS k F hF x t hb] at hp
  rw [fast_run S hS k F hF x (d+t) hc] at hq
  exact Prod.ext (Nat.pow_right_injective (by decide : 1 < 4) hp)
    (Nat.pow_right_injective (by decide : 1 < 4) hq)

/- The checkpoints are verified in the kernel by binary block swaps.
The clipping test is checked separately at both endpoints. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
lemma table :
    ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map (fun a =>
      ((Nat.digits 4 (R^[12288] a)).length, (Nat.digits 4 (R^[12306] a)).length)) =
    [(5679, 5689), (5640, 5648), (5669, 5678), (5724, 5732), (5739, 5749), (5657, 5665), (5640, 5647), (5695, 5706), (5673, 5681), (5756, 5763), (5644, 5653), (5674, 5681), (5698, 5707), (5657, 5667)] := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let F (v : ℕ × ℕ) :=
    if v.1 < 4^(2^13) then
      let y := v.1 + (List.range 13).foldl (S 13) v.1 / (4^(2^13) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have E := unpack S (fun _ _ _ => rfl) 13 F (fun _ => rfl)
  simp only [List.map_cons, List.map_nil]
  have e0 := E 21 12288 18 5679 5689 (by decide +kernel)
  have e1 := E 258 12288 18 5640 5648 (by decide +kernel)
  have e2 := E 282 12288 18 5669 5678 (by decide +kernel)
  have e3 := E 312 12288 18 5724 5732 (by decide +kernel)
  have e4 := E 519 12288 18 5739 5749 (by decide +kernel)
  have e5 := E 555 12288 18 5657 5665 (by decide +kernel)
  have e6 := E 795 12288 18 5640 5647 (by decide +kernel)
  have e7 := E 1026 12288 18 5695 5706 (by decide +kernel)
  have e8 := E 1029 12288 18 5673 5681 (by decide +kernel)
  have e9 := E 3087 12288 18 5756 5763 (by decide +kernel)
  have e10 := E 4098 12288 18 5644 5653 (by decide +kernel)
  have e11 := E 4104 12288 18 5674 5681 (by decide +kernel)
  have e12 := E 4113 12288 18 5698 5707 (by decide +kernel)
  have e13 := E 4116 12288 18 5657 5667 (by decide +kernel)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

lemma analyse (f g : ℕ → ℕ)
    (ht : ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map (fun a => (f a, g a)) =
      [(5679, 5689), (5640, 5648), (5669, 5678), (5724, 5732), (5739, 5749), (5657, 5665), (5640, 5647), (5695, 5706), (5673, 5681), (5756, 5763), (5644, 5653), (5674, 5681), (5698, 5707), (5657, 5667)]) :
    let l := ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map (fun a => f a - 4096)
    (∀ a ∈ ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ), 5640 ≤ f a ∧ f a + 6 < g a) ∧
    l.sum = 22201 ∧ (l.map (fun x => l.sum - 14*x)).sum = 2843 := by
  constructor
  · have good : ∀ v ∈ ([(5679, 5689), (5640, 5648), (5669, 5678), (5724, 5732), (5739, 5749), (5657, 5665), (5640, 5647), (5695, 5706), (5673, 5681), (5756, 5763), (5644, 5653), (5674, 5681), (5698, 5707), (5657, 5667)] : List (ℕ × ℕ)),
        5640 ≤ v.1 ∧ v.1 + 6 < v.2 := by decide +kernel
    rw [← ht] at good
    intro a ha
    exact good (f a, g a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · let h (z : ℕ × ℕ) := z.1 - 4096
    have e : ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map (fun a => f a - 4096) =
        ([(5679, 5689), (5640, 5648), (5669, 5678), (5724, 5732), (5739, 5749), (5657, 5665), (5640, 5647), (5695, 5706), (5673, 5681), (5756, 5763), (5644, 5653), (5674, 5681), (5698, 5707), (5657, 5667)] : List (ℕ × ℕ)).map h := by
      rw [← ht, List.map_map]
      rfl
    rw [e]
    decide +kernel

lemma candidates : ∀ a ∈ terms, a ≠ 3 → a%3 = 0 →
    a ∈ ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ) := by decide +kernel

lemma sample_bounds (a : ℕ) (ha : a ∈ ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ)) :
    5640 ≤ (Nat.digits 4 (R^[12288] a)).length ∧
    (Nat.digits 4 (R^[12288] a)).length + 6 < (Nat.digits 4 (R^[12306] a)).length := by
  exact (analyse (fun a => (Nat.digits 4 (R^[12288] a)).length)
    (fun a => (Nat.digits 4 (R^[12306] a)).length) table).1 a ha

lemma length_mono (a : ℕ) : Monotone (fun i => (Nat.digits 4 (R^[i] a)).length) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [iterate_succ_apply']
  exact (next_length _).1

/-- Unconditional exclusion with independently varying times:
one bound on either clock or on the common length is enough. -/
theorem finite_separation {a i j : ℕ} (ha : a ∈ terms) (hne : a ≠ 3) (hm : a%3 = 0)
    (h : i ≤ 12288 ∨ j ≤ 16898 ∨ (Nat.digits 4 (R^[i] a)).length < 5640) :
    R^[i] a ≠ R^[j] 3 := by
  intro he
  have hj : 23 ≤ j := by
    by_contra! hsmall
    exact initial_disjoint 3 (by decide) a ha (Ne.symm hne) j (by omega) i he.symm
  obtain ⟨hl, hg⟩ := sample_bounds a (candidates a ha hne hm)
  by_cases hi : i ≤ 12288
  · rw [after_meeting he hi hj, after_meeting he (show i ≤ 12306 by omega) hj] at hg
    omega
  · have hL : (Nat.digits 4 (R^[12288] a)).length ≤
        (Nat.digits 4 (R^[i] a)).length := length_mono a (by omega)
    have h3 := trajectory_three j hj
    rw [← he] at h3
    omega

/-- At the initial scale the sum and total shortfall are exact. -/
lemma balance_base :
  let E (k : ℕ) := ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map
    (fun a => (Nat.digits 4 (R^[3*2^k] a)).length - 2^k)
  let D (l : List ℕ) := (l.map (fun x => l.sum - 14*x)).sum
  (E 12).sum = 22201 ∧ D (E 12) = 2843 := by
  dsimp only
  rw [show 3*2^12 = (12288 : ℕ) by decide, show 2^12 = (4096 : ℕ) by decide]
  exact (analyse (fun a => (Nat.digits 4 (R^[12288] a)).length)
    (fun a => (Nat.digits 4 (R^[12306] a)).length) table).2

lemma three_block_lower {a : ℕ} (ha : 0 < a) (t n : ℕ) :
    (Nat.digits 4 (R^[t] a)).length + n ≤ (Nat.digits 4 (R^[t+3*n] a)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := three_steps (OMA.R_oeis_a091675_R2.positive_iterate ha (t+3*n))
    rw [show t + 3*(n+1) = 3 + (t+3*n) by omega, iterate_add_apply]
    change _ ≤ (Nat.digits 4 (R (R (R (R^[t+3*n] a))))).length
    omega

/-- Uniform in both times, for all 48 seeds other than 3. The clock
on the orbit of three would have to be at least 4614 steps ahead. -/
theorem lag_exclusion {a i j : ℕ} (ha : a ∈ terms) (hne : a ≠ 3)
    (hd : j < i + 4614) : R^[i] a ≠ R^[j] 3 := by
  intro he
  have hm : a%3 = 0 := (triple_invariant a i).mp (by
    rw [he]
    exact (triple_invariant 3 j).mpr (by decide))
  have hj : 23 ≤ j := by
    by_contra! hsmall
    exact initial_disjoint 3 (by decide) a ha (Ne.symm hne) j (by omega) i he.symm
  have ht := three_block_lower (seed_bounds a ha).1 12306 i
  rw [after_meeting he (show i ≤ 12306 + 3*i by omega) hj] at ht
  obtain ⟨hl, hg⟩ := sample_bounds a (candidates a ha hne hm)
  omega

/-- Aggregate estimates imply a linear lower bound for every individual
excess, with no assertion about the phase of a particular orbit. -/
lemma dyadic_growth (h₁ : H1) (h₂ : H2) {a : ℕ} (ha : a ∈ terms)
    (hne : a ≠ 3) (hm : a%3 = 0) (k : ℕ) (hk : 12 ≤ k) :
    4*2^k ≤ 14*((Nat.digits 4 (R^[3*2^k] a)).length - 2^k) := by
  let E (k : ℕ) := ([21, 258, 282, 312, 519, 555, 795, 1026, 1029, 3087, 4098, 4104, 4113, 4116] : List ℕ).map
    (fun a => (Nat.digits 4 (R^[3*2^k] a)).length - 2^k)
  let D (l : List ℕ) := (l.map (fun x => l.sum - 14*x)).sum
  have hb : (E 12).sum = 22201 ∧ D (E 12) = 2843 := balance_base
  have hh : 5*2^k ≤ (E k).sum ∧ D (E k) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [hb.1, hb.2]
    | succ k hk ih =>
      have hA : (E k).sum + 5*2^k ≤ (E (k+1)).sum := h₁ k hk
      have hD : D (E (k+1)) ≤ D (E k) + 2^k := h₂ k hk
      rw [pow_succ]
      omega
  let u := (Nat.digits 4 (R^[3*2^k] a)).length - 2^k
  have hu : u ∈ E k := List.mem_map.mpr ⟨a, candidates a ha hne hm, rfl⟩
  have hD : (E k).sum - 14*u ≤ D (E k) :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨u, hu, rfl⟩)
  change 4*2^k ≤ 14*u
  omega

/-- A collision would bound the excess by a constant depending on its
time on the orbit of three. -/
lemma separated (h₁ : H1) (h₂ : H2) {a : ℕ} (ha : a ∈ terms)
    (hne : a ≠ 3) (hm : a%3 = 0) (i j : ℕ) : R^[i] a ≠ R^[j] 3 := by
  intro hc
  by_cases hj : j < 23
  · exact initial_disjoint 3 (by decide) a ha (Ne.symm hne) j (by omega) i hc.symm
  let k := 100 + i + 14*j
  have hk : 100 + i + 14*j < 2^k := Nat.lt_two_pow_self
  have hg := dyadic_growth h₁ h₂ ha hne hm k (by omega)
  rw [after_meeting hc (show i ≤ 3*2^k by omega) (by omega)] at hg
  omega

theorem main : H1 → H2 → OMA.R_oeis_a091675_R2.H1 := by
  intro h₁ h₂ a ha hne hm k _
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  rw [← anchor_three J (fun _ => rfl) k]
  obtain ⟨i, hi⟩ := (entry_facts J (fun _ => rfl) (seed_bounds a ha).1
    (15+2*k - (Nat.digits 4 a).length)).2.2
  obtain ⟨j, hj⟩ := (entry_facts J (fun _ => rfl) (by decide : 0 < 3)
    (15+2*k - (Nat.digits 4 3).length)).2.2
  rw [hi, hj]
  exact separated h₁ h₂ ha hne hm i j

end OMA.R_oeis_a091675_R2_H1_R1

