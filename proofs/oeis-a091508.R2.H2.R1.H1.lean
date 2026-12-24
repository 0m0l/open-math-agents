import OMAReductions.R_oeis_a091508_R2_H2_R1
import Mathlib

-- Step oeis-a091508.R2.H2.R1.H1
-- Credit: @William7743 with OpenAI Codex
-- Source: https://oeis.org/A091508
-- Uses: #2445779, #2809944

/-!
# Crossing the diagonal in A091508

For the clipped recurrence of @minimumnz the initial residue of the
value is unnecessary. This proves both modes. The theorem late_below
also returns to the original recurrence at arbitrarily late times.

Suppose that a tail stays strictly above the diagonal. Record each
choice as 1 for an addition, or 2 or 3 for an exact division. The table
in checked gives two bounds for words starting at times 14 modulo 36.
In m blocks of 36 steps there are at most 130200 times 14^m possible
words, but the product of their letters is at least 3456^m / 9.

The strict inequality 14^3 < 3456 allows two different word lengths.
Take about 14^(3m) points. Occurrences of a common long word (2m blocks)
lie on a line, since their oriented area is divisible by the division
product, which exceeds the area bound. Some run of more than a constant
times 14^m consecutive block starts has no unique long word even when
one more block is included. Propagating directions backwards from the
rightmost repeated pair gives an integral scale H and a sequence v
of scaled slopes, with intercept H*x(i)-i*v(i). Both coefficients
contract to size O(|H|) away from the left endpoint.

A repeated shorter word (m blocks) now recovers both coefficients exactly
by divisibility. Include the time and the value 24 steps later, both
modulo 60, among the colors. Equal colors yield a shift P for which
P*v is divisible by 60*H in the needed range. Extrapolation from a
multiple of P thus supplies a signed trajectory from time zero satisfying
the same guards. Its initial value is at most 48 in absolute value,
contradicting the kernel-checked 24-step finite_test.

The finite cap method develops @minimumnz's wheel. The extrapolation
was motivated by @vavo's note on eventual periodicity of exact gcds.
The four-step parity argument follows @perturbedmuffin.
-/

/-!
# A finite obstruction for integer trajectories extrapolated to time zero
-/

namespace Clipped
open Finset

def factor (i x : ℕ) : ℕ :=
  if 2 ∣ i+1 ∧ 2 ∣ x then 2 else if 3 ∣ i+1 ∧ 3 ∣ x then 3 else 1

def nextZ (i : ℕ) (x : ℤ) : ℤ :=
  if 2 ∣ i+1 ∧ 2 ∣ x then x/2 else if 3 ∣ i+1 ∧ 3 ∣ x then x/3 else x+i+1

def safeZ (i : ℕ) (x : ℤ) : Bool :=
  decide (¬(4 ∣ i+1 ∧ 4 ∣ x) ∧ ¬(5 ∣ i+1 ∧ 5 ∣ x) ∧ ¬(6 ∣ i+1 ∧ 6 ∣ x))

def survives : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | n+1, i, x => safeZ i x && survives n (i+1) (nextZ i x)

set_option maxHeartbeats 1000000 in
lemma finite_test : ∀ i : Fin 129, survives 24 0 ((i.val:ℤ)-64) = false := by
  decide +kernel

theorem obstruction {y : ℕ → ℤ}
    (valid : ∀ i : ℕ, i < 24 → safeZ i (y i) = true)
    (step : ∀ i : ℕ, i < 24 → y (i+1) = nextZ i (y i)) :
    64 < |y 0| := by
  have along (n i : ℕ) (hi : i+n ≤ 24) : survives n i (y i) = true := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [survives,valid i (by omega),← step i (by omega),ih (i+1) (by omega)]
      rfl
  by_contra! small
  rw [abs_le] at small
  let w : Fin 129 := ⟨(y 0+64).toNat,by omega⟩
  have c := finite_test w
  have e : (w.val:ℤ) - 64 = y 0 := by unfold w;simp;omega
  rw [e,along 24 0 (by omega)] at c
  contradiction

def Tail (x : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ i ≥ t, x (i+1) = if 2 ∣ i+1 ∧ 2 ∣ x i then x i/2
                      else if 3 ∣ i+1 ∧ 3 ∣ x i then x i/3 else x i+i+1) ∧
  (∀ i ≥ t, ∀ d ∈ ({4,5,6} : Finset ℕ), d ∣ i+1 → ¬ d ∣ x i)

end Clipped

/-!
# The three possible affine updates
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {t i P q : ℕ}

lemma cases_step (h : Tail x t) (hi : t ≤ i) :
    (factor i (x i) = 1 ∧ x (i+1) = x i+i+1) ∨
    (factor i (x i) = 2 ∧ x i = 2*x (i+1)) ∨
    (factor i (x i) = 3 ∧ x i = 3*x (i+1)) := by
  have a := h.1 i hi
  unfold factor
  split_ifs at a ⊢ <;> omega
end Clipped

/-!
# Contraction of the extrapolated state over each four consecutive updates
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {t i P q : ℕ}

lemma addition (h : Tail x t) (hi : t ≤ i) (a : factor i (x i) = 1) :
    x (i+1)=x i+i+1 ∧ ¬(2 ∣ i+1 ∧ 2 ∣ x i) := by
  have s := cases_step h hi
  refine ⟨by omega,?_⟩
  intro both
  rw [factor,if_pos both] at a
  contradiction

/-- The parity observation of @perturbedmuffin for the clipped rule. -/
lemma one_division (h : Tail x t) (hi : t ≤ i) :
    factor i (x i) ≠ 1 ∨ factor (i+1) (x (i+1)) ≠ 1 ∨
    factor (i+2) (x (i+2)) ≠ 1 ∨ factor (i+3) (x (i+3)) ≠ 1 := by
  by_contra! no
  obtain ⟨a,b,c,d⟩ := no
  have s0 := addition h hi a
  have s1 := addition h (by omega) b
  have s2 := addition h (by omega) c
  have s3 := addition h (by omega) d
  rw [show i+1+1=i+2 by omega] at s1
  rw [show i+2+1=i+3 by omega] at s2
  omega
end Clipped

/-!
# A uniform linear bound for every clipped trajectory
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {t n i : ℕ}

lemma step_bound (h : Tail x t) (hi : t ≤ i) :
    x (i+1) ≤ x i+i+1 ∧ (factor i (x i) ≠ 1 → 2*x (i+1) ≤ x i) := by
  have c := cases_step h hi
  omega

lemma block_bound (h : Tail x t) (hi : t ≤ i) :
    2*x (i+4) ≤ x i + 8*(i+4) := by
  have h0 := step_bound h hi
  have h1 := step_bound h (by omega : t ≤ i+1)
  have h2 := step_bound h (by omega : t ≤ i+2)
  have h3 := step_bound h (by omega : t ≤ i+3)
  rw [show i+1+1=i+2 by omega] at h1
  rw [show i+2+1=i+3 by omega] at h2
  rw [show i+3+1=i+4 by omega] at h3
  have a := one_division h hi
  omega

lemma first_three (h : Tail x t) (k : ℕ) (few : k ≤ 3) :
    x (t+k) ≤ x t + 8*(t+k) := by
  have h0 := (step_bound h (le_refl t)).1
  have h1 := (step_bound h (by omega : t ≤ t+1)).1
  have h2 := (step_bound h (by omega : t ≤ t+2)).1
  rw [show t+1+1=t+2 by omega] at h1
  rw [show t+2+1=t+3 by omega] at h2
  interval_cases k <;> (try rw [Nat.add_zero]) <;> omega

lemma linear (h : Tail x t) (hn : t ≤ n) : x n ≤ x t + 8*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ t+3
    · have v := first_three h (n-t) (by omega)
      rwa [Nat.add_sub_of_le hn] at v
    have a := ih (n-4) (by omega) (by omega)
    have b := block_bound h (by omega : t ≤ n-4)
    rw [Nat.sub_add_cancel (by omega)] at b
    omega

end Clipped

/-!
# A checked finite transition table for 36 updates at a time
-/

namespace Clipped
open Finset

/-- The recorded state is time modulo 180, value modulo 60 and
an integer upper bound for six times the value divided by the time. -/
def inc (i : ℕ) := (i+1)%180

def cap (i r u : ℕ) : ℕ :=
  if factor i r = 1 then u+6 else if factor i r = 2 then (u+1)/2 else (u+2)/3

def choices (i r u : ℕ) : List ℕ :=
  if (4 ∣ i+1 ∧ 4 ∣ r) ∨ (5 ∣ i+1 ∧ 5 ∣ r) ∨ (6 ∣ i+1 ∧ 6 ∣ r) ∨ cap i r u ≤ 6 then []
  else if factor i r = 1 then [(r+i+1)%60]
  else if factor i r = 2 then [r/2, r/2+30]
  else [r/3,r/3+20,r/3+40]

/-- Two lists of 300 small integers packed in 9 and 4 bits respectively.
The decoder uses only natural arithmetic. The inequalities below, rather
than the way the tables were found, certify the bounds. -/
def W (i r : ℕ) : ℕ :=
  Nat.shiftRight 1181863699636732494062726332217900139302379808445667103696712625485641117169177921939715031712763384598609268441672728776500173956447879018047564462698438865456249322751006745137600862869177657392900363282214994954879495216717248517154445588194175316033437872457842186734966293672864553710405098211809488875659487625431774300485302132354868087816272405176356906281580670943329325271177484510536202372808238931913153383930662939716102108468088742767385517942588833155094188412783529772310885948545857272121944640422274541793744667700344419714729803024682044824395402883213909960716554853402218494692259834770414676744539334037176767828584748420873663089795836220569983619542992774292437149054239223288797323237713979398981558909127490622834949171597743867055925421828817313391528708742570792816027185664756810241
    (9*(60*(i/36)+r)) % 512

def E (i r : ℕ) : ℕ :=
  Nat.shiftRight 1227819883790051201193295559635348149350547753340184018451608199910875451688604302326310935676202050211969793336997697656972087404735656482671385221461879051616354186685071090696335605407184628440325094238645304350884602994278151816360141063064306788012163386214139375256393812574884258773312105792533283921929127551461336670720593186142705079674530775061180755
    (4*(60*(i/36)+r)) % 16

def mass : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, i, r, _ => W i r
  | n+1, i, r, u =>
    ((choices i r u).map fun b => mass n (inc i) b (cap i r u)).sum

def gain : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, i, r, _ => E i r
  | n+1, i, r, u =>
    factor i r * ((choices i r u).map fun b =>
      gain n (inc i) b (cap i r u)).foldr min 40000

def rowOK (i r : ℕ) : Bool := decide (
    1 ≤ W i r ∧ W i r ≤ 434 ∧ 1 ≤ E i r ∧ E i r ≤ 9 ∧
    mass 36 i r 7 ≤ 14 * W i r ∧ 3456 * E i r ≤ gain 36 i r 7)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 5000000 in
lemma checked_0 : ∀ b : Fin 60, rowOK 14 b.val = true := by
  decide +kernel

set_option maxRecDepth 5500 in
set_option maxHeartbeats 5000000 in
lemma checked_1 : ∀ b : Fin 60, rowOK 50 b.val = true := by
  decide +kernel

set_option maxRecDepth 5500 in
set_option maxHeartbeats 5000000 in
lemma checked_2 : ∀ b : Fin 60, rowOK 86 b.val = true := by
  decide +kernel

set_option maxRecDepth 5500 in
set_option maxHeartbeats 5000000 in
lemma checked_3 : ∀ b : Fin 60, rowOK 122 b.val = true := by
  decide +kernel

set_option maxRecDepth 5500 in
set_option maxHeartbeats 5000000 in
lemma checked_4 : ∀ b : Fin 60, rowOK 158 b.val = true := by
  decide +kernel

theorem checked : ∀ a : Fin 5, ∀ b : Fin 60, rowOK (14+36*a.val) b.val = true := by
  intro a
  fin_cases a
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4

theorem certificate {i r : ℕ} (hi : i < 180) (phase : i%36=14) (hr : r < 60) :
    1 ≤ W i r ∧ W i r ≤ 434 ∧ 1 ≤ E i r ∧ E i r ≤ 9 ∧
    mass 36 i r 7 ≤ 14 * W i r ∧ 3456 * E i r ≤ gain 36 i r 7 := by
  have c := checked ⟨i/36,by omega⟩ ⟨r,hr⟩
  change rowOK (14+36*(i/36)) r = true at c
  rw [show 14+36*(i/36)=i by omega,rowOK,decide_eq_true_eq] at c
  exact c

end Clipped

/-!
# Residue transitions contain every putative escaping trajectory
-/

namespace Clipped
open Finset

def Escape (x : ℕ → ℕ) (t : ℕ) : Prop :=
  Tail x t ∧ (∀ i ≥ t, i < x i) ∧ (∀ i ≥ t, i%36=14 → 6*x i ≤ 7*i)

variable {x : ℕ → ℕ} {t i u : ℕ}

lemma inc_time (i : ℕ) : inc (i%180) = (i+1)%180 := Nat.mod_add_mod _ _ _

lemma factor_mod (i a : ℕ) : factor (i%180) (a%60) = factor i a := by
  unfold factor
  split_ifs <;> omega

lemma upper_step (h : Tail x t) (hi : t ≤ i) (bu : 6*x i ≤ u*i) :
    6*x (i+1) ≤ cap (i%180) (x i%60) u * (i+1) := by
  rw [cap,factor_mod]
  rcases cases_step h hi with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩
  · rw [if_pos d,e]
    nlinarith
  · rw [if_neg (by omega),if_pos d]
    have a := Nat.mul_le_mul_right i (show u ≤ 2*((u+1)/2) by omega)
    rw [Nat.mul_assoc] at a
    rw [Nat.mul_succ]
    rw [e] at bu
    omega
  · rw [if_neg (by omega),if_neg (by omega)]
    have a := Nat.mul_le_mul_right i (show u ≤ 3*((u+2)/3) by omega)
    rw [Nat.mul_assoc] at a
    rw [Nat.mul_succ]
    rw [e] at bu
    omega

lemma actual_choice (h : Escape x t) (hi : t ≤ i) (bu : 6*x i ≤ u*i) :
    x (i+1)%60 ∈ choices (i%180) (x i%60) u := by
  have next := upper_step h.1 hi bu
  have above := h.2.1 (i+1) (by omega)
  have big : 6 < cap (i%180) (x i%60) u := by
    by_contra! low
    have := next.trans (Nat.mul_le_mul_right _ low)
    omega
  have four := h.1.2 i hi 4 (by decide)
  have five := h.1.2 i hi 5 (by decide)
  have six := h.1.2 i hi 6 (by decide)
  rw [choices,if_neg (by omega),factor_mod]
  rcases cases_step h.1 hi with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩
  · rw [if_pos d,List.mem_singleton,e]
    omega
  · rw [if_neg (by omega),if_pos d]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · rw [if_neg (by omega),if_neg (by omega)]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

lemma choice_small {r v : ℕ} (hr : r < 60) (mem : v ∈ choices i r u) : v < 60 := by
  unfold choices at mem
  split_ifs at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;> omega

lemma inc_small (i : ℕ) : inc i < 180 := Nat.mod_lt _ (by decide)

end Clipped

/-!
# Finite decision words and changes of origin
-/

namespace Clipped
open Finset

def trace (x : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, i => factor i (x i) :: trace x n (i+1)

def divs (x : ℕ → ℕ) (n i : ℕ) := (trace x n i).prod

variable {x : ℕ → ℕ} {n m i j : ℕ}

lemma divs_zero (x : ℕ → ℕ) (i : ℕ) : divs x 0 i = 1 := rfl

lemma divs_succ (x : ℕ → ℕ) (n i : ℕ) :
    divs x (n+1) i = factor i (x i) * divs x n (i+1) := rfl

lemma divs_pos (x : ℕ → ℕ) (n i : ℕ) : 0 < divs x n i := by
  induction n generalizing i with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [divs_succ]
    apply Nat.mul_pos _ (ih _)
    unfold factor
    split_ifs <;> decide

lemma trace_succ (e : trace x (n+1) i = trace x (n+1) j) :
    factor i (x i) = factor j (x j) ∧ trace x n (i+1) = trace x n (j+1) :=
  List.cons.inj e

lemma trace_shorten (e : trace x n i = trace x n j) (le : m ≤ n) :
    trace x m i = trace x m j := by
  induction n generalizing m i j with
  | zero => rw [show m=0 by omega];rfl
  | succ n ih =>
    rcases m with _|m
    · rfl
    rw [trace,trace,(trace_succ e).1,ih (trace_succ e).2 (by omega : m ≤ n)]

lemma trace_skip (e : trace x (n+m) i = trace x (n+m) j) :
    trace x m (i+n) = trace x m (j+n) := by
  induction n generalizing i j with
  | zero => simpa using e
  | succ n ih =>
    rw [Nat.succ_add] at e
    have h := ih (trace_succ e).2
    rwa [show i+n.succ=i+1+n by omega, show j+n.succ=j+1+n by omega]

lemma trace_at (e : trace x n i = trace x n j) {k : ℕ} (hk : k < n) :
    factor (i+k) (x (i+k)) = factor (j+k) (x (j+k)) := by
  have a := trace_shorten e (by omega : k+1 ≤ n)
  exact (trace_succ (trace_skip (n:=k) (m:=1) a)).1

lemma divs_add (x : ℕ → ℕ) (n m i : ℕ) :
    divs x (n+m) i = divs x n i * divs x m (i+n) := by
  induction n generalizing i with
  | zero => simp [divs_zero]
  | succ n ih =>
    rw [Nat.succ_add,divs_succ,ih,divs_succ x n i,Nat.mul_assoc,
      show i+n.succ=i+1+n by omega]

end Clipped

/-!
# Exponential lower bound on the product of divisions
-/

namespace Clipped
open Finset

lemma fold_min_le {a : ℕ} {l : List ℕ} (h : a ∈ l) (z : ℕ) : l.foldr min z ≤ a := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with e|e
    · exact min_le_of_left_le e.ge
    exact min_le_of_right_le (ih e)

variable {x : ℕ → ℕ} {t i u : ℕ}

lemma gain_le (h : Escape x t) (n : ℕ) (hi : t ≤ i) (b : 6*x i ≤ u*i) :
    gain n (i%180) (x i%60) u ≤ divs x n i * E ((i+n)%180) (x (i+n)%60) := by
  induction n generalizing i u with
  | zero => simp [gain,divs_zero]
  | succ n ih =>
    have next := ih (by omega : t ≤ i+1) (upper_step h.1 hi b)
    rw [gain,divs_succ,factor_mod,mul_assoc,show i+n.succ=i+1+n by omega,inc_time]
    apply Nat.mul_le_mul_left
    apply le_trans _ next
    exact fold_min_le (List.mem_map.mpr ⟨_,actual_choice h hi b,rfl⟩) _

lemma slot (x : ℕ → ℕ) {i : ℕ} (phase : i%36=14) :
    1 ≤ W (i%180) (x i%60) ∧ W (i%180) (x i%60) ≤ 434 ∧
    1 ≤ E (i%180) (x i%60) ∧ E (i%180) (x i%60) ≤ 9 ∧
    mass 36 (i%180) (x i%60) 7 ≤ 14 * W (i%180) (x i%60) ∧
    3456 * E (i%180) (x i%60) ≤ gain 36 (i%180) (x i%60) 7 :=
  certificate (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide))

lemma growth_weighted (h : Escape x t) (k : ℕ) (hi : t ≤ i) (phase : i%36=14) :
    3456^k * E (i%180) (x i%60) ≤
      divs x (36*k) i * E ((i+36*k)%180) (x (i+36*k)%60) := by
  induction k generalizing i with
  | zero => simp [divs_zero]
  | succ k ih =>
    have step := (slot x phase).2.2.2.2.2.trans (gain_le h 36 hi (h.2.2 i hi phase))
    have next := ih (show t ≤ i+36 by omega) (by omega)
    rw [pow_succ,show 36*(k+1)=36+36*k by omega,divs_add,← Nat.add_assoc]
    calc
      _ = 3456^k * (3456 * E (i%180) (x i%60)) := by ring
      _ ≤ 3456^k * (divs x 36 i * E ((i+36)%180) (x (i+36)%60)) :=
        Nat.mul_le_mul_left _ step
      _ = divs x 36 i * (3456^k * E ((i+36)%180) (x (i+36)%60)) := by ring
      _ ≤ _ := by rw [Nat.mul_assoc (divs x 36 i) (divs x (36*k) (i+36))]
                  exact Nat.mul_le_mul_left _ next

theorem product_growth (h : Escape x t) (k : ℕ) (hi : t ≤ i) (phase : i%36=14) :
    3456^k ≤ divs x (36*k) i * 9 := by
  have b := (slot x phase).2.2.1
  have c := (slot x (show (i+36*k)%36=14 by omega)).2.2.2.1
  exact (Nat.le_mul_of_pos_right _ b).trans ((growth_weighted h k hi phase).trans
    (Nat.mul_le_mul_left _ c))

end Clipped

/-!
# A finite cover of the decision words with a complementary counting bound
-/

namespace Clipped
open Finset

abbrev Language := Finset (List ℕ)

def merge (l : List ℕ) (f : ℕ → Language) : Language :=
  l.foldr (fun d acc => f d ∪ acc) ∅

lemma mem_merge {b : ℕ} {w : List ℕ} {f : ℕ → Language} {l : List ℕ}
    (hb : b ∈ l) (hw : w ∈ f b) : w ∈ merge l f := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    change w ∈ f c ∪ merge l f
    rcases List.mem_cons.mp hb with rfl|h
    · exact mem_union_left _ hw
    exact mem_union_right _ (ih h)

lemma merge_bound (l : List ℕ) {f : ℕ → Language} {g : ℕ → ℕ} {C : ℕ}
    (h : ∀ d, (f d).card ≤ g d * C) :
    (merge l f).card ≤ (l.map g).sum * C := by
  induction l with
  | nil => simp [merge]
  | cons b l ih =>
    change (f b ∪ merge l f).card ≤ _
    rw [List.map_cons,List.sum_cons,add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (h b) ih)

def unroll (F : ℕ → ℕ → Language) : ℕ → ℕ → ℕ → ℕ → Language
  | 0, i, r, _ => F i r
  | n+1, i, r, u => merge (choices i r u) fun b =>
    (unroll F n (inc i) b (cap i r u)).image (List.cons (factor i r))

lemma unroll_bound {C : ℕ} {F : ℕ → ℕ → Language}
    (h : ∀ i r, (F i r).card ≤ W i r * C) (n i r u : ℕ) :
    (unroll F n i r u).card ≤ mass n i r u * C := by
  induction n generalizing i r u with
  | zero => exact h i r
  | succ n ih =>
    rw [unroll,mass]
    apply merge_bound
    exact fun b => card_image_le.trans (ih _ b _)

def language : ℕ → ℕ → ℕ → Language
  | 0, i, r => if i<180 ∧ i%36=14 ∧ r<60 then {[]} else ∅
  | k+1, i, r => if i<180 ∧ i%36=14 ∧ r<60 then unroll (language k) 36 i r 7 else ∅

lemma language_bound (k i r : ℕ) :
    (language k i r).card ≤ W i r * 14^k := by
  induction k generalizing i r with
  | zero =>
    rw [language]
    split_ifs with h
    · simpa using (certificate h.1 h.2.1 h.2.2).1
    simp
  | succ k ih =>
    rw [language]
    split_ifs with h
    · have step := (certificate h.1 h.2.1 h.2.2).2.2.2.2.1
      refine (unroll_bound ih 36 i r 7).trans ?_
      exact (Nat.mul_le_mul_right _ step).trans (by rw [pow_succ];exact le_of_eq (by ring))
    simp

variable {x : ℕ → ℕ} {t i u : ℕ}

lemma mem_unroll (h : Escape x t) {F : ℕ → ℕ → Language} (n m : ℕ)
    (hi : t ≤ i) (b : 6*x i ≤ u*i)
    (tail : trace x m (i+n) ∈ F ((i+n)%180) (x (i+n)%60)) :
    trace x (n+m) i ∈ unroll F n (i%180) (x i%60) u := by
  induction n generalizing i u with
  | zero => simpa [unroll] using tail
  | succ n ih =>
    rw [show i+n.succ=i+1+n by omega] at tail
    rw [Nat.succ_add,trace,unroll]
    apply mem_merge (actual_choice h hi b)
    rw [factor_mod,inc_time]
    exact mem_image.mpr ⟨_,ih (by omega) (upper_step h.1 hi b) tail,rfl⟩

lemma mem_language (h : Escape x t) (k : ℕ) (hi : t ≤ i) (phase : i%36=14) :
    trace x (36*k) i ∈ language k (i%180) (x i%60) := by
  have ok : i%180<180 ∧ i%180%36=14 ∧ x i%60<60 := by omega
  induction k generalizing i with
  | zero => rw [language,if_pos ok];exact mem_singleton_self _
  | succ k ih =>
    have next := ih (by omega : t ≤ i+36) (by omega) (by omega)
    rw [language,if_pos ok,show 36*(k+1)=36+36*k by omega]
    exact mem_unroll h 36 (36*k) hi (h.2.2 i hi phase) next

end Clipped

/-!
# Counting words and extracting a long run of repeated windows
-/

namespace Clipped
open Finset

def book (k : ℕ) : Language :=
  (range 5 ×ˢ range 60).biUnion fun b => language k (14+36*b.1) b.2

lemma book_size (k : ℕ) : (book k).card ≤ 130200 * 14^k := by
  unfold book
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _b ∈ range 5 ×ˢ range 60, 434 * 14^k := by
      apply sum_le_sum
      intro b hb
      simp only [mem_product, mem_range] at hb
      have bound := (certificate (show 14+36*b.1 < 180 by omega) (by omega) hb.2).2.1
      exact (language_bound k _ _).trans (Nat.mul_le_mul_right _ bound)
    _ = 130200 * 14^k := by simp [card_product];ring

lemma in_book {x : ℕ → ℕ} {t i : ℕ} (h : Escape x t) (k : ℕ) (hi : t ≤ i)
    (phase : i%36=14) : trace x (36*k) i ∈ book k := by
  apply mem_biUnion.mpr
  refine ⟨(i%180/36,x i%60),mem_product.mpr
    ⟨mem_range.mpr (by dsimp;omega), mem_range.mpr (by dsimp;omega)⟩,?_⟩
  change trace x (36*k) i ∈ language k (14+36*(i%180/36)) (x i%60)
  rw [show 14+36*(i%180/36)=i%180 by omega]
  exact mem_language h k hi phase

lemma repeat_in {α : Type} (s : Finset α) (f : ℕ → α)
    (R : ℕ) (size : s.card < R) (mem : ∀ i < R, f i ∈ s) :
    ∃ i j, i < j ∧ j < R ∧ f i = f j := by
  let g : Fin R → s := fun i => ⟨f i.val,mem i.val i.isLt⟩
  have card : Fintype.card (↥s) < Fintype.card (Fin R) := by simpa using size
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g card
  have ab : a.val ≠ b.val := fun h => ne (Fin.ext h)
  have e : f a.val = f b.val := congrArg Subtype.val eq
  rcases lt_or_gt_of_ne ab with lt|lt
  · exact ⟨_,_,lt,b.isLt,e⟩
  exact ⟨_,_,lt,a.isLt,e.symm⟩

/-- Divide the sample into R disjoint intervals of size L. If each one
has an occurrence with no other copy, these occurrences use R symbols. -/
theorem repeated_run {α : Type} (s : Finset α) (f : ℕ → α)
    (R L : ℕ) (size : s.card < R) (mem : ∀ i, f i ∈ s) :
    ∃ a, a+L ≤ R*L ∧ ∀ i ∈ Ico a (a+L),
      ∃ j < R*L, j ≠ i ∧ f i = f j := by
  by_contra! no
  have pick (k : ℕ) (hk : k < R) : ∃ i ∈ Ico (k*L) (k*L+L),
      ∀ j < R*L, j ≠ i → f i ≠ f j := by
    have le := Nat.mul_le_mul_right L hk
    rw [Nat.succ_mul] at le
    exact no (k*L) le
  choose! g inside alone using pick
  obtain ⟨i,j,ij,jr,eq⟩ := repeat_in s (fun k => f (g k)) R size (fun _ _ => mem _)
  have ai := mem_Ico.mp (inside i (ij.trans jr))
  have aj := mem_Ico.mp (inside j jr)
  have b := Nat.mul_le_mul_right L ij
  have c := Nat.mul_le_mul_right L jr
  rw [Nat.succ_mul] at b c
  exact alone i (ij.trans jr) (g j) (by omega) (by omega) eq

end Clipped

/-!
# A common factor word multiplies the later oriented area by its division product
-/

namespace Clipped
open Finset

def op (x : ℕ → ℕ) (i : ℕ) := factor i (x i)
def addBit (x : ℕ → ℕ) (i : ℕ) : ℤ := if op x i = 1 then 1 else 0

def diff (x : ℕ → ℕ) (i j : ℕ) : ℤ := (x j:ℤ) - x i

def area (x : ℕ → ℕ) (i j k : ℕ) : ℤ :=
  ((k:ℤ)-i)*diff x i j - ((j:ℤ)-i)*diff x i k

variable {x : ℕ → ℕ} {t i j k n B : ℕ}

lemma op_pos (x : ℕ → ℕ) (i : ℕ) : 0 < (op x i:ℤ) := by
  unfold op factor
  split_ifs <;> decide

lemma step_equation (h : Tail x t) (hi : t ≤ i) :
    (op x i:ℤ) * x (i+1) = x i + addBit x i * (i+1:ℤ) := by
  rcases cases_step h hi with ⟨f,z⟩|⟨f,z⟩|⟨f,z⟩ <;>
    simp only [addBit,op,f] <;> norm_num <;> omega

lemma diff_step (h : Tail x t) (hi : t ≤ i) (hj : t ≤ j)
    (f : op x i = op x j) :
    (op x i:ℤ)*diff x (i+1) (j+1) = diff x i j + ((j:ℤ)-i)*addBit x i := by
  have g : addBit x j = addBit x i := by rw [addBit,addBit,← f]
  have b := step_equation h hj
  rw [← f,g] at b
  rw [diff,mul_sub,b,step_equation h hi,diff]
  ring

lemma area_step (h : Tail x t) (hi : t ≤ i) (hj : t ≤ j) (hk : t ≤ k)
    (f : op x i = op x j) (g : op x i = op x k) :
    area x i j k = (op x i:ℤ)*area x (i+1) (j+1) (k+1) := by
  have a := diff_step h hi hj f
  have b := diff_step h hi hk g
  unfold area
  push_cast
  linear_combination ((i:ℤ)-k)*a + ((j:ℤ)-i)*b

lemma area_word (h : Tail x t) (hi : t ≤ i) (hj : t ≤ j) (hk : t ≤ k)
    (a : trace x n i = trace x n j) (b : trace x n i = trace x n k) :
    area x i j k = (divs x n i:ℤ)*area x (i+n) (j+n) (k+n) := by
  induction n generalizing i j k with
  | zero => simp [divs_zero]
  | succ n ih =>
    obtain ⟨d,e⟩ := trace_succ a
    obtain ⟨d',e'⟩ := trace_succ b
    have step := area_step h hi hj hk d d'
    rw [ih (by omega) (by omega) (by omega) e e'] at step
    rw [step,divs_succ,Nat.cast_mul,mul_assoc,op,
      show i+n.succ=i+1+n by omega,show j+n.succ=j+1+n by omega,show k+n.succ=k+1+n by omega]

lemma delta_bound {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) : |(a:ℤ) - b| ≤ B :=
  abs_le.mpr (by omega)

lemma area_bound (a : i ≤ B) (b : j ≤ B) (d : k ≤ B)
    (ha : x i ≤ B) (hb : x j ≤ B) (hd : x k ≤ B) : |area x i j k| ≤ 2*(B:ℤ)^2 := by
  unfold area diff
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,show 2*(B:ℤ)^2=(B:ℤ)*B+B*B by ring]
  exact add_le_add
    (mul_le_mul (delta_bound d a) (delta_bound hb ha) (abs_nonneg _) (by positivity))
    (mul_le_mul (delta_bound b a) (delta_bound hd ha) (abs_nonneg _) (by positivity))

lemma tiny_multiple {a b : ℤ} {d : ℕ} (e : a=(d:ℤ)*b) (small : |a| < d) : a=0 := by
  by_contra ne
  have nz : b ≠ 0 := fun h => ne (by rw [e,h,mul_zero])
  have p := abs_pos.mpr nz
  rw [e,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ d)] at small
  exact small.not_ge (le_mul_of_one_le_right (by positivity) (by omega))

theorem collinear (h : Tail x t) (hi : t ≤ i) (hj : t ≤ j) (hk : t ≤ k)
    (ai : i ≤ B) (aj : j ≤ B) (ak : k ≤ B) (bi : x i ≤ B) (bj : x j ≤ B) (bk : x k ≤ B)
    (same1 : trace x n i = trace x n j) (same2 : trace x n i = trace x n k)
    (large : 2*B^2 < divs x n i) : area x i j k = 0 := by
  exact tiny_multiple (area_word h hi hj hk same1 same2)
    ((area_bound ai aj ak bi bj bk).trans_lt (by exact_mod_cast large))

end Clipped

/-!
# Transporting an integral direction through matching windows
-/

namespace Clipped
open Finset

def Flow (x : ℕ → ℕ) (H : ℤ) (v : ℕ → ℤ) (endAt : ℕ) : Prop :=
  ∀ i < endAt, v i = (op x i:ℤ)*v (i+1)-H*addBit x i

def Fit (x : ℕ → ℕ) (H : ℤ) (v : ℕ → ℤ) (i j : ℕ) : Prop :=
  H * diff x i j = ((j:ℤ)-i) * v i

def Sample (x : ℕ → ℕ) (t B i : ℕ) := t ≤ i ∧ i ≤ B ∧ x i ≤ B

def offset (x : ℕ → ℕ) (H : ℤ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  H * x i - i * v i

variable {x : ℕ → ℕ} {t i j k n B last : ℕ} {H : ℤ} {v : ℕ → ℤ}

lemma from_right (x : ℕ → ℕ) (H : ℤ) (n : ℕ) (z : ℤ) :
    ∃ v, Flow x H v n ∧ v n=z := by
  induction n generalizing z with
  | zero => exact ⟨fun _ => z, fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | succ n ih =>
    obtain ⟨w,flow,at_n⟩ := ih ((op x n:ℤ)*z-H*addBit x n)
    refine ⟨fun i => if i=n+1 then z else w i,?_,if_pos rfl⟩
    intro i hi
    change (if i=n+1 then z else w i) =
      (op x i:ℤ)*(if i+1=n+1 then z else w (i+1))-H*addBit x i
    by_cases e : i=n
    · subst i
      rw [if_neg (by omega),if_pos rfl,at_n]
    rw [if_neg (by omega),if_neg (by omega)]
    exact flow i (by omega)

lemma move_offset (h : Tail x t) (f : Flow x H v last) (hi : t ≤ i) (bound : i < last) :
    (op x i:ℤ) * offset x H v (i+1) = offset x H v i - v i := by
  have e := f i bound
  have s := step_equation h hi
  unfold offset
  push_cast
  linear_combination H*s + ((i:ℤ)+1)*e

lemma pull_fit (h : Tail x t) (f : Flow x H v last)
    (hi : t ≤ i) (hj : t ≤ j) (bound : i+n ≤ last)
    (a : trace x n i = trace x n j)
    (final : Fit x H v (i+n) (j+n)) : Fit x H v i j := by
  induction n generalizing i j with
  | zero => exact final
  | succ n ih =>
    obtain ⟨d,e⟩ := trace_succ a
    rw [show i+n.succ=i+1+n by omega,show j+n.succ=j+1+n by omega] at final
    have fit := ih (by omega) (by omega) (by omega) e final
    have inc := diff_step h hi hj d
    have back := f i (by omega)
    unfold Fit at *
    push_cast at fit
    linear_combination (op x i:ℤ)*fit - H*inc - ((j:ℤ)-i)*back

lemma all_fits (h : Tail x t) (a : Sample x t B i) (b : Sample x t B j)
    (ne : j ≠ i) (large : 2*B^2 < divs x n i)
    (same1 : trace x n i = trace x n j) (fit : Fit x H v i j)
    (e : Sample x t B k) (same2 : trace x n i = trace x n k) :
    Fit x H v i k := by
  have z := collinear h a.1 b.1 e.1 a.2.1 b.2.1 e.2.1 a.2.2 b.2.2 e.2.2 same1 same2 large
  have delta : (j:ℤ)-i ≠ 0 := by omega
  unfold Fit at fit ⊢
  apply mul_left_cancel₀ delta
  unfold area at z
  linear_combination -H*z + ((k:ℤ)-i)*fit

lemma fit_bound (a : Sample x t B i) (b : Sample x t B j)
    (ne : j ≠ i) (small : |H| ≤ B) (fit : Fit x H v i j) :
    |v i| ≤ (B:ℤ)^2 := by
  have size := delta_bound b.2.2 a.2.2
  have mul : 1 ≤ |(j:ℤ)-i| := by
    have := abs_pos.mpr (show (j:ℤ)-i ≠ 0 by omega)
    omega
  have z := congrArg (fun q : ℤ => |q|) fit
  change |H * diff x i j| = |((j:ℤ)-i) * v i| at z
  rw [abs_mul,abs_mul,diff] at z
  calc
    _ ≤ |(j:ℤ)-i| * |v i| := le_mul_of_one_le_left (abs_nonneg _) mul
    _ = |H| * |(x j:ℤ)-x i| := z.symm
    _ ≤ _ := by rw [pow_two];exact mul_le_mul small size (abs_nonneg _) (by positivity)

end Clipped

/-!
# One integral direction on a whole run of repeated words
-/

namespace Clipped
open Finset

/-- A point has a second occurrence of its word and a margin of 36
further steps, while the shorter word forces all its copies onto a line. -/
def Strong (x : ℕ → ℕ) (t B n i : ℕ) : Prop :=
  Sample x t B i ∧ 2*B^2 < divs x n i ∧
    ∃ j, j ≠ i ∧ Sample x t B j ∧ Sample x t B (j+36) ∧
      trace x (36+n) i = trace x (36+n) j

def Through (x : ℕ → ℕ) (H : ℤ) (v : ℕ → ℤ) (t B n i : ℕ) : Prop :=
  ∀ j, Sample x t B j → trace x n i = trace x n j → Fit x H v i j

variable {x : ℕ → ℕ} {t B i n last : ℕ} {H : ℤ} {v : ℕ → ℤ}

lemma transfer (h : Tail x t) (f : Flow x H v last) (le : i+36 ≤ last)
    (s : Strong x t B n i) (g : Through x H v t B n (i+36)) :
    Through x H v t B n i := by
  obtain ⟨a,large,j,ne,b,c,e⟩ := s
  have back := pull_fit h f a.1 b.1 le (trace_shorten e (by omega))
    (g _ c (trace_skip e))
  intro k hk eq
  exact all_fits h a b ne large (trace_shorten e (by omega)) back hk eq

theorem direction (h : Tail x t) {a L : ℕ}
    (strong : ∀ j ≤ L, Strong x t B n (a+36*j)) :
    ∃ (H : ℤ) (v : ℕ → ℤ), 0 < |H| ∧ |H| ≤ B ∧
      Flow x H v (a+36*L) ∧ |v a| ≤ (B:ℤ)^2 := by
  let last := a+36*L
  obtain ⟨b,big,k,ne,c,_,e⟩ := strong L le_rfl
  let H : ℤ := (k:ℤ)-last
  have hp : 0 < |H| := abs_pos.mpr (by unfold H last;omega)
  have hb : |H| ≤ B := delta_bound c.2.1 b.2.1
  obtain ⟨v,flow,fix⟩ := from_right x H last (diff x last k)
  have base : Through x H v t B n last := by
    have a0 : Fit x H v last k := by rw [Fit,fix]
    intro m hm ew
    exact all_fits h b c ne big (trace_shorten e (by omega)) a0 hm ew
  have back (d : ℕ) (le : d ≤ L) : Through x H v t B n (a+36*(L-d)) := by
    induction d with
    | zero => exact base
    | succ d ih =>
      apply transfer h flow (by unfold last;omega) (strong _ (by omega))
      rw [show a+36*(L-(d+1))+36=a+36*(L-d) by omega]
      exact ih (by omega)
  have initial := back L le_rfl
  rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero] at initial
  have start := strong 0 (by omega)
  rw [Nat.mul_zero,Nat.add_zero] at start
  obtain ⟨left,_,j,neq,right,_,eq⟩ := start
  exact ⟨H,v,hp,hb,flow,fit_bound left right neq hb
    (initial _ right (trace_shorten eq (by omega)))⟩

end Clipped

/-!
# Contraction bounds for a transported direction
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {t a i m last : ℕ} {H : ℤ} {v : ℕ → ℤ}

theorem decay (z : ℕ → ℤ) (C : ℤ)
    (start : ∀ j ≥ a, j < a+4 → j ≤ last → z j < C + 2^m)
    (step : ∀ j ≥ a, j+4 ≤ last → 2*z (j+4) ≤ z j + C)
    (lo : a+4*m ≤ i) (hi : i ≤ last) :
    z i ≤ C := by
  have iter (j d : ℕ) (hj : a ≤ j) (top : j+4*d ≤ last) :
      (2:ℤ)^d * (z (j+4*d)-C) ≤ z j-C := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hit := step (j+4*d) (by omega) (by omega)
      have b : 2*(z (j+4*d+4)-C) ≤ z (j+4*d)-C := by omega
      rw [pow_succ,mul_assoc,show j+4*(d+1)=j+4*d+4 by omega]
      exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (ih (by omega))
  let d := (i-a)/4
  let j := a+(i-a)%4
  have same : j+4*d=i := by unfold j d;omega
  have s := start j (by unfold j;omega) (by unfold j;omega) (by omega)
  have h := iter j d (by omega) (by omega)
  rw [same] at h
  by_contra! large
  have e : (2:ℤ)^m ≤ (2:ℤ)^d := pow_le_pow_right₀ (by decide) (by unfold d;omega)
  have g := e.trans (le_mul_of_one_le_right (by positivity) (show 1 ≤ z i-C by omega))
  omega

lemma flow_bounds (f : Flow x H v last) (hi : i < last) :
    |v (i+1)| ≤ |v i|+|H| ∧
      (factor i (x i) ≠ 1 → 2 * |v (i+1)| ≤ |v i|) := by
  have e := f i hi
  have nz := abs_nonneg H
  have np := abs_nonneg (v (i+1))
  by_cases a : op x i = 1
  · rw [addBit,if_pos a,a] at e
    norm_num at e
    have val : v (i+1) = v i+H := by omega
    exact ⟨val.symm ▸ abs_add_le (v i) H,fun ne => (ne a).elim⟩
  rw [addBit,if_neg a,mul_zero,sub_zero] at e
  have big : (2:ℤ) ≤ op x i := by have := op_pos x i;omega
  have b : 2 * |v (i+1)| ≤ |v i| := by
    rw [e,abs_mul,abs_of_nonneg (op_pos x i).le]
    exact mul_le_mul_of_nonneg_right big np
  exact ⟨by omega,fun _ => b⟩

lemma flow_four (h : Tail x t) (f : Flow x H v last) (lo : t ≤ i) (hi : i+4 ≤ last) :
    2 * |v (i+4)| ≤ |v i| + 6 * |H| := by
  have a := flow_bounds f (by omega : i < last)
  have b := flow_bounds f (by omega : i+1 < last)
  have c := flow_bounds f (by omega : i+2 < last)
  have d := flow_bounds f (by omega : i+3 < last)
  rw [show i+1+1=i+2 by omega] at b
  rw [show i+2+1=i+3 by omega] at c
  rw [show i+3+1=i+4 by omega] at d
  have z := one_division h lo
  have q := abs_nonneg H
  omega

end Clipped

/-!
# Uniform coefficient bounds away from the left end of the run
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {t a i last m B : ℕ} {H : ℤ} {v : ℕ → ℤ}

lemma initial_three (f : Flow x H v last) (lo : a ≤ i) (few : i < a+4) (hi : i ≤ last) :
    |v i| ≤ |v a| + 3 * |H| := by
  have nz := abs_nonneg H
  rcases (by omega : i=a ∨ i=a+1 ∨ i=a+2 ∨ i=a+3) with e|e|e|e
  · rw [e];omega
  · have := (flow_bounds f (by omega : a < last)).1
    rw [e];omega
  · have h0 := (flow_bounds f (by omega : a < last)).1
    have h1 := (flow_bounds f (by omega : a+1 < last)).1
    rw [show a+1+1=a+2 by omega] at h1
    rw [e];omega
  have h0 := (flow_bounds f (by omega : a < last)).1
  have h1 := (flow_bounds f (by omega : a+1 < last)).1
  have h2 := (flow_bounds f (by omega : a+2 < last)).1
  rw [show a+1+1=a+2 by omega] at h1
  rw [show a+2+1=a+3 by omega] at h2
  rw [e];omega

lemma slope_bound (h : Tail x t) (f : Flow x H v last) (lo : t ≤ a)
    (small : |v a| < (2:ℤ)^m) (warm : a+4*m ≤ i) (endp : i ≤ last) :
    |v i| ≤ 6 * |H| := by
  apply decay (fun j => |v j|) _ _ _ warm endp
  · intro j hj few top
    have l := initial_three f hj few top
    have := abs_nonneg H
    omega
  intro j hj top
  exact flow_four h f (lo.trans hj) top

lemma offset_step (h : Tail x t) (f : Flow x H v last) (lo : t ≤ i) (hi : i < last)
    (small : |v i| ≤ 6 * |H|) :
    |offset x H v (i+1)| ≤ |offset x H v i| + 6 * |H| ∧
      (factor i (x i) ≠ 1 → 2 * |offset x H v (i+1)| ≤ |offset x H v i| + 6 * |H|) := by
  have z := move_offset h f lo hi
  have w := (congrArg (fun a : ℤ => |a|) z).trans_le
    (abs_sub (offset x H v i) (v i))
  change |(op x i:ℤ) * offset x H v (i+1)| ≤ _ at w
  rw [abs_mul,abs_of_pos (op_pos x i)] at w
  have lift (d : ℤ) (ld : d ≤ op x i) :
      d * |offset x H v (i+1)| ≤ |offset x H v i| + 6 * |H| :=
    (mul_le_mul_of_nonneg_right ld (abs_nonneg _)).trans (w.trans (by omega))
  have p := op_pos x i
  refine ⟨by simpa using lift 1 (by omega),fun ne => ?_⟩
  change op x i ≠ 1 at ne
  exact lift 2 (by omega)

lemma offset_four (h : Tail x t) (f : Flow x H v last) (lo : t ≤ i) (hi : i+4 ≤ last)
    (small : ∀ j ∈ Ico i (i+4), |v j| ≤ 6 * |H|) :
    2 * |offset x H v (i+4)| ≤ |offset x H v i| + 48 * |H| := by
  have a := offset_step h f lo (by omega) (small i (mem_Ico.mpr (by omega)))
  have b := offset_step h f (by omega) (by omega) (small (i+1) (mem_Ico.mpr (by omega)))
  have c := offset_step h f (by omega) (by omega) (small (i+2) (mem_Ico.mpr (by omega)))
  have d := offset_step h f (by omega) (by omega) (small (i+3) (mem_Ico.mpr (by omega)))
  rw [show i+1+1=i+2 by omega] at b
  rw [show i+2+1=i+3 by omega] at c
  rw [show i+3+1=i+4 by omega] at d
  have z := one_division h lo
  have q := abs_nonneg H
  omega

lemma offset_size (hi : i ≤ B) (hx : x i ≤ B) (hb : |H| ≤ B) (small : |v i| ≤ 6 * |H|) :
    |offset x H v i| ≤ 7*(B:ℤ)^2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
  calc
    _ ≤ (B:ℤ)*B + B*(6*(B:ℤ)) := by
      exact add_le_add (mul_le_mul hb (by exact_mod_cast hx) (by positivity) (by positivity))
        (mul_le_mul (by exact_mod_cast hi) (by omega) (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem both_small (h : Tail x t) (flow : Flow x H v last) (lo : t ≤ a)
    (hb : |H| ≤ B) (init : |v a| ≤ (B:ℤ)^2) (wide : 7*B^2 < 2^m)
    (size : ∀ j ∈ Icc a last, j ≤ B ∧ x j ≤ B)
    (warm : a+8*m ≤ i) (top : i ≤ last) :
    |v i| ≤ 6 * |H| ∧ |offset x H v i| ≤ 48 * |H| := by
  have sw : 7*(B:ℤ)^2 < (2:ℤ)^m := by exact_mod_cast wide
  have sm : |v a| < (2:ℤ)^m := by have := sq_nonneg (B:ℤ);omega
  have slope (j : ℕ) (hj : a+4*m ≤ j) (ej : j ≤ last) := slope_bound h flow lo sm hj ej
  refine ⟨slope i (by omega) top,?_⟩
  apply decay (fun j => |offset x H v j|) _ _ _ (by omega : a+4*m+4*m ≤ i) top
  · intro j hj _ ej
    obtain ⟨p,q⟩ := size j (mem_Icc.mpr ⟨by omega,ej⟩)
    have z := offset_size p q hb (slope j hj ej)
    have := abs_nonneg H
    omega
  intro j hj ej
  refine offset_four h flow (by omega) ej ?_
  intro k hk
  have := mem_Ico.mp hk
  exact slope k (by omega) (by omega)

end Clipped

/-!
# A shorter common word recovers the transported line exactly
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {H : ℤ} {v : ℕ → ℤ}
  {t i j n last : ℕ}

lemma op_bit (d : op x i = op x j) : addBit x i = addBit x j := by
  rw [addBit,addBit,d]

lemma slope_diff (f : Flow x H v last) (hi : i < last) (hj : j < last)
    (d : op x i = op x j) :
    v i-v j = (op x i:ℤ)*(v (i+1)-v (j+1)) := by
  rw [f i hi,f j hj,← d,op_bit d]
  ring

lemma advance_slope (f : Flow x H v last) (hi : i < last) (hj : j < last)
    (d : op x i = op x j) (same_v : v i=v j) : v (i+1)=v (j+1) := by
  have e := slope_diff f hi hj d
  rw [same_v,sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (op_pos x i).ne')

lemma intercept_diff (h : Tail x t) (f : Flow x H v last)
    (ti : t ≤ i) (tj : t ≤ j) (hi : i < last) (hj : j < last)
    (d : op x i=op x j) (same_v : v i=v j) :
    offset x H v i - offset x H v j =
      (op x i:ℤ)*(offset x H v (i+1)-offset x H v (j+1)) := by
  rw [mul_sub,move_offset h f ti hi,d,move_offset h f tj hj,same_v]
  ring

lemma slope_word (f : Flow x H v last) (hi : i+n ≤ last) (hj : j+n ≤ last)
    (e : trace x n i = trace x n j) :
    v i-v j = (divs x n i:ℤ)*(v (i+n)-v (j+n)) := by
  induction n generalizing i j with
  | zero => simp [divs_zero]
  | succ n ih =>
    obtain ⟨d,b⟩ := trace_succ e
    rw [slope_diff f (by omega) (by omega) d,ih (by omega) (by omega) b,
      divs_succ,Nat.cast_mul,mul_assoc,op,show i+n.succ=i+1+n by omega,
      show j+n.succ=j+1+n by omega]

lemma intercept_word (h : Tail x t) (f : Flow x H v last)
    (ti : t ≤ i) (tj : t ≤ j) (hi : i+n ≤ last) (hj : j+n ≤ last)
    (e : trace x n i = trace x n j) (same_v : v i=v j) :
    offset x H v i - offset x H v j =
      (divs x n i:ℤ)*(offset x H v (i+n)-offset x H v (j+n)) := by
  induction n generalizing i j with
  | zero => simp [divs_zero]
  | succ n ih =>
    obtain ⟨d,b⟩ := trace_succ e
    have z := advance_slope f (by omega) (by omega) d same_v
    rw [intercept_diff h f ti tj (by omega) (by omega) d same_v,
      ih (by omega) (by omega) (by omega) (by omega) b z,
      divs_succ,Nat.cast_mul,mul_assoc,op,show i+n.succ=i+1+n by omega,
      show j+n.succ=j+1+n by omega]

lemma same_coefficients (h : Tail x t) (f : Flow x H v last)
    (ti : t ≤ i) (tj : t ≤ j) (hi : i+n ≤ last) (hj : j+n ≤ last)
    (e : trace x n i = trace x n j)
    (a : |v i| ≤ 6 * |H| ∧ |offset x H v i| ≤ 48 * |H|)
    (b : |v j| ≤ 6 * |H| ∧ |offset x H v j| ≤ 48 * |H|)
    (large : 96 * |H| < (divs x n i:ℤ)) :
    v i = v j ∧ offset x H v i = offset x H v j := by
  have sv : v i = v j := by
    apply sub_eq_zero.mp
    apply tiny_multiple (slope_word f hi hj e)
    have := abs_nonneg H
    exact (abs_sub _ _).trans_lt (by omega)
  refine ⟨sv,sub_eq_zero.mp ?_⟩
  apply tiny_multiple (intercept_word h f ti tj hi hj e sv)
  exact (abs_sub _ _).trans_lt (by omega)

lemma equal_end (h : Tail x t) (f : Flow x H v last)
    (ti : t ≤ i) (tj : t ≤ j) (hi : i+n ≤ last) (hj : j+n ≤ last)
    (e : trace x n i = trace x n j)
    (sv : v i=v j) (sb : offset x H v i=offset x H v j) :
    v (i+n)=v (j+n) ∧ offset x H v (i+n)=offset x H v (j+n) := by
  have l := slope_word f hi hj e
  have r := intercept_word h f ti tj hi hj e sv
  rw [sv,sub_self] at l
  rw [sb,sub_self] at r
  have nz : (divs x n i:ℤ) ≠ 0 := by exact_mod_cast (divs_pos x n i).ne'
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l.symm).resolve_left nz),
    sub_eq_zero.mp ((mul_eq_zero.mp r.symm).resolve_left nz)⟩

end Clipped

/-!
# Moving the signed trajectory to an earlier aligned origin
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {H : ℤ} {v y : ℕ → ℤ} {t T i last : ℕ}

def Projects (x : ℕ → ℕ) (H : ℤ) (v y : ℕ → ℤ) (T : ℕ) :=
  ∀ j ≤ 24, H*y j=H*x (T+j)-T*v (T+j) ∧ ∃ b : ℤ, y j=x (T+j)+60*b

lemma guard_projection (h : Tail x t) (lo : t ≤ T) (time : T%60=0)
    (proj : Projects x H v y T) (j : ℕ) (hj : j < 24) : safeZ j (y j) = true := by
  have a := h.2 (T+j) (by omega)
  have f := a 4 (by decide)
  have g := a 5 (by decide)
  have m := a 6 (by decide)
  obtain ⟨_,b,e⟩ := proj j hj.le
  rw [safeZ,decide_eq_true_eq]
  omega

lemma shifted_equation (h : Tail x t) (f : Flow x H v last) (nz : H ≠ 0)
    (lo : t ≤ T) (hi : T+24 ≤ last)
    (proj : Projects x H v y T) (j : ℕ) (hj : j < 24) :
    (op x (T+j):ℤ)*y (j+1) = y j + addBit x (T+j)*((j:ℤ)+1) := by
  have a := (proj j hj.le).1
  have b := (proj (j+1) hj).1
  rw [← Nat.add_assoc T j 1] at b
  have d := step_equation h (by omega : t ≤ T+j)
  have e := f (T+j) (by omega)
  push_cast at d
  apply mul_left_cancel₀ nz
  linear_combination (op x (T+j):ℤ)*b - a + H*d + (T:ℤ)*e

lemma step_projection (h : Tail x t) (f : Flow x H v last) (nz : H ≠ 0)
    (lo : t ≤ T) (hi : T+24 ≤ last) (time : T%60=0)
    (proj : Projects x H v y T) (j : ℕ) (hj : j < 24) : y (j+1) = nextZ j (y j) := by
  have z := shifted_equation h f nz lo hi proj j hj
  obtain ⟨_,b,e⟩ := proj j hj.le
  have mode : op x (T+j) =
      if 2 ∣ j+1 ∧ 2 ∣ y j then 2 else if 3 ∣ j+1 ∧ 3 ∣ y j then 3 else 1 := by
    unfold op factor
    split_ifs <;> omega
  rw [addBit,mode] at z
  unfold nextZ
  split_ifs at z ⊢ <;> norm_num at z <;> omega

lemma impossible_projection (h : Tail x t) (f : Flow x H v last) (nz : H ≠ 0)
    (lo : t ≤ T) (hi : T+24 ≤ last) (time : T%60=0)
    (proj : Projects x H v y T)
    (small : |offset x H v T| ≤ 48 * |H|) : False := by
  have large := obstruction (guard_projection h lo time proj) (step_projection h f nz lo hi time proj)
  have e : H*y 0=offset x H v T := (proj 0 (by omega)).1
  rw [← e,abs_mul,mul_comm 48] at small
  have := (le_of_mul_le_mul_left small (abs_pos.mpr nz))
  omega

end Clipped

/-!
# A return of both coefficients forces an impossible small extrapolation
-/

namespace Clipped
open Finset

variable {x : ℕ → ℕ} {H : ℤ} {v : ℕ → ℤ} {t i j P T last : ℕ}

lemma pull_multiple (flow : Flow x H v last) (time : 60 ∣ P) (hi : i ≤ last)
    (z : ∃ b : ℤ, (P:ℤ)*v i=60*H*b) :
    ∀ k ≤ i, ∃ b : ℤ, (P:ℤ)*v k=60*H*b := by
  obtain ⟨p,ep⟩ := time
  have aux (u : ℕ) (hu : u ≤ i) : ∃ b : ℤ, (P:ℤ)*v (i-u)=60*H*b := by
    induction u with
    | zero => exact z
    | succ u ih =>
      obtain ⟨b,hb⟩ := ih (by omega)
      let k := i-(u+1)
      have eq : i-u=k+1 := by unfold k;omega
      rw [eq] at hb
      refine ⟨(op x k:ℤ)*b-(p:ℤ)*addBit x k,?_⟩
      change (P:ℤ)*v k = _
      rw [flow k (by omega)]
      rw [ep] at hb ⊢
      push_cast at hb ⊢
      linear_combination (op x k:ℤ)*hb
  intro k hk
  have v' := aux (i-k) (by omega)
  rwa [Nat.sub_sub_self hk] at v'

lemma projection_exists (flow : Flow x H v last) (time : 60 ∣ P)
    (hi : j ≤ last) (z : ∃ b : ℤ, (P:ℤ)*v j=60*H*b)
    (multiple : P ∣ T) (le : T+24 ≤ j) :
    ∃ y, Projects x H v y T := by
  obtain ⟨q,eq⟩ := multiple
  have each (k : ℕ) (hk : k ≤ 24) : ∃ b : ℤ, (T:ℤ)*v (T+k)=60*H*b := by
    obtain ⟨b,hb⟩ := pull_multiple flow time hi z (T+k) (by omega)
    refine ⟨b*q,?_⟩
    rw [eq] at hb ⊢
    push_cast
    linear_combination (q:ℤ)*hb
  choose! b hb using each
  refine ⟨fun k => (x (T+k):ℤ)-60*b k,?_⟩
  intro k hk
  refine ⟨?_, -b k, ?_⟩
  · change H*((x (T+k):ℤ)-60*b k) = _
    linear_combination hb k hk
  · change (x (T+k):ℤ)-60*b k = _
    ring

lemma congruent_residues {a b : ℕ} (e : a%60=b%60) :
    ∃ z : ℤ, (b:ℤ)-a = 60*z := by
  exact ⟨((b/60:ℕ):ℤ)-(a/60:ℕ),by omega⟩

lemma aligned_time (lt : i < j) : ∃ T, i ≤ T ∧ T ≤ j ∧ (j-i) ∣ T := by
  let d := j-i
  refine ⟨d*(i/d+1),?_,?_,dvd_mul_right _ _⟩
  · have a := Nat.mod_add_div i d
    have b := Nat.mod_lt i (show 0 < d by unfold d;omega)
    rw [Nat.mul_succ]
    omega
  have a := Nat.mod_add_div i d
  rw [Nat.mul_succ]
  have : d=j-i := rfl
  omega

lemma no_return (h : Tail x t) (f : Flow x H v last) (nz : H ≠ 0)
    (lo : t ≤ i) (lt : i < j) (hi : j+24 ≤ last)
    (time : i%60=j%60) (residue : x (i+24)%60=x (j+24)%60)
    (word : trace x 24 i = trace x 24 j)
    (sv : v i=v j) (sb : offset x H v i=offset x H v j)
    (small : ∀ r ∈ Icc i j, |offset x H v r| ≤ 48 * |H|) : False := by
  obtain ⟨a,b⟩ := equal_end h f lo (by omega) (by omega) hi word sv sb
  obtain ⟨m,hm⟩ := congruent_residues residue
  have z : ∃ r : ℤ, ((j-i:ℕ):ℤ) * v (j+24) = 60*H*r := by
    refine ⟨m,?_⟩
    rw [Nat.cast_sub lt.le]
    unfold offset at b
    rw [a] at b
    push_cast at b
    linear_combination b + H*hm
  obtain ⟨T,iT,Tj,md⟩ := aligned_time lt
  have d : 60 ∣ j-i := by omega
  obtain ⟨y,p⟩ := projection_exists f d hi z md (by omega)
  exact impossible_projection h f nz (by omega) (by omega)
    (Nat.mod_eq_zero_of_dvd (d.trans md)) p (small T (mem_Icc.mpr ⟨iT,Tj⟩))

end Clipped

/-!
# The two complementary counting bounds exclude long runs of repeated windows
-/

namespace Clipped
open Finset

def paint (x : ℕ → ℕ) (m i : ℕ) :=
  (trace x (36*m) i, i%60, x (i+24)%60)

def palette (m : ℕ) := book m ×ˢ range 60 ×ˢ range 60

lemma palette_bound (m : ℕ) :
    (palette m).card ≤ 468720000 * 14^m := by
  rw [palette,card_product,card_product,card_range]
  exact (Nat.mul_le_mul_right (60*60) (book_size m)).trans (le_of_eq (by ring))

variable {x : ℕ → ℕ} {t m n i j B a L S : ℕ}

lemma paint_mem (h : Escape x t) (m : ℕ) (lo : t ≤ i) (phase : i%36=14) :
    paint x m i ∈ palette m := by
  simp only [paint,palette,mem_product,mem_range]
  exact ⟨in_book h m lo phase, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

lemma repeated_paint (h : Escape x t) (lo : t ≤ a) (phase : a%36=14)
    (size : 468720000 * 14^m < S) (length : 8*m + S + m ≤ L) :
    ∃ i j, a+8*(36*m) ≤ i ∧ i < j ∧ j+36*m ≤ a+36*L ∧
      i%36=14 ∧ paint x m i = paint x m j := by
  let pos (u : ℕ) := a+36*(8*m+u)
  have mem (k : ℕ) (_ : k < S) : paint x m (pos k) ∈ palette m :=
    paint_mem h m (by unfold pos;omega) (by unfold pos;omega)
  obtain ⟨k,l,lt,sl,e⟩ := repeat_in (palette m) (fun u => paint x m (pos u)) S
    ((palette_bound _).trans_lt size) mem
  exact ⟨pos k,pos l,by unfold pos;omega,by unfold pos;omega,by unfold pos;omega,
    by unfold pos;omega,e⟩

theorem no_rich_run (h : Escape x t) (lo : t ≤ a) (phase : a%36=14)
    (hm : 0 < m) (rich : 468720000 * 14^m < S) (length : 8*m+S+m ≤ L)
    (enough : 864*B < 3456^m) (wide : 7*B^2 < 2^(36*m))
    (size : ∀ j ∈ Icc a (a+36*L), j ≤ B ∧ x j ≤ B)
    (strong : ∀ j ≤ L, Strong x t B n (a+36*j)) : False := by
  obtain ⟨H,v,hp,hb,flow,init⟩ := direction h.1 strong
  obtain ⟨i,j,start,lt,bound,ph,eq⟩ := repeated_paint h lo phase rich length
  simp only [paint,Prod.mk.injEq] at eq
  obtain ⟨e,ti,r⟩ := eq
  have large : 96 * |H| < (divs x (36*m) i:ℤ) := by
    have lim := product_growth h m (by omega : t ≤ i) ph
    omega
  have stable (k : ℕ) (ik : i ≤ k) (last : k ≤ a+36*L) :=
    both_small h.1 flow lo hb init wide size (show a+8*(36*m) ≤ k by omega) last
  have d := same_coefficients h.1 flow (by omega) (by omega) (by omega) bound e
    (stable i le_rfl (by omega)) (stable j lt.le (by omega)) large
  apply no_return h.1 flow (abs_pos.mp hp) (by omega) lt (by omega) ti r
    (trace_shorten e (by omega)) d.1 d.2
  intro k hk
  have q := mem_Icc.mp hk
  exact (stable k q.1 (by omega)).2

end Clipped

/-!
# Choosing the two lengths in the counting argument
-/

namespace Clipped
open Finset

def box (m : ℕ) := 100000000000000000000 * 2744^m
def runCount (m : ℕ) := 2000000 * 14^(2*m)
def runLength (m : ℕ) := 1000000000 * 14^m
def innerLength (m : ℕ) := 500000000 * 14^m

lemma index_lt (m d : ℕ) (hd : 2 ≤ d) : m < d^m :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd m)

lemma room (m : ℕ) (hm : 240 ≤ m) : 864*box m < 3456^m := by
  unfold box
  induction m,hm using Nat.le_induction with
  | base => decide +kernel
  | succ j _ ih =>
    rw [pow_succ,pow_succ]
    omega

lemma decay_room {m B : ℕ} (enough : 864*B < 3456^m) : 7*B^2 < 2^(36*m) := by
  have a := Nat.pow_lt_pow_left enough (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,Nat.mul_comm m 2,pow_mul] at a
  have z := Nat.pow_le_pow_left (show 3456^2 ≤ 2^36 by decide) m
  rw [← Nat.pow_mul 2 36 m] at z
  norm_num only [Nat.reducePow] at z
  norm_num only [Nat.reducePow] at a
  omega

lemma repeated_room (m : ℕ) :
    (book (2*m+1)).card < runCount m := by
  refine (book_size _).trans_lt ?_
  rw [runCount,pow_succ]
  have : 0 < (14:ℕ)^(2*m) := Nat.pow_pos (by decide)
  omega

lemma color_room (m : ℕ) :
    468720000 * 14^m < innerLength m ∧ 8*m+innerLength m+m ≤ runLength m := by
  have := index_lt m 14 (by decide)
  unfold runLength innerLength
  omega

lemma slots (m : ℕ) :
    runCount m * (runLength m + 1) ≤ 3000000000000000 * 2744^m := by
  have := index_lt m 14 (by decide)
  have b : runLength m+1 ≤ 1500000000*14^m := by unfold runLength;omega
  refine (Nat.mul_le_mul_left _ b).trans (le_of_eq ?_)
  rw [runCount,pow_mul,show (2744:ℕ)=14^2 * 14 by decide,mul_pow]
  ring

lemma sample_box {x : ℕ → ℕ} {t i m : ℕ}
    (h : Tail x t) (time : t ≤ m) (start : x t ≤ m)
    (lo : t ≤ i) (hi : i ≤ t + 36*(runCount m * (runLength m+1))) :
    Sample x t (box m) i := by
  have r := slots m
  have u := index_lt m 2744 (by decide)
  have b := linear h lo
  unfold Sample box
  omega

theorem area_room {x : ℕ → ℕ} {t i B m : ℕ} (h : Escape x t)
    (hi : t ≤ i) (phase : i%36=14) (enough : 864*B < 3456^m) :
    2*B^2 < divs x (36*(2*m)) i := by
  have d := product_growth h (2*m) hi phase
  have a := Nat.pow_lt_pow_left enough (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,Nat.mul_comm m 2] at a
  norm_num only [Nat.reducePow] at a
  omega

end Clipped

/-!
# No clipped trajectory stays strictly above the diagonal under the return bound
-/

namespace Clipped
open Finset

/- This works simultaneously for the two starting modes. In fact
the initial residue of the value is not used. -/
set_option maxRecDepth 4000 in
theorem impossible {x : ℕ → ℕ} {t : ℕ} (phase : t%36=14) (h : Escape x t)
    (m : ℕ) (hm : 240 ≤ m) (time : t ≤ m) (start : x t ≤ m) : False := by
  let R := runCount m
  let L := runLength m
  let B := box m
  let word (k : ℕ) := trace x (36*(2*m+1)) (t+36*k)
  have mem (k : ℕ) : word k ∈ book (2*m+1) := by
    unfold word
    exact in_book (i:=t+36*k) h (2*m+1) (by omega) (by omega)
  obtain ⟨u,small,many⟩ :=
    repeated_run (book (2*m+1)) word R (L+1) (repeated_room m) mem
  let a := t+36*u
  have ta : t ≤ a := by unfold a;omega
  have atPhase : a%36=14 := by unfold a;omega
  have pts (i : ℕ) (lo : t ≤ i) (hi : i ≤ t+36*(R*(L+1))) :
      Sample x t B i := sample_box h.1 time start lo hi
  have size (i : ℕ) (hi : i ∈ Icc a (a+36*L)) : i ≤ B ∧ x i ≤ B := by
    have b := mem_Icc.mp hi
    exact (pts i (by omega) (by unfold a at *;omega)).2
  have outer (j : ℕ) (hj : j ≤ L) : Strong x t B (36*(2*m)) (a+36*j) := by
    have ok : u+j ∈ Ico u (u+(L+1)) := mem_Ico.mpr (by omega)
    obtain ⟨l,top,ne,eq⟩ := many (u+j) ok
    have rt : a+36*j = t+36*(u+j) := by unfold a;omega
    have i0 : t ≤ a+36*j := by omega
    have ph : (a+36*j)%36=14 := by omega
    refine ⟨pts _ i0 (by omega),area_room h i0 ph (room m hm),t+36*l,by omega,
      pts _ (by omega) (by omega),pts _ (by omega) (by omega),?_⟩
    rw [rt,show 36+36*(2*m)=36*(2*m+1) by omega]
    exact eq
  exact no_rich_run h ta atPhase (by omega) (color_room m).1 (color_room m).2
    (room m hm) (decay_room (room m hm)) size outer

theorem crossing {x : ℕ → ℕ} {t : ℕ} (phase : t%36=14) (h : Tail x t)
    (bound : ∀ i ≥ t, i%36=14 → 6*x i ≤ 7*i) : ∃ i ≥ t, x i ≤ i := by
  by_contra! high
  exact impossible phase ⟨h,high,bound⟩ (240+t+x t) (by omega) (by omega) (by omega)
end Clipped

/-!
# Returning from the clipped trajectory to the original recurrence
-/

namespace Clipped
open Finset

open OMA.S_oeis_a091508
open OMA.R_oeis_a091508_R2_H2_R1 (align repeated clipped)

/-- The transfer below adapts @minimumnz's argument at the end of the
parent reduction. We start beyond an arbitrary cutoff and use crossing
without a case distinction on the initial residue. -/
theorem late_below (n j : ℕ) : ∃ k ≥ j, b n k ≤ k+1 := by
  by_contra! h
  let x := fun i => b n (i-1)
  have high (i : ℕ) (hi : i ≥ j+2) : i < x i := by
    simpa [x, Nat.sub_add_cancel (show 1 ≤ i by omega)] using h (i-1) (by omega)
  obtain ⟨t,lt,r,s⟩ := align n (4*j+2) (by omega) (by omega) (fun i hi => high i (by omega))
  obtain ⟨g,w⟩ := repeated n t (by omega) r (fun i hi => high i (by omega)) s
  let u := t+16
  have ru : u%36=14 := by unfold u;omega
  have bnd (i : ℕ) (hi : i ≥ u) (ri : i%36=14) : 6*x i ≤ 7*i := w i (by unfold u at hi;omega) ri
  have hi (i : ℕ) (e : i ≥ u) := high i (by unfold u at e;omega)
  have step (i : ℕ) (e : i ≥ u) : x (i+1) = if 2 ∣ i+1 ∧ 2 ∣ x i then x i/2
      else if 3 ∣ i+1 ∧ 3 ∣ x i then x i/3 else x i+i+1 :=
    (clipped n i (by unfold u at e;omega) (g i (by unfold u at e;omega))).1
  have avoid (i : ℕ) (e : i ≥ u) := (clipped n i (by unfold u at e;omega)
    (g i (by unfold u at e;omega))).2
  have weak (i : ℕ) (e : i ≥ u) (d : ℕ) (hd : d ∈ ({4,5,6} : Finset ℕ)) :
      d ∣ i+1 → ¬ d ∣ x i := by
    apply avoid i e
    simp at hd
    omega
  obtain ⟨i,e,d⟩ := crossing ru (x:=x) ⟨step,weak⟩ bnd
  exact (hi i e).not_ge d

end Clipped

theorem OMA.solution : OMA.R_oeis_a091508_R2_H2_R1.H1 := by
  intro t x phase _ step guard bound
  exact Clipped.crossing phase ⟨step,guard⟩ bound
