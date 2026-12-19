import OMAStatements.S_oeis_a379402

-- Problem: oeis-a379402
-- Credit: @damred

/-!
# An analytic obstruction to increasing run-end indices

Sources: https://oeis.org/A379402 and https://oeis.org/A039701

We disprove eventual strict increase already for the first column. No
infinitude hypothesis is needed: if a row had bounded indices, the tail
beyond that bound would never change, preventing unbounded first indices.

This adapts our proof for A379404 (modulo four) to the one-based array
of @max-otc. The first two positions, with residues 2 and 0, both disappear
at the first step. The signed walk from the third position onwards is
binary; the prime 2 contributes an additional -1 to the prime sum.

Credit to @DoyeonKim3604 for the prior written disproof on this problem's
desk and to @perturbedmuffin for the telescoping and packing
ideas in A379404 notes #576480–576481. Our intervals are simply from a
row's first deleted index to its immediate surviving successor (before
deletion). Rather than assume oscillation and short-interval estimates,
we use an analytic argument by contradiction.

* Delete whole rows of run ends as in the question. Split the prime signs
  into A, the signs at indices eventually removed, and τ B, the remaining
  ones. B is nonnegative since all permanent survivors have a common sign.
* If the first column eventually increases, the partial sums of A are
  O(√x), but also jump by r+1 on disjoint intervals from successive rows r.
* Let F be the Mellin transform for A, G the Dirichlet series for B, L the
  L-function of the odd character mod 3, Z the trivial character mod 3
  evaluated at 2s.
  Squaring the Euler product isolates the second powers:
  L² = Z exp(2F + 2τG + Remainder), with the last term holomorphic even
  across the critical line. A local Landau argument shows G converges
  absolutely on Re s > 1/2.
* Borel–Carathéodory followed by Plancherel gives a square-integral estimate
  for translates of the partial sums on logarithmic scale. Packing the
  forced jumps into this estimate improves O(√x) to O(x^(20/41)).
* Now F is regular at the critical line. The quotient J = L²/(Z exp(2F+R))
  has a simple zero at the real point 1/2, while any critical-line zero
  of L would force J to have zero derivative there. Positivity of B makes
  this impossible by comparison from the right.
* Finally the functional equation would make the completed L-function
  entire and nowhere zero. An entire logarithm would have to be affine by
  the gamma bound, Borel–Carathéodory and Cauchy's estimates. This contradicts
  the two-step gamma recurrence.

All the analytic estimates used here are proved below or in Mathlib.
-/

open Polynomial Filter Asymptotics Finset MeasureTheory
open scoped BigOperators Topology Real

namespace PrimeRun3

noncomputable section

/-! ### Eventual growth implies infinite rows; telescoping of signed prefixes -/

section

open OMA.S_oeis_a379402
open scoped Classical

abbrev remaining := OMA.S_oeis_a379402.R

abbrev residue := OMA.S_oeis_a379402.val

def rowIndices (r : ℕ) := ends (remaining r)

def P (i : ℕ) := Nat.nth Nat.Prime (i-1)

def color (i : ℕ) : ℝ := if residue i = 1 then 1 else -1

def Alive (i : ℕ) := ∀ r, i ∈ remaining r

def word (i : ℕ) : ℝ := if Alive i then 0 else color i

def T (r i : ℕ) := sInf {k | i ≤ k ∧ k ∈ remaining r}

def c (r i : ℕ) := color (T r i)

def C (r i : ℕ) : ℝ := if i ∈ remaining r then 0 else color i

def E (r : ℕ) := Nat.nth (fun i => i ∈ rowIndices r) 0

def Rows := ∀ r : ℕ, (rowIndices r).Infinite

def Rising (R : ℕ) := 1 ≤ R ∧ ∀ r ≥ R, E r < E (r+1)

lemma sign (i : ℕ) : color i = 1 ∨ color i = -1 := by
  unfold color;split <;> simp

lemma abs_color (i : ℕ) : |color i| = 1 := by
  rcases sign i with h|h <;> simp [h]

lemma abs_C (r i : ℕ) : |C r i| ≤ 1 := by
  unfold C;split <;> simp [abs_color]

lemma abs_word (i : ℕ) : |word i| ≤ 1 := by
  unfold word;split <;> simp [abs_color]

lemma prior {r s i : ℕ} (hrs : r ≤ s) (hi : i ∈ remaining s) :
    i ∈ remaining r := by
  induction s,hrs using Nat.le_induction with
  | base => exact hi
  | succ s h ih => exact ih hi.1

set_option maxHeartbeats 900000 in
lemma all_rows {R : ℕ} (he : Rising R) : Rows := by
  intro r
  apply Set.infinite_of_forall_exists_gt
  intro M
  by_contra! h
  have back {s : ℕ} (hs : r ≤ s) : ∀ j ∈ rowIndices s, j ≤ M := by
    induction s,hs using Nat.le_induction with
    | base => exact h
    | succ s _ ih =>
      rintro j ⟨hj,hn⟩
      by_contra! hM
      have heq : nextIn (remaining (s+1)) j = nextIn (remaining s) j := by
        unfold nextIn
        congr 1
        ext i
        constructor
        · exact fun hi => ⟨hi.1,hi.2.1⟩
        exact fun hi => ⟨hi.1,hi.2,fun hr => (hM.trans hi.1).not_ge (ih i hr)⟩
      exact hj.2 ⟨hj.1,by rwa [←heq]⟩
  have big (k : ℕ) : k ≤ E (R+r+k) := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (he.2 (R+r+k) (by omega)))
  let s := R+r+(M+1)
  have hs : M < E s := big (M+1)
  rw [E,Nat.nth_zero] at hs
  change M < sInf (rowIndices s) at hs
  rcases (rowIndices s).eq_empty_or_nonempty with hem|hne
  · rw [hem,Nat.sInf_empty] at hs;omega
  exact hs.not_ge (back (by unfold s;omega : r ≤ s) _ (Nat.sInf_mem hne))

lemma P_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : P i < P j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i-1 < j-1 by omega)

lemma P_monotone : Monotone P :=
  fun _ _ hij => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hij 1)

lemma P_large {i : ℕ} (hi : 3 ≤ i) : 3 < P i := by
  have hh := P_mono (by decide : 1 ≤ 2) (show 2 < i by omega)
  have hx : P 2 = 3 := Nat.nth_prime_one_eq_three
  omega

set_option maxHeartbeats 900000 in
lemma residue_ne {i : ℕ} (hi : 3 ≤ i) : P i % 3 ≠ 0 := by
  intro h
  have ht := (Nat.prime_nth_prime (i-1)).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
  change 3 = 1 ∨ 3 = P i at ht
  have hh := P_large hi
  omega

set_option maxHeartbeats 900000 in
lemma color_ne {i j : ℕ} (hi : 3 ≤ i) (hij : i < j)
    (hne : residue i ≠ residue j) : color j = -color i := by
  have ha := residue_ne hi
  have hb := residue_ne (show 3 ≤ j by omega)
  change P i % 3 ≠ P j % 3 at hne
  change (if P j % 3 = 1 then (1:ℝ) else -1) =
    -(if P i % 3 = 1 then (1:ℝ) else -1)
  split <;> split <;> norm_num <;> omega

lemma T_least {r i : ℕ} (ha : Rows) : IsLeast {k | i ≤ k ∧ k ∈ remaining r} (T r i) := by
  obtain ⟨x,hx,hx'⟩ := (ha r).exists_gt i
  have he : {k | i ≤ k ∧ k ∈ remaining r}.Nonempty :=
    ⟨x,hx'.le,hx.1⟩
  exact ⟨Nat.sInf_mem he,fun _ hk => Nat.sInf_le hk⟩

lemma T_now {r i : ℕ} (hi : i ∈ remaining r) : T r i = i := by
  have he : i ∈ {k | i ≤ k ∧ k ∈ remaining r} := ⟨le_rfl,hi⟩
  exact Nat.le_antisymm (Nat.sInf_le he) (Nat.sInf_mem ⟨i,he⟩).1

lemma next_least {r i : ℕ} (ha : Rows) :
    IsLeast {k | i < k ∧ k ∈ remaining r} (T r (i+1)) := T_least ha

set_option maxHeartbeats 900000 in
lemma step (ha : Rows) (r : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    2 * (C (r+1) i - C r i) = c r i - c r (i+1) := by
  have hu := next_least (r:=r) (i:=i) ha
  unfold c C
  by_cases hm : i ∈ remaining r
  · rw [if_pos hm,T_now hm]
    by_cases h : residue i = residue (T r (i+1))
    · have hk : i ∈ remaining (r+1) := by
        refine ⟨hm,?_⟩
        exact fun he => he.2 h
      simp [hk,color,h]
    have hk : i ∉ remaining (r+1) :=
      fun he => he.2 ⟨hm,h⟩
    rw [if_neg hk,color_ne hi hu.1.1 h]
    ring
  have hk : i ∉ remaining (r+1) := fun he => hm he.1
  have he : T r i = T r (i+1) := by
    have ht := T_least (r:=r) (i:=i) ha
    exact Nat.le_antisymm (ht.2 ⟨hu.1.1.le,hu.1.2⟩)
      (hu.2 ⟨lt_of_le_of_ne ht.1.1 (fun hh => hm (hh.symm ▸ ht.1.2)),ht.1.2⟩)
  simp [he,hk,hm]

set_option maxHeartbeats 900000 in
lemma step_sum (ha : Rows) (r : ℕ) {a b : ℕ} (ha₀ : 3 ≤ a) (hab : a ≤ b) :
    2 * ((∑ i ∈ Ico a b, C (r+1) i) - ∑ i ∈ Ico a b, C r i) = c r a - c r b := by
  rw [← sum_sub_distrib,mul_sum]
  calc
    _ = - ∑ i ∈ Ico a b, (c r (i+1) - c r i) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [step ha r (ha₀.trans (mem_Ico.mp hi).1),neg_sub]
    _ = _ := by rw [sum_Ico_sub _ hab,neg_sub]

set_option maxHeartbeats 900000 in
lemma prefix_bound (ha : Rows) (r : ℕ) {a b : ℕ} (ha₀ : 3 ≤ a) (hab : a ≤ b) :
    |∑ i ∈ Ico a b, C r i| ≤ (r:ℝ) := by
  induction r with
  | zero =>
    have h₀ : ∑ i ∈ Ico a b, C 0 i = 0 := by
      refine sum_eq_zero fun i hi => if_pos ?_
      change 1 ≤ i
      exact le_trans (by omega) (mem_Ico.mp hi).1
    simp [h₀]
  | succ r ih =>
    have h := step_sum ha r ha₀ hab
    have hx : |c r a| = 1 := abs_color _
    have hy : |c r b| = 1 := abs_color _
    rw [abs_le] at ih ⊢
    push_cast
    constructor <;> linarith [(abs_le.mp hx.le).1,(abs_le.mp hx.le).2,
      (abs_le.mp hy.le).1,(abs_le.mp hy.le).2]

set_option maxHeartbeats 900000 in
lemma alive_sum (ha : Rows) {a b : ℕ} (ha₀ : 3 ≤ a) (hab : a ≤ b)
    (r : ℕ) (ha' : a ∈ remaining r) (hb' : b ∈ remaining r) :
    2 * (∑ i ∈ Ico a b, C r i) = r * (color a - color b) := by
  induction r with
  | zero =>
    have h₀ : ∑ i ∈ Ico a b, C 0 i = 0 := by
      refine sum_eq_zero fun i hi => if_pos ?_
      change 1 ≤ i
      exact le_trans (by omega) (mem_Ico.mp hi).1
    simp [h₀]
  | succ r ih =>
    have h := step_sum ha r ha₀ hab
    rw [c,c,T_now ha'.1,T_now hb'.1] at h
    push_cast
    linarith [ih ha'.1 hb'.1]

end

/-! ### Permanent survivors and the signs between successive survivors -/

section

open OMA.S_oeis_a379402
open scoped Classical

lemma cap {a b : ℕ} (hab : a ≤ b) {v : ℕ → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    |∑ i ∈ Ico a b, v i| ≤ (b:ℝ) - a := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => hv i))
  simp [Nat.cast_sub hab]

set_option maxHeartbeats 900000 in
lemma same_alive (ha : Rows) {a b : ℕ} (ha₀ : 3 ≤ a) (hab : a ≤ b)
    (ha' : Alive a) (hb' : Alive b) : color a = color b := by
  have h := alive_sum ha ha₀ hab (b+1) (ha' _) (hb' _)
  have hc := abs_le.mp (cap hab (abs_C (b+1)))
  push_cast at h
  rcases sign a with ea|ea <;> rcases sign b with eb|eb <;>
    rw [ea,eb] at h ⊢ <;> first | rfl | linarith [Nat.cast_nonneg (α:=ℝ) a]

set_option maxHeartbeats 900000 in
lemma one_tone (ha : Rows) :
    ∃ τ : ℝ, |τ| = 1 ∧ ∀ i : ℕ, 3 ≤ i → Alive i → color i = τ := by
  by_cases h : ∃ i : ℕ, 3 ≤ i ∧ Alive i
  · obtain ⟨i,hi,he⟩ := h
    refine ⟨color i,abs_color _,fun j hj hj' => ?_⟩
    rcases Nat.le_total i j with h|h
    · exact (same_alive ha hi h he hj').symm
    exact same_alive ha hj h hj' he
  exact ⟨1,abs_one,fun j hj hj' => (h ⟨j,hj,hj'⟩).elim⟩

lemma E_least (ha : Rows) (r : ℕ) : IsLeast (rowIndices r) (E r) := by
  have h := Nat.isLeast_nth_of_infinite (p:=fun i => i ∈ rowIndices r) (ha r) 0
  exact ⟨h.1.1,fun i hi => h.2 ⟨hi,fun k hk => (Nat.not_lt_zero k hk).elim⟩⟩

set_option maxHeartbeats 900000 in
lemma dead_small {i : ℕ} (hi : i ∈ remaining 1) : 3 ≤ i := by
  have h : 1 ≤ i := hi.1
  by_contra! h₃
  apply hi.2
  refine ⟨hi.1,?_⟩
  have ht : nextIn (remaining 0) i = i+1 := T_now (r:=0) (i:=i+1) (show 1 ≤ i+1 by omega)
  rw [ht]
  interval_cases i <;> norm_num [OMA.S_oeis_a379402.val,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

lemma E_pos (ha : Rows) {r : ℕ} (hr : 1 ≤ r) : 3 ≤ E r :=
  dead_small (prior hr (E_least ha r).1.1)

lemma E_mono {R r s : ℕ} (he : Rising R) (hR : R ≤ r) (hrs : r ≤ s) : E r ≤ E s := by
  induction s,hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih => exact ih.trans (he.2 s (hR.trans hs)).le

set_option maxHeartbeats 900000 in
lemma gone (ha : Rows) {R r i : ℕ} (he : Rising R) (hR : R ≤ r) (hi : i < E r) :
    word i = C r i := by
  by_cases hm : i ∈ remaining r
  · have hv : Alive i := by
      intro t
      rcases Nat.le_total t r with ht|ht
      · exact prior ht hm
      induction t,ht using Nat.le_induction with
      | base => exact hm
      | succ t ht ih =>
        exact ⟨ih,fun h => hi.not_ge ((E_mono he hR ht).trans ((E_least ha t).2 h))⟩
    simp [word,C,hm,hv]
  have hv : ¬ Alive i := fun h => hm (h r)
  simp [word,C,hm,hv]

set_option maxHeartbeats 900000 in
lemma segment (ha : Rows) {R r : ℕ} (he : Rising R) (hR : R ≤ r) :
    ∃ j, E r < j ∧ j ≤ E (r+1) ∧
      |∑ i ∈ Ico (E r) j, word i| = (r:ℝ) + 1 := by
  obtain ⟨hm,hne⟩ := (E_least ha r).1
  let j := T r (E r+1)
  have hj : IsLeast {k | E r < k ∧ k ∈ remaining r} j := next_least ha
  change residue (E r) ≠ residue j at hne
  have hl := E_pos ha (he.1.trans hR)
  have hlt := hj.1.1
  have hu := hj.2 ⟨he.2 r hR,(E_least ha (r+1)).1.1.1⟩
  refine ⟨j,hlt,hu,?_⟩
  have h := alive_sum ha hl hlt.le r hm hj.1.2
  rw [color_ne hl hlt hne] at h
  have hh := step_sum ha r hl hlt.le
  rw [c,c,T_now hm,T_now hj.1.2] at hh
  have hev : (∑ i ∈ Ico (E r) j, word i) =
      (∑ i ∈ Ico (E r) j, C (r+1) i) :=
    sum_congr rfl fun i hi => gone ha he (by omega) ((mem_Ico.mp hi).2.trans_le hu)
  rw [hev]
  have hsum : (∑ i ∈ Ico (E r) j, C (r+1) i) = ((r:ℝ)+1)*color (E r) := by
    rw [color_ne hl hlt hne] at hh
    linarith
  rw [hsum,abs_mul,abs_color,mul_one,abs_of_pos (by positivity)]

end

/-! ### Counting deleted signs on the integer scale; disjoint forced jumps -/

section

open scoped Classical

def A (n : ℕ) : ℝ := if n.Prime then
    if n = 2 then -1 else if 2 ≤ Nat.count Nat.Prime n then
      word (Nat.count Nat.Prime n + 1) else 0
    else 0

def B (n : ℕ) : ℝ := if n.Prime ∧ 2 ≤ Nat.count Nat.Prime n ∧ Alive (Nat.count Nat.Prime n + 1)
    then 1 else 0

def D (N : ℕ) := ∑ i ∈ range N, A i

def x (r : ℕ) := P (E r)

lemma bound_A (n : ℕ) : |A n| ≤ 1 := by
  unfold A;split_ifs <;> first | exact abs_word _ | norm_num

lemma bound_B (n : ℕ) : 0 ≤ B n ∧ B n ≤ 1 := by
  unfold B;split <;> norm_num

lemma D_lipschitz {l k : ℕ} (hl : l ≤ k) :
    |D k - D l| ≤ (k:ℝ) - l := by
  rw [D,D,←sum_Ico_eq_sub _ hl]
  exact cap hl bound_A

set_option maxHeartbeats 900000 in
lemma prefix_eq (N : ℕ) :
    D N = (if 2 < N then -1 else 0) + ∑ i ∈ Ico 3 (Nat.count Nat.Prime N + 1), word i := by
  induction N with
  | zero => simp [D]
  | succ N ih =>
    rw [show D (N+1) = D N + A N by simp [D,sum_range_succ],ih]
    by_cases h₂ : N = 2
    · subst N
      norm_num [A,Nat.prime_two,show Nat.count Nat.Prime 2 = 0 by decide,
        show Nat.count Nat.Prime 3 = 1 by decide]
    simp only [Nat.count_succ,A,show 2 < N+1 ↔ 2 < N by omega]
    by_cases h : Nat.Prime N
    · by_cases he : 2 ≤ Nat.count Nat.Prime N
      · simp [h,h₂,he,sum_Ico_succ_top (show 3 ≤ Nat.count Nat.Prime N+1 by omega) word,add_assoc]
      simp [h,h₂,he,Ico_eq_empty_of_le (show Nat.count Nat.Prime N+1+1 ≤ 3 by omega),
        Ico_eq_empty_of_le (show Nat.count Nat.Prime N+1 ≤ 3 by omega)]
    simp [h]

lemma D_at {j : ℕ} (hj : 3 ≤ j) : D (P j) = -1 + ∑ i ∈ Ico 3 j, word i := by
  rw [prefix_eq,if_pos (lt_trans (by decide : 2 < 3) (P_large hj)),P,
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,Nat.sub_add_cancel (by omega)]

set_option maxHeartbeats 900000 in
lemma below (ha : Rows) {R r N : ℕ} (he : Rising R) (hR : R ≤ r) (hN : N ≤ x r) :
    |D N| ≤ (r:ℝ) + 1 := by
  have h₀ : Nat.count Nat.Prime N ≤ E r - 1 :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hN
  have h₁ := E_pos ha (he.1.trans hR)
  rw [prefix_eq,add_comm (r:ℝ)]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · split <;> simp
  by_cases hs : 3 ≤ Nat.count Nat.Prime N + 1
  · have hv : (∑ i ∈ Ico 3 (Nat.count Nat.Prime N + 1), word i) =
        ∑ i ∈ Ico 3 (Nat.count Nat.Prime N + 1), C r i :=
      sum_congr rfl fun i hi => gone ha he hR ((mem_Ico.mp hi).2.trans_le (by omega))
    rw [hv]
    exact prefix_bound ha r le_rfl hs
  simp [Ico_eq_empty_of_le (le_of_not_ge hs)]

set_option maxHeartbeats 900000 in
lemma jump (ha : Rows) {R r : ℕ} (he : Rising R) (hR : R ≤ r) :
    ∃ y : ℕ, x r < y ∧ y ≤ x (r+1) ∧ |D y - D (x r)| = (r:ℝ)+1 := by
  obtain ⟨j,hj,hk,h⟩ := segment ha he hR
  have hm := E_pos ha (he.1.trans hR)
  have hm' : 3 ≤ j := by omega
  refine ⟨P j,P_mono (by omega) hj,?_,?_⟩
  · rcases hk.eq_or_lt with heq|hlt
    · rw [heq];exact le_rfl
    exact (P_mono (by omega) hlt).le
  rw [x,D_at hm',D_at hm,add_sub_add_left_eq_sub,←sum_Ico_consecutive _ hm hj.le,
    add_sub_cancel_left,h]

set_option maxHeartbeats 900000 in
lemma grow (ha : Rows) {R r : ℕ} (he : Rising R) (hR : R ≤ r) :
    x r + (r+1) ≤ x (r+1) := by
  obtain ⟨y,hy,hy',hu⟩ := jump ha he hR
  have hh := D_lipschitz hy.le
  rw [hu] at hh
  have h : (x r:ℝ) + ((r:ℝ)+1) ≤ y := by linarith
  exact le_trans (by exact_mod_cast h) hy'

set_option maxHeartbeats 900000 in
lemma grow_block (ha : Rows) {R H : ℕ} (he : Rising R) (hH : R ≤ H) :
    H^2 ≤ x (2*H) := by
  have aux (k : ℕ) : k*H ≤ x (H+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      have hu := grow ha he (r:=H+k) (by omega)
      omega
  simpa [sq,two_mul] using aux H

end

/-! ### From lower bounds for the record positions to power bounds for sums -/

section

def tally (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Icc 1 n, a k

def Growth (a : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, 1 ≤ n → |tally a n| ≤ U * (n : ℝ)^α

lemma tally_A (n : ℕ) : tally A n = D (n+1) := by
  unfold tally D
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sub _ (show 1 ≤ Order.succ n by
    rw [Nat.succ_eq_succ];omega)]
  simp [A]

set_option maxHeartbeats 900000 in
lemma growth_A (ha : Rows) {R : ℕ} (he : Rising R) (a b : ℕ) (ha' : 1 ≤ a)
    (hb : 1 ≤ b) (hy : ∀ᶠ N : ℕ in atTop, N^b ≤ x (2*N^a)) :
    Growth A ((a:ℝ) / b) := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hy
  let W : ℝ := N₀ + (R:ℝ) + 3
  refine ⟨3 * W^a,by unfold W; positivity,fun n hn => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let y := (n:ℝ)^(1/(b:ℝ))
  have hy' : 1 ≤ y := Real.one_le_rpow hn' (by positivity)
  let N := N₀ + R + ⌈y⌉₊ + 1
  have hN : y < (N:ℝ) := by
    unfold N;push_cast;linarith [Nat.le_ceil y,Nat.cast_nonneg (α:=ℝ) N₀,Nat.cast_nonneg (α:=ℝ) R]
  have hN' : (N:ℝ) ≤ W * y := by
    unfold N W
    push_cast
    linarith [mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α:=ℝ) N₀),
      mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α:=ℝ) R),Nat.ceil_lt_add_one (by show 0 ≤ y;linarith),Nat.cast_nonneg (α:=ℝ) N₀,
      Nat.cast_nonneg (α:=ℝ) R]
  have hb' : (b:ℝ) ≠ 0 := by positivity
  have hnn : n < N^b := by
    have h : (n:ℝ) < (N:ℝ)^b := by
      calc
        _ = y^b := by
          unfold y
          rw [← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ hb',Real.rpow_one]
        _ < _ := pow_lt_pow_left₀ hN (by linarith) (by omega)
    exact_mod_cast h
  have hnα : R ≤ 2*N^a := by
    have ht := Nat.le_self_pow (by omega : a ≠ 0) N
    unfold N at *;omega
  rw [tally_A]
  apply (below ha he hnα (hnn.trans_le (h₀ N (by unfold N;omega)))).trans
  push_cast
  have hα : (n:ℝ)^((a:ℝ)/b) = y^a := by
    unfold y
    rw [← Real.rpow_mul_natCast (by positivity),show (a:ℝ) / b = 1 / b * a by ring]
  rw [hα,mul_assoc,← mul_pow]
  have hm : 1 ≤ (N:ℝ) := by linarith
  linarith [pow_le_pow_left₀ (by positivity) hN' a,one_le_pow₀ (n:=a) hm]

set_option maxHeartbeats 900000 in
lemma growth_half (ha : Rows) {R : ℕ} (he : Rising R) : Growth A (1/2) := by
  have hh := growth_A ha he 1 2 le_rfl (by decide) (by
    filter_upwards [eventually_ge_atTop R] with N hN
    simpa using grow_block ha he hN)
  norm_num at hh
  exact hh

end

/-! ### The Mellin integral in logarithmic coordinates -/

section

def S (a : ℕ → ℝ) (t : ℝ) := tally a ⌊Real.exp t⌋₊

def f (a : ℕ → ℝ) (z : ℂ) (t : ℝ) : ℂ := (S a t : ℂ) * Complex.exp (-z*t)

def F (a : ℕ → ℝ) (z : ℂ) : ℂ := z * ∫ t : ℝ, f a z t

def w (σ : ℝ) := (Set.Ici (0:ℝ)).indicator (fun t => Real.exp (-σ*t))

lemma w_int {σ : ℝ} (hs : 0 < σ) : Integrable (w σ) := by
  rw [w,integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) _

lemma w_total {σ : ℝ} (hs : 0 < σ) : ∫ t : ℝ, w σ t = 1 / σ := by
  rw [w,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  simp

lemma S_meas (a : ℕ → ℝ) : Measurable (S a) :=
  (measurable_of_countable (tally a)).comp Real.measurable_exp.nat_floor

lemma S_neg (a : ℕ → ℝ) {t : ℝ} (ht : t < 0) : S a t = 0 := by
  have h : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr ht)
  simp [S,tally,h]

set_option maxHeartbeats 900000 in
lemma S_bound {a : ℕ → ℝ} {α U : ℝ}
    (hb : ∀ n : ℕ, 1 ≤ n → |tally a n| ≤ U * (n : ℝ)^α)
    (hU : 0 ≤ U) (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    |S a t| ≤ U * Real.exp (α*t) := by
  apply (hb _ ((Nat.le_floor (by simpa using (Real.one_le_exp_iff.mpr ht)) : 1 ≤ ⌊Real.exp t⌋₊))).trans
  rw [mul_comm α,Real.exp_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.floor_le (Real.exp_pos t).le) hα) hU

lemma f_meas (a : ℕ → ℝ) (z : ℂ) : Measurable (f a z) := by
  have hm := S_meas a
  unfold f
  fun_prop

lemma f_norm (a : ℕ → ℝ) (z : ℂ) (t : ℝ) :
    ‖f a z t‖ = |S a t| * Real.exp (-z.re*t) := by
  simp [f,Complex.norm_exp]

lemma f_neg (a : ℕ → ℝ) (z : ℂ) {t : ℝ} (ht : t < 0) : f a z t = 0 := by
  simp [f,S_neg a ht]

set_option maxHeartbeats 900000 in
lemma f_bound {a : ℕ → ℝ} {α U : ℝ}
    (hb : ∀ n : ℕ, 1 ≤ n → |tally a n| ≤ U * (n : ℝ)^α)
    (hU : 0 ≤ U) (hα : 0 ≤ α) (z : ℂ) (t : ℝ) :
    ‖f a z t‖ ≤ U * w (z.re - α) t := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [f_neg a z ht,w,Set.indicator_of_notMem (by exact not_le.mpr ht)]
    simp
  rw [f_norm,w,Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
  apply (mul_le_mul_of_nonneg_right (S_bound hb hU hα ht) (Real.exp_pos _).le).trans
  rw [mul_assoc,←Real.exp_add]
  exact le_of_eq (by ring_nf)

lemma f_int {a : ℕ → ℝ} {α : ℝ} (hg : Growth a α) (hα : 0 ≤ α) {z : ℂ}
    (hs : α < z.re) : Integrable (f a z) := by
  obtain ⟨U,hU,hb⟩ := hg
  exact ((w_int (sub_pos.mpr hs)).const_mul U).mono' (f_meas a z).aestronglyMeasurable
    (Eventually.of_forall (f_bound hb hU.le hα z))

set_option maxHeartbeats 900000 in
lemma F_bound {a : ℕ → ℝ} {α U : ℝ}
    (hb : ∀ n : ℕ, 1 ≤ n → |tally a n| ≤ U * (n : ℝ)^α)
    (hU : 0 ≤ U) (hα : 0 ≤ α) {z : ℂ} (hs : α < z.re) :
    ‖F a z‖ ≤ ‖z‖ * (U * (1/(z.re - α))) := by
  rw [F,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_of_norm_le ((w_int (sub_pos.mpr hs)).const_mul U)
    (Eventually.of_forall (f_bound hb hU hα z))).trans
  rw [integral_const_mul,w_total (sub_pos.mpr hs)]

end

/-! ### Holomorphy by differentiation under the integral -/

section

set_option maxHeartbeats 900000 in
lemma smooth_F {a : ℕ → ℝ} {α : ℝ} (hg : Growth a α) (hα : 0 ≤ α) {z : ℂ}
    (hs : α < z.re) : DifferentiableAt ℂ (F a) z := by
  have hint := f_int hg hα hs
  obtain ⟨U,hU,hb⟩ := hg
  let δ := (z.re - α) / 3
  have hd : 0 < δ := by unfold δ;linarith
  have hh : {y : ℂ | α + 2*δ < y.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      show α+2*δ<z.re;unfold δ;linarith)
  have hm : Measurable (fun t : ℝ => f a z t * -(t:ℂ)) := (f_meas a z).mul (by fun_prop)
  let p := fun (y : ℂ) (t : ℝ) => f a y t * -(t:ℂ)
  have hp (t : ℝ) (y : ℂ) : HasDerivAt (fun s => f a s t) (p y t) y := by
    simpa [f,p,mul_assoc] using
      (((hasDerivAt_id' y).neg.mul_const (t:ℂ)).cexp.const_mul (S a t:ℂ))
  have hb' (t : ℝ) (y : ℂ) (hy : α + 2*δ < y.re) :
      ‖p y t‖ ≤ (U/δ) * w δ t := by
    rw [show p y t = f a y t * -(t:ℂ) by rfl,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (f_bound hb hU.le hα y t) (abs_nonneg t)).trans
    rcases lt_or_ge t 0 with ht|ht
    · simp [w,Set.indicator_of_notMem,not_le.mpr ht]
    simp only [w,Set.indicator_of_mem (Set.mem_Ici.mpr ht),abs_of_nonneg ht]
    have ht' : t ≤ Real.exp (δ*t)/δ :=
      (le_div_iff₀ hd).mpr (by linarith [Real.add_one_le_exp (δ*t)])
    apply (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ U * Real.exp (-(y.re-α)*t))).trans
    rw [← mul_div_assoc, mul_assoc U, ← Real.exp_add,div_mul_eq_mul_div U δ]
    apply div_le_div_of_nonneg_right _ hd.le
    apply mul_le_mul_of_nonneg_left _ hU.le
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=f a) (F':=p) hh (Eventually.of_forall fun y => (f_meas a y).aestronglyMeasurable)
    hint hm.aestronglyMeasurable (Eventually.of_forall hb')
    ((w_int hd).const_mul (U/δ)) (Eventually.of_forall fun t y _ => hp t y)).2
  exact differentiableAt_id.mul h.differentiableAt

lemma analytic_F {a : ℕ → ℝ} {α : ℝ} (hg : Growth a α) (hα : 0 ≤ α) {z : ℂ}
    (hs : α < z.re) : AnalyticAt ℂ (F a) z :=
  DifferentiableOn.analyticAt (s:={s : ℂ | α < s.re})
    (fun _ hy => (smooth_F hg hα hy).differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

set_option maxHeartbeats 900000 in
lemma integral_f_Ioi (a : ℕ → ℝ) (z : ℂ) :
    (∫ t : ℝ, f a z t) = ∫ t : ℝ in Set.Ioi 0, f a z t := by
  rw [←integral_Ici_eq_integral_Ioi,←integral_indicator measurableSet_Ici]
  congr 1
  funext t
  rcases lt_or_ge t 0 with ht|ht
  · rw [Set.indicator_of_notMem (by exact not_le.mpr ht),f_neg a z ht]
  rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]

end

/-! ### Agreement with Dirichlet series on the initial half-plane -/

section

def coef (a : ℕ → ℝ) (n : ℕ) : ℂ := a n

lemma coef_bound {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (n : ℕ) :
    ‖coef a n‖ ≤ 1 := by simpa [coef] using ha n

lemma coef_sum {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (coef a) z :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => coef_bound ha n) hz

set_option maxHeartbeats 900000 in
lemma F_coeff {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {z : ℂ} (hz : 1 < z.re) :
    F a z = LSeries (coef a) z := by
  have h : (fun n => ∑ k ∈ Icc 1 n, ‖coef a k‖) =O[atTop] fun n : ℕ => (n:ℝ)^(1:ℝ) := by
    apply isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    apply (sum_le_sum (s:=Icc 1 n) (g:=fun _ => (1:ℝ)) (fun i _ => coef_bound ha i)).trans
    simp
  let g : ℝ → ℂ := fun t => (∑ k ∈ Icc 1 ⌊t⌋₊, coef a k) * (t:ℂ) ^ (-(z+1))
  rw [F,integral_f_Ioi,LSeries_eq_mul_integral' _ (by norm_num) hz h]
  have hchg := integral_comp_exp_Ioi g 0
  rw [Real.exp_zero] at hchg
  rw [←hchg]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  dsimp [f,S,tally,g,coef]
  rw [Complex.ofReal_sum,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ←Complex.ofReal_log (Real.exp_pos t).le,Real.log_exp,Complex.ofReal_exp]
  rw [mul_left_comm,←Complex.exp_add]
  ring_nf

lemma hp_nhds {z : ℂ} {β : ℝ} (hz : β < z.re) :
    ∀ᶠ y : ℂ in 𝓝 z, β < y.re :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

set_option maxHeartbeats 900000 in
lemma hp_identity {g h : ℂ → ℂ} {β : ℝ} (hβ : β ≤ 1)
    (hg : ∀ z : ℂ, β < z.re → AnalyticAt ℂ g z)
    (hh : ∀ z : ℂ, β < z.re → AnalyticAt ℂ h z)
    (he : ∀ z : ℂ, 1 < z.re → g z = h z) {z : ℂ} (hz : β < z.re) :
    g z = h z := by
  have hu : 1 < (2 : ℂ).re := by norm_num
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg hh
    (convex_halfSpace_re_gt β).isPreconnected (hβ.trans_lt hu)
    ((hp_nhds hu).mono he) hz

lemma F_real (a : ℕ → ℝ) (s : ℝ) : F a s =
    (↑(s * ∫ t : ℝ, S a t * Real.exp (-s*t)) : ℂ) := by
  rw [F,Complex.ofReal_mul,←integral_complex_ofReal]
  simp [f,Complex.ofReal_exp]

end

/-! ### The odd quadratic character mod 3; positivity on the real axis -/

section

def char3 : MulChar (ZMod 3) ℤ where
  toFun a := if a.val = 0 then 0 else if a.val = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

def χ : DirichletCharacter ℂ 3 := char3.ringHomComp (Int.castRingHom ℂ)

def beta (n : ℕ) : ℝ := if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1

def L := DirichletCharacter.LFunction χ

set_option maxHeartbeats 900000 in
lemma chi_eq (n : ℕ) : χ n = coef beta n := by
  have h : char3 n = if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1 := by
    change (if (n:ZMod 3).val = 0 then (0:ℤ) else if (n:ZMod 3).val = 1 then 1 else -1) = _
    rw [ZMod.val_natCast]
  rw [χ,MulChar.ringHomComp_apply,h]
  unfold coef beta
  split_ifs <;> norm_num

lemma chi_minus : χ (-1) = -1 := by
  rw [χ,MulChar.ringHomComp_apply,show char3 (-1) = -1 by decide]
  simp

lemma chi_ne : χ ≠ 1 := by
  intro h
  have hx := chi_minus
  rw [h,MulChar.one_apply (isUnit_one.neg)] at hx
  norm_num at hx

set_option maxHeartbeats 900000 in
lemma chi_inv : χ⁻¹ = χ := by
  apply MulChar.IsQuadratic.inv
  intro m
  rw [χ,MulChar.ringHomComp_apply]
  have hq : char3.IsQuadratic := by unfold MulChar.IsQuadratic;decide
  rcases hq m with h|h|h <;> simp [h]

lemma L_smooth : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction chi_ne

lemma beta_bound (n : ℕ) : |beta n| ≤ 1 := by
  unfold beta;split_ifs <;> simp

set_option maxHeartbeats 900000 in
lemma tally_beta (n : ℕ) : tally beta n = if n%3 = 1 then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,sum_Icc_succ_top (by omega),←tally,ih,beta]
    split_ifs <;> first | norm_num;done | omega

lemma tally_beta_bound (n : ℕ) (_ : 1 ≤ n) :
    |tally beta n| ≤ 1 * (n:ℝ)^(0:ℝ) := by
  rw [tally_beta]
  split <;> simp

lemma growth_beta : Growth beta 0 := ⟨1,one_pos,tally_beta_bound⟩

lemma L_eq_F {z : ℂ} (hz : 0 < z.re) : L z = F beta z := by
  refine hp_identity (by norm_num) (fun w _ => L_smooth.analyticAt w)
    (fun _ h => analytic_F growth_beta le_rfl h) (fun y hy => ?_) hz
  rw [L,χ.LFunction_eq_LSeries hy,F_coeff beta_bound hy]
  simp_rw [chi_eq]

set_option maxHeartbeats 900000 in
lemma L_bound {z : ℂ} (hz : 1/2 ≤ z.re) : ‖L z‖ ≤ 2 * ‖z‖ := by
  have hp : 0 < z.re := by linarith
  rw [L_eq_F hp]
  apply (F_bound tally_beta_bound zero_le_one le_rfl hp).trans
  rw [sub_zero,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (norm_nonneg _)

set_option maxHeartbeats 900000 in
lemma L_pos {s : ℝ} (hs : 0 < s) : ∃ b : ℝ, 0 < b ∧ L s = (b:ℂ) := by
  let g := fun t : ℝ => S beta t * Real.exp (-s*t)
  have hfi : Integrable g := by
    have hf := f_int growth_beta le_rfl (z:=(s:ℂ)) hs
    refine hf.norm.mono' ((S_meas beta).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with t
    simp [g,f_norm]
  rw [L_eq_F (by simpa using hs),F_real]
  refine ⟨s * ∫ t, g t,mul_pos hs ?_,rfl⟩
  have gn (t : ℝ) : 0 ≤ g t := by
    unfold g S
    rw [tally_beta]
    split <;> positivity
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall gn) hfi]
  refine lt_of_lt_of_le (show 0 < volume (Set.Ioo (0:ℝ) (Real.log 2)) by rw [Real.volume_Ioo,sub_zero];exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num)))
    (measure_mono ?_)
  intro t ht
  have he : ⌊Real.exp t⌋₊ = 1 := Nat.floor_eq_iff (Real.exp_pos t).le |>.mpr ⟨by
      simp [Real.one_le_exp_iff,ht.1.le],by
      simpa [one_add_one_eq_two] using (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp ht.2⟩
  change g t ≠ 0
  simp [g,S,he,tally_beta]

end

/-! ### A cubic remainder after removing both first and second powers -/

section

def lg (u : ℂ) := -Complex.log (1-u)

def rem (u : ℂ) := 2 * lg u - lg (u^2) - 2*u

set_option maxHeartbeats 900000 in
lemma lg_tail {u : ℂ} (hu : ‖u‖ ≤ 3/4) (k : ℕ) :
    ‖lg u - ∑ n ∈ range k, u^(n+1) / ((n:ℂ)+1)‖ ≤ 4 * ‖u‖^(k+1) := by
  have h := Complex.hasSum_taylorSeries_neg_log' (show ‖u‖ < 1 by linarith)
  have hs := h.summable.sum_add_tsum_nat_add k
  rw [lg,← h.tsum_eq,← hs, add_sub_cancel_left]
  have ht := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num)
    (by norm_num)).mul_right (‖u‖^(k+1))
  have hh : ((1:ℝ)-3/4)⁻¹ = 4 := by norm_num
  rw [hh] at ht
  apply HasSum.norm_le_of_bounded ((summable_nat_add_iff k).mpr h.summable).hasSum ht
  intro i
  rw [norm_div,norm_pow,show i+k+1 = i+(k+1) by omega,pow_add]
  have h1 : (1:ℝ) ≤ ‖((i+k:ℕ):ℂ)+1‖ := by
    rw [← Nat.cast_add_one,Complex.norm_natCast]
    exact_mod_cast (show 1 ≤ i + k + 1 by omega)
  apply (div_le_self (by positivity) h1).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu i) (by positivity)

lemma lg_bound {u : ℂ} (hu : ‖u‖ ≤ 3/4) : ‖lg u‖ ≤ 4 * ‖u‖ := by
  simpa using lg_tail hu 0

set_option maxHeartbeats 900000 in
lemma rem_bound {u : ℂ} (hu : ‖u‖ ≤ 3/4) : ‖rem u‖ ≤ 12 * ‖u‖^3 := by
  have h₂ : ‖u^2‖ ≤ 3/4 := by rw [norm_pow];nlinarith [norm_nonneg u]
  have ha : ‖lg u - (u + u^2/2)‖ ≤ 4 * ‖u‖^3 := by
    simpa [sum_range_succ,one_add_one_eq_two] using lg_tail hu 2
  have hb : ‖lg (u^2) - u^2‖ ≤ 4 * (‖u‖^2)^2 := by
    simpa [sum_range_succ] using lg_tail h₂ 1
  rw [show rem u = 2 * (lg u - (u + u^2/2)) - (lg (u^2) - u^2) by unfold rem;ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hh : ‖u‖^3 * ‖u‖ ≤ ‖u‖^3 * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

set_option maxHeartbeats 900000 in
lemma lg_analytic {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (h : ‖g z‖ ≤ 3/4) :
    AnalyticAt ℂ (fun y => lg (g y)) z := by
  have hh : 1-g z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left;rw [Complex.sub_re,Complex.one_re];linarith [Complex.re_le_norm (g z)]
  exact ((analyticAt_const.sub hg).clog hh).neg

lemma rem_analytic {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (h : ‖g z‖ ≤ 3/4) :
    AnalyticAt ℂ (fun y => rem (g y)) z := by
  have hh : ‖g z ^ 2‖ ≤ 3/4 := by rw [norm_pow];nlinarith [norm_nonneg (g z)]
  exact ((analyticAt_const.mul (lg_analytic hg h)).sub
    (lg_analytic (hg.pow 2) hh)).sub (analyticAt_const.mul hg)

end

/-! ### Normal convergence over primes -/

section

def rod (p : Nat.Primes) (z : ℂ) := χ (p:ℕ) * (p:ℂ)^(-z)

def dp (σ : ℝ) (p : Nat.Primes) := (p:ℝ)^(-σ)

def Remainder (z : ℂ) := ∑' p : Nat.Primes, rem (rod p z)

lemma rod_an (p : Nat.Primes) (z : ℂ) : AnalyticAt ℂ (rod p) z :=
  analyticAt_const.mul (analyticAt_const.cpow (analyticAt_id.neg)
    (Complex.natCast_mem_slitPlane.mpr p.prop.ne_zero))

lemma dp_nonneg (σ : ℝ) (p : Nat.Primes) : 0 ≤ dp σ p := by unfold dp;positivity

lemma dp_anti (p : Nat.Primes) {σ τ : ℝ} (h : σ ≤ τ) : dp τ p ≤ dp σ p :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (neg_le_neg h)

lemma dp_pow (p : Nat.Primes) (σ : ℝ) (n : ℕ) :
    (dp σ p)^n = dp (n*σ) p := by
  rw [dp,dp,←Real.rpow_mul_natCast (by positivity),show -σ * (n:ℝ) = -(n*σ) by ring]

set_option maxHeartbeats 900000 in
lemma dp_small (p : Nat.Primes) : dp (1/2) p ≤ 3/4 := by
  have hh := dp_pow p (1/2) 2
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h : dp (1/2) p ^ 2 ≤ 1/2 := by
    rw [hh]
    norm_num [dp]
    rw [Real.rpow_neg (by positivity),Real.rpow_one,← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hp)
  nlinarith

lemma dp_sum {σ : ℝ} (h : 1 < σ) : Summable (dp σ) :=
  (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)).comp_injective
    (Subtype.coe_injective (p:=Nat.Prime))

lemma rod_bound (p : Nat.Primes) (z : ℂ) : ‖rod p z‖ ≤ dp z.re p := by
  rw [rod,norm_mul,Complex.norm_natCast_cpow_of_pos p.prop.pos,Complex.neg_re]
  exact mul_le_of_le_one_left (dp_nonneg z.re p) (χ.norm_le_one _)

lemma rod_small (p : Nat.Primes) {z : ℂ} (hz : 1/2 ≤ z.re) : ‖rod p z‖ ≤ 3/4 :=
  (rod_bound p z).trans ((dp_anti p hz).trans (dp_small p))

set_option maxHeartbeats 900000 in
lemma R_dom (p : Nat.Primes) {z : ℂ} (hz : 1/2 ≤ z.re) :
    ‖rem (rod p z)‖ ≤ 12 * dp (3/2) p := by
  apply (rem_bound (rod_small p hz)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pow_le_pow_left₀ (norm_nonneg _) ((rod_bound p z).trans (dp_anti p hz)) 3).trans
  rw [dp_pow]
  norm_num

lemma R_sum : Summable (fun p : Nat.Primes => 12 * dp (3/2) p) :=
  (dp_sum (σ:=3/2) (by norm_num)).mul_left _

def Rcap := ∑' p : Nat.Primes, 12 * dp (3/2) p

lemma R_bound {z : ℂ} (hz : 1/2 ≤ z.re) : ‖Remainder z‖ ≤ Rcap := by
  have h := R_sum.of_norm_bounded (f:=fun p => rem (rod p z)) (fun p => R_dom p hz)
  exact h.hasSum.norm_le_of_bounded R_sum.hasSum (fun p => R_dom p hz)

set_option maxHeartbeats 900000 in
lemma R_an {z : ℂ} (hz : 1/2 < z.re) : AnalyticAt ℂ Remainder z := by
  have ho : IsOpen {s : ℂ | 1/2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm (F:=fun p y => rem (rod p y))
    R_sum (fun p y (hy : 1/2 < y.re) =>
      (rem_analytic (rod_an p y) (rod_small p hy.le)).differentiableAt.differentiableWithinAt)
    ho (fun p y (hy : 1/2 < y.re) => R_dom p hy.le)).analyticAt (ho.mem_nhds hz)

end

/-! ### The second-power Euler factor -/

section

def Z (z : ℂ) := DirichletCharacter.LFunctionTrivChar 3 (2*z)

def W (z : ℂ) := ∑' p : Nat.Primes, lg (rod p z ^ 2)

lemma half_double {z : ℂ} (h : 1/2 < z.re) : 1 < (2*z).re := by
  rw [Complex.mul_re];norm_num;linarith

lemma double_ne {z : ℂ} (h : 1/2 < z.re) : 2*z ≠ 1 := by
  have hh := half_double h
  intro he;rw [he] at hh;norm_num at hh

lemma Z_ne {z : ℂ} (h : 1/2 < z.re) : Z z ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 3)
    (Or.inr (double_ne h)) (half_double h).le

lemma Z_an {z : ℂ} (h : 1/2 < z.re) : AnalyticAt ℂ Z z := by
  refine DifferentiableOn.analyticAt (s:={z : ℂ | 1/2 < z.re}) (fun y hy => ?_)
    (hp_nhds h)
  exact ((DirichletCharacter.differentiableAt_LFunction (1:DirichletCharacter ℂ 3)
    (2*y) (Or.inl (double_ne hy))).comp y (differentiableAt_const _ |>.mul differentiableAt_id)).differentiableWithinAt

lemma rod_sq (p : Nat.Primes) (z : ℂ) :
    rod p z ^ 2 = (1:DirichletCharacter ℂ 3) (p:ℕ) * (p:ℂ)^(-(2*z)) := by
  have hχ : χ ^ 2 = 1 := by rw [sq];simpa only [chi_inv] using inv_mul_cancel χ
  rw [rod,mul_pow,←MulChar.pow_apply' χ two_ne_zero, hχ, show -(2*z) = (↑(2:ℕ):ℂ)*(-z) by
    push_cast;ring,Complex.cpow_nat_mul]

lemma exp_W {z : ℂ} (h : 1/2 < z.re) : Complex.exp (W z) = Z z := by
  rw [show Z z = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3) (2*z) by rfl,
    DirichletCharacter.LFunction_eq_LSeries _ (half_double h),
    ←DirichletCharacter.LSeries_eulerProduct_exp_log _ (half_double h)]
  simp_rw [W,rod_sq,lg]

set_option maxHeartbeats 900000 in
lemma W_dom {σ : ℝ} (hs : 1/2 < σ) {z : ℂ} (h : σ ≤ z.re) (p : Nat.Primes) :
    ‖lg (rod p z ^ 2)‖ ≤ 4 * dp (2*σ) p := by
  have h4 := rod_small p (hs.le.trans h)
  have h₂ : ‖rod p z ^ 2‖ ≤ 3/4 := by
    rw [norm_pow];nlinarith [norm_nonneg (rod p z)]
  apply (lg_bound h₂).trans
  rw [norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pow_le_pow_left₀ (norm_nonneg _) ((rod_bound p z).trans (dp_anti p h)) 2).trans
  rw [dp_pow];norm_num

lemma W_sum {z : ℂ} (h : 1/2 < z.re) :
    Summable (fun p : Nat.Primes => lg (rod p z ^ 2)) :=
  ((dp_sum (σ:=2*z.re) (by linarith)).mul_left 4).of_norm_bounded (W_dom h le_rfl)

lemma W_bound {σ : ℝ} (hs : 1/2 < σ) :
    ∃ K : ℝ, ∀ z : ℂ, σ ≤ z.re → ‖W z‖ ≤ K := by
  refine ⟨∑' p, 4 * dp (2*σ) p,fun z hz => ?_⟩
  exact (W_sum (hs.trans_le hz)).hasSum.norm_le_of_bounded
    ((dp_sum (σ:=2*σ) (by linarith)).mul_left 4).hasSum (W_dom hs hz)

end

/-! ### Splitting the signed Euler product into deleted and permanent indices -/

section

open scoped Classical

def Tone (τ : ℝ) := |τ| = 1 ∧ ∀ i : ℕ, 3 ≤ i → Alive i → color i = τ

lemma Tone.sq {τ : ℝ} (ht : Tone τ) : τ^2 = 1 := by
  rw [←sq_abs,ht.1];norm_num

set_option maxHeartbeats 900000 in
lemma splitting {τ : ℝ} (ht : Tone τ) (p : Nat.Primes) : beta p = A p + τ * B p := by
  have hp := p.prop
  have hq : P (Nat.count Nat.Prime p + 1) = p := Nat.nth_count hp
  by_cases h : 2 ≤ Nat.count Nat.Prime p
  · have hn : 3 ≤ Nat.count Nat.Prime p + 1 := by omega
    have hl := P_large hn
    rw [hq] at hl
    have h₂ : (p:ℕ) ≠ 2 := by omega
    have hb : beta p = color (Nat.count Nat.Prime p + 1) := by
      have hh := residue_ne hn
      rw [hq] at hh
      change (if (p:ℕ)%3 = 0 then 0 else if (p:ℕ)%3 = 1 then 1 else -1) =
        if P (Nat.count Nat.Prime p + 1) % 3 = 1 then 1 else -1
      rw [hq,if_neg hh]
    by_cases he : Alive (Nat.count Nat.Prime p + 1)
    · rw [hb,ht.2 _ hn he]
      simp [A,B,word,hp,h,he,h₂]
    simp [A,B,word,hp,h,he,hb,h₂]
  simp [A,B,hp,h]
  rcases (show Nat.count Nat.Prime p = 0 ∨ Nat.count Nat.Prime p = 1 by omega) with hh|hh
  · rw [hh,show P (0+1) = 2 by exact Nat.nth_prime_zero_eq_two] at hq
    rw [← hq]
    norm_num [beta]
  rw [hh,show P (1+1) = 3 by exact Nat.nth_prime_one_eq_three] at hq
  rw [← hq]
  norm_num [beta]

def G := LSeries (coef B)

lemma B_unit (n : ℕ) : |B n| ≤ 1 := by
  rw [abs_of_nonneg (bound_B n).1];exact (bound_B n).2

set_option maxHeartbeats 900000 in
lemma rod_series {τ : ℝ} (ht : Tone τ) {z : ℂ} (h : 1 < z.re) :
    (∑' p : Nat.Primes, rod p z) = F A z + τ * G z := by
  let v := fun n => LSeries.term (coef A) z n + (τ:ℂ) * LSeries.term (coef B) z n
  have h0 : Function.support v ⊆ {n : ℕ | n.Prime} := by
    intro n h₀
    by_contra hn
    change v n ≠ 0 at h₀
    change ¬n.Prime at hn
    simp [v,LSeries.term_def,coef,A,B,hn] at h₀
  have he : (fun p => rod p z) = fun p : Nat.Primes => v p := by
    funext p
    rw [rod,chi_eq,coef,splitting ht,Complex.ofReal_add,Complex.ofReal_mul,Complex.cpow_neg]
    simp only [v,LSeries.term_of_ne_zero p.prop.ne_zero,coef,div_eq_mul_inv]
    ring
  have ha : Summable (LSeries.term (coef A) z) := coef_sum bound_A h
  have hb : Summable (LSeries.term (coef B) z) := coef_sum B_unit h
  have hsub : (∑' p : Nat.Primes, v p) = ∑' n : ℕ, v n := tsum_subtype_eq_of_support_subset h0
  rw [he,hsub,F_coeff bound_A h]
  unfold v
  rw [ha.tsum_add (hb.mul_left (τ:ℂ)),tsum_mul_left]
  rfl

set_option maxHeartbeats 900000 in
lemma euler_start {τ : ℝ} (ht : Tone τ) {z : ℂ} (h : 1 < z.re) :
    L z ^ 2 = Z z * Complex.exp (2 * F A z + 2 * τ * G z + Remainder z) := by
  have hh : 1/2 < z.re := by linarith
  have hr : Summable (fun p => rod p z) := (dp_sum h).of_norm_bounded (fun p => rod_bound p z)
  have hl : Summable (fun p => lg (rod p z)) :=
    ((dp_sum h).mul_left 4).of_norm_bounded (fun p =>
      (lg_bound (rod_small p hh.le)).trans
        (mul_le_mul_of_nonneg_left (rod_bound p z) (by norm_num)))
  have he : Remainder z =
      2 * (∑' p : Nat.Primes, lg (rod p z)) - W z - 2 * (F A z + τ * G z) := by
    unfold Remainder rem W
    rw [((hl.mul_left 2).sub (W_sum hh)).tsum_sub (hr.mul_left 2),
      (hl.mul_left 2).tsum_sub (W_sum hh),tsum_mul_left,tsum_mul_left,rod_series ht h]
  have hχ : L z = Complex.exp (∑' p : Nat.Primes, lg (rod p z)) :=
    (χ.LFunction_eq_LSeries h).trans (χ.LSeries_eulerProduct_exp_log h).symm
  rw [he,hχ,←exp_W hh,←Complex.exp_add,←Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

end

/-! ### A local positivity argument: if a continuation crosses a real abscissa, so does absolute convergence -/

section

open scoped ComplexOrder

set_option maxHeartbeats 900000 in
lemma turn_ball {g : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ g (Metric.ball c r))
    (hp : ∀ n : ℕ, 0 ≤ (-1)^n * iteratedDeriv n g c)
    (hle : z ≤ c) (hz : z ∈ Metric.ball c r) : 0 ≤ g z := by
  have hm : Set.MapsTo (fun a : ℂ => -a) (Metric.ball (-c) r) (Metric.ball c r) := by
    intro a ha
    rw [Metric.mem_ball] at ha ⊢
    rw [dist_eq_norm,show -a - c = -(a - -c) by ring,norm_neg,←dist_eq_norm];exact ha
  have hh : DifferentiableOn ℂ (fun a => g (-a)) (Metric.ball (-c) r) :=
    hd.comp differentiable_neg.differentiableOn hm
  have ht (n : ℕ) : 0 ≤ iteratedDeriv n (fun a => g (-a)) (-c) := by
    simpa only [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul] using hp n
  simpa using (hh.nonneg_of_iteratedDeriv_nonneg ht (neg_le_neg hle)
    (by simpa [Metric.mem_ball] using hz))

def cut (n : ℕ) (k : ℕ) := if k < n then coef B k else 0

lemma cut_tail (n : ℕ) (z : ℂ) {k : ℕ} (hk : k ∉ range n) :
    LSeries.term (cut n) z k = 0 := by simp [LSeries.term_def,cut,show ¬k < n from fun h => hk (mem_range.mpr h)]

lemma cut_sum (n : ℕ) (z : ℂ) : LSeriesSummable (cut n) z :=
  summable_of_ne_finset_zero (s:=range n) (fun _ hk => cut_tail n z hk)

lemma cut_an (n : ℕ) (z : ℂ) : AnalyticAt ℂ (LSeries (cut n)) z :=
  LSeries_analyticOnNhd _ z ((cut_sum n (↑(z.re-1):ℂ)).abscissaOfAbsConv_le.trans_lt
    (by exact_mod_cast (show z.re - 1 < z.re by linarith)))

lemma B_pos : 0 ≤ coef B := fun n => Complex.zero_le_real.mpr (bound_B n).1

lemma tail_pos (n : ℕ) : 0 ≤ coef B - cut n := by
  intro k
  change 0 ≤ coef B k - cut n k
  unfold cut
  split <;> simp [show 0 ≤ coef B k from B_pos k]

lemma G_pos (s : ℝ) : 0 ≤ G s :=
  tsum_nonneg (fun n => LSeries.term_nonneg (a:=coef B) (B_pos n) s)

lemma B_term_re (s : ℝ) (n : ℕ) : ‖LSeries.term (coef B) s n‖ =
    (LSeries.term (coef B) s n).re := by
  have h := LSeries.term_nonneg (a:=coef B) (n:=n) (B_pos n) s
  rw [Complex.eq_re_of_ofReal_le h,Complex.norm_of_nonneg (Complex.nonneg_iff.mp h).1,
    Complex.ofReal_re]

set_option maxHeartbeats 900000 in
lemma cut_re (s : ℝ) (n : ℕ) :
    (LSeries (cut n) s).re = ∑ k ∈ range n, ‖LSeries.term (coef B) s k‖ := by
  rw [LSeries,tsum_eq_sum (s:=range n) (fun _ hk => cut_tail _ _ hk),Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [B_term_re]
  simp only [LSeries.term_def,cut,if_pos (mem_range.mp hi)]

set_option maxHeartbeats 900000 in
lemma cross_sum {g : ℂ → ℂ} {x y r : ℝ}
    (hd : DifferentiableOn ℂ g (Metric.ball (x:ℂ) r))
    (hx : LSeries.abscissaOfAbsConv (coef B) < x) (he : g =ᶠ[𝓝 (x:ℂ)] G)
    (hy : y ≤ x) (hr : (y:ℂ) ∈ Metric.ball (x:ℂ) r) : LSeriesSummable (coef B) y := by
  apply Summable.of_norm
  apply summable_of_sum_range_le (c:=(g y).re) (fun n => norm_nonneg _)
  intro n
  have hh : LSeries.abscissaOfAbsConv (coef B - cut n) < x := by
    apply lt_of_eq_of_lt (LSeries.abscissaOfAbsConv_congr' ?_) hx
    filter_upwards [eventually_ge_atTop n] with k hk
    simp [cut,not_lt.mpr hk]
  have ho : IsOpen {s : ℂ | LSeries.abscissaOfAbsConv (coef B) < s.re} := Complex.isOpen_re_gt_EReal _
  have h₁ : (g - LSeries (cut n)) =ᶠ[𝓝 (x:ℂ)] LSeries (coef B - cut n) := by
    filter_upwards [he,ho.mem_nhds (x:=(x:ℂ)) hx] with w hw hw'
    rw [Pi.sub_apply,LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re hw') (cut_sum n w),hw]
    rfl
  have hu : 0 ≤ g y - LSeries (cut n) y := by
    apply turn_ball (hd.sub (fun w _ => (cut_an n w).differentiableAt.differentiableWithinAt))
      _ (by exact_mod_cast hy) hr
    intro k
    rw [h₁.iteratedDeriv_eq k]
    exact LSeries.iteratedDeriv_alternating (tail_pos n) hh k
  rw [←cut_re]
  exact (Complex.le_def.mp (sub_nonneg.mp hu)).1

end

/-! ### The analytic quotient whose real logarithm extends the series G -/

section

def H (z : ℂ) :=
  L z ^ 2 / (Z z * Complex.exp (2 * F A z + Remainder z))

lemma H_an (ha : Growth A (1/2)) {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ H z := by
  exact ((L_smooth.analyticAt z).pow 2).div ((Z_an hz).mul
    (((analyticAt_const.mul (analytic_F ha (by norm_num) hz)).add (R_an hz)).cexp))
    (mul_ne_zero (Z_ne hz) (Complex.exp_ne_zero _))

set_option maxHeartbeats 900000 in
lemma H_ne {s : ℝ} (hs : 1/2 < s) : H s ≠ 0 := by
  obtain ⟨b,hb,he⟩ := L_pos (s:=s) (by linarith)
  unfold H
  rw [he]
  exact div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne'))
    (mul_ne_zero (Z_ne (by simpa using hs)) (Complex.exp_ne_zero _))

lemma G_an {z : ℂ} (hz : LSeries.abscissaOfAbsConv (coef B) < z.re) :
    AnalyticAt ℂ G z := LSeries_analyticOnNhd _ z hz

set_option maxHeartbeats 900000 in
lemma H_eq (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ)
    {b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hc : LSeries.abscissaOfAbsConv (coef B) ≤ b)
    {z : ℂ} (hz : b < z.re) :
    H z = Complex.exp (2 * τ * G z) := by
  refine hp_identity (g:=H) (h:=fun w => Complex.exp (2*τ*G w)) hb'
    (fun _ hw => H_an ha (hb.trans_lt hw)) (fun w hw =>
      (analyticAt_const.mul (G_an (z:=w) (hc.trans_lt (by exact_mod_cast hw)))).cexp)
    (fun w hw => ?_) hz
  have hh : 1/2 < w.re := by linarith
  rw [H,euler_start ht hw,div_eq_iff (mul_ne_zero (Z_ne hh) (Complex.exp_ne_zero _))]
  rw [mul_left_comm (Complex.exp _),←Complex.exp_add]
  ring_nf

set_option maxHeartbeats 900000 in
lemma H_slit (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ)
    {b : ℝ} (hb : 1/2 < b) (hb' : b ≤ 1) (hc : LSeries.abscissaOfAbsConv (coef B) ≤ b) :
    H b ∈ Complex.slitPlane := by
  have hu : Tendsto (fun x : ℝ => H x) (𝓝[>] b) (𝓝 (H b)) :=
    ((H_an ha (z:=(b:ℂ)) hb).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto _)).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ x : ℝ in 𝓝[>] b, 0 ≤ (H x).re := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [H_eq ha ht hb.le hb' hc (by simpa using hx),Complex.eq_re_of_ofReal_le (G_pos x)]
    have hx' : 2 * (τ:ℂ) * ((G x).re:ℂ) = (↑(2 * τ * (G x).re):ℂ) := by push_cast;rfl
    rw [hx',←Complex.ofReal_exp,Complex.ofReal_re]
    exact (Real.exp_pos _).le
  have hh := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hu) he
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (H b).im = 0
  · left;apply lt_of_le_of_ne hh
    exact fun he => H_ne hb (Complex.ext (by simpa using he.symm) him)
  exact Or.inr him

set_option maxHeartbeats 900000 in
lemma local_H_eq (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ)
    {b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hc : LSeries.abscissaOfAbsConv (coef B) ≤ b)
    {x : ℝ} (hx : b < x) :
    (fun z => (τ:ℂ)/2 * Complex.log (H z)) =ᶠ[𝓝 (x:ℂ)] G := by
  have hga := G_an (z:=(x:ℂ)) (hc.trans_lt (by simpa using hx))
  have Hc : ContinuousAt (fun z : ℂ => (2 * (τ:ℂ) * G z).im) (x:ℂ) :=
    Complex.continuous_im.continuousAt.comp (continuousAt_const.mul hga.continuousAt)
  have hzero : (2 * (τ:ℂ) * G x).im = 0 := by
    rw [Complex.eq_re_of_ofReal_le (G_pos x)];simp
  have hi := Hc.eventually (Ioo_mem_nhds (show -π < (2 * (τ:ℂ) * G x).im by rw [hzero];exact neg_lt_zero.mpr Real.pi_pos)
    (show (2 * (τ:ℂ) * G x).im < π by rw [hzero];exact Real.pi_pos))
  filter_upwards [hi,hp_nhds (z:=(x:ℂ)) hx] with z hz hz'
  rw [H_eq ha ht hb hb' hc hz',Complex.log_exp hz.1 hz.2.le]
  have hq : (τ:ℂ)^2=1 := by exact_mod_cast ht.sq
  linear_combination G z * hq

end

/-! ### Eliminating the possible abscissa obstruction -/

section

set_option maxHeartbeats 900000 in
lemma absG_le (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) :
    LSeries.abscissaOfAbsConv (coef B) ≤ ((1/2:ℝ):EReal) := by
  have h₁ : LSeries.abscissaOfAbsConv (coef B) ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ h => coef_sum B_unit h)
  cases he : LSeries.abscissaOfAbsConv (coef B) with
  | bot => exact bot_le
  | top => rw [he] at h₁;exact ((EReal.coe_lt_top 1).not_ge h₁).elim
  | coe b =>
    rw [he] at h₁
    have hb' : b ≤ 1 := by exact_mod_cast h₁
    by_contra! h
    have hb : 1/2 < b := by exact_mod_cast h
    let g := fun z => (τ:ℂ)/2 * Complex.log (H z)
    have hga : AnalyticAt ℂ g b :=
      analyticAt_const.mul ((H_an ha hb).clog (H_slit ha ht hb hb' he.le))
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hga.eventually_analyticAt
    let x := b + d / 4
    let y := b - d / 4
    have hx : b < x := by unfold x;linarith
    have hy : y < b := by unfold y;linarith
    have hm : Metric.ball (x:ℂ) (3*d/4) ⊆ Metric.ball (b:ℂ) d := by
      apply Metric.ball_subset_ball'
      rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hx.le)]
      unfold x;linarith
    have hv : (y:ℂ) ∈ Metric.ball (x:ℂ) (3*d/4) := by
      rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hy.trans hx).le)]
      unfold y x;linarith
    have hsum := cross_sum (g:=g) (fun w hw => (hd' (hm hw)).differentiableAt.differentiableWithinAt)
      (he.trans_lt (by exact_mod_cast hx)) (local_H_eq ha ht hb.le hb' he.le hx)
      (hy.trans hx).le hv
    exact (show (y:EReal) < b by exact_mod_cast hy).not_ge
      (he.symm.le.trans hsum.abscissaOfAbsConv_le)

lemma G_conv (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {z : ℂ}
    (hz : 1/2 < z.re) : LSeriesSummable (coef B) z :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((absG_le ha ht).trans_lt (by exact_mod_cast hz))

set_option maxHeartbeats 900000 in
lemma euler (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {z : ℂ} (hz : 1/2 < z.re) :
    L z ^ 2 = Z z * Complex.exp (2 * F A z + 2 * τ * G z + Remainder z) := by
  have he := H_eq ha ht le_rfl (by norm_num) (absG_le ha ht) hz
  rw [H,div_eq_iff (mul_ne_zero (Z_ne hz) (Complex.exp_ne_zero _))] at he
  rw [he,mul_left_comm (Complex.exp _),←Complex.exp_add]
  ring_nf

lemma L_ne (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {z : ℂ} (hz : 1/2 < z.re) :
    L z ≠ 0 := by
  intro h
  exact (mul_ne_zero (Z_ne hz) (Complex.exp_ne_zero _))
    ((euler ha ht hz).symm.trans (by simp [h]))

end

/-! ### Bounds on the real part of the deleted-prime transform -/

section

lemma G_real (s : ℝ) : ‖G s‖ = (G s).re := by
  rw [Complex.eq_re_of_ofReal_le (G_pos s),Complex.norm_of_nonneg (Complex.nonneg_iff.mp (G_pos s)).1,
    Complex.ofReal_re]

set_option maxHeartbeats 900000 in
lemma G_maj (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {s : ℝ} (hs : 1/2 < s)
    {z : ℂ} (hz : s ≤ z.re) : ‖G z‖ ≤ (G s).re := by
  have hh : Summable (LSeries.term (coef B) (s:ℂ)) := G_conv ha ht hs
  have hv : Summable (LSeries.term (coef B) z) := G_conv ha ht (hs.trans_le hz)
  have hd : (∑' n, ‖LSeries.term (coef B) s n‖) = (G s).re := by
    have he := Complex.reCLM.map_tsum hh
    simpa [G,LSeries,←B_term_re] using he.symm
  rw [←hd]
  exact hv.hasSum.norm_le_of_bounded hh.norm.hasSum
    (LSeries.norm_term_le_of_re_le_re _ (s:=(s:ℂ)) hz)

set_option maxHeartbeats 900000 in
lemma F_deep :
    ∃ K : ℝ, ∀ z : ℂ, 2 ≤ z.re → ‖F A z‖ ≤ K := by
  have hh : Summable (LSeries.term (coef A) 2) := coef_sum bound_A (by norm_num)
  refine ⟨∑' n, ‖LSeries.term (coef A) 2 n‖,fun z hz => ?_⟩
  have hz' : 1 < z.re := by linarith
  have hv : Summable (LSeries.term (coef A) z) := coef_sum bound_A hz'
  rw [F_coeff bound_A hz']
  exact hv.hasSum.norm_le_of_bounded hh.norm.hasSum
    (LSeries.norm_term_le_of_re_le_re _ (s:=2) (by simpa using hz))

set_option maxHeartbeats 900000 in
lemma log_id (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {z : ℂ} (hz : 1/2 < z.re) :
    2 * Real.log ‖L z‖ = Real.log ‖Z z‖ + (2*(F A z).re + 2*τ*(G z).re + (Remainder z).re) := by
  have hv := congrArg (fun v => Real.log ‖v‖) (euler ha ht hz)
  rw [norm_pow,Real.log_pow,norm_mul,Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (Z_ne hz)) (Real.exp_pos _).ne',Real.log_exp] at hv
  simpa [Complex.add_re,Complex.mul_re] using hv

set_option maxHeartbeats 900000 in
lemma F_vertical (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {σ : ℝ} (hs : 1/2 < σ) :
    ∃ K : ℝ, ∀ z : ℂ, σ ≤ z.re → (F A z).re ≤ K + Real.log (2*‖z‖) := by
  obtain ⟨U,hU⟩ := W_bound hs
  refine ⟨U + (G σ).re + Rcap,fun z hz => ?_⟩
  have hz' := hs.trans_le hz
  have hG : -(τ*(G z).re) ≤ (G σ).re := by
    apply (neg_le_abs _).trans
    rw [abs_mul,ht.1,one_mul]
    exact (Complex.abs_re_le_norm _).trans (G_maj ha ht hs hz)
  have he := log_id ha ht hz'
  rw [←exp_W hz',Complex.norm_exp,Real.log_exp] at he
  have hL := Real.log_le_log (norm_pos_iff.mpr (L_ne ha ht hz')) (L_bound hz'.le)
  have hW := (Complex.abs_re_le_norm _).trans (hU z hz)
  have hR := (Complex.abs_re_le_norm _).trans (R_bound hz'.le)
  linarith [(abs_le.mp hW).1,(abs_le.mp hR).1,abs_nonneg (W z).re,abs_nonneg (Remainder z).re]

end

/-! ### Borel–Carathéodory on a fixed-width vertical strip -/

section

def line (σ ξ : ℝ) : ℂ := σ + (↑(2*π*ξ):ℂ)*Complex.I

def freq (ξ : ℝ) := 1 + |ξ|

lemma line_re (σ ξ : ℝ) : (line σ ξ).re = σ := by simp [line]

lemma line_im (σ ξ : ℝ) : (line σ ξ).im = 2*π*ξ := by simp [line]

lemma freq_one (ξ : ℝ) : 1 ≤ freq ξ := le_add_of_nonneg_right (abs_nonneg _)

lemma freq_pos (ξ : ℝ) : 0 < freq ξ := zero_lt_one.trans_le (freq_one ξ)

set_option maxHeartbeats 900000 in
lemma line_high {σ : ℝ} (h : |σ| ≤ 2) (ξ : ℝ) : ‖line σ ξ‖ ≤ 8 * freq ξ := by
  unfold line freq
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [Real.pi_lt_four,abs_nonneg ξ]

set_option maxHeartbeats 900000 in
lemma line_low (ξ : ℝ) : freq ξ ≤ 3 * ‖line (51/100) ξ‖ := by
  have ha := Complex.re_le_norm (line (51/100) ξ)
  have hb := Complex.abs_im_le_norm (line (51/100) ξ)
  rw [line_re] at ha
  rw [line_im,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at hb
  unfold freq
  nlinarith [Real.pi_gt_three,abs_nonneg ξ]

set_option maxHeartbeats 900000 in
lemma log_freq {ξ u : ℝ} (hu : 0 < u) (hle : u ≤ 24 * freq ξ) :
    Real.log u ≤ 32 * freq ξ ^ (1/8 : ℝ) := by
  have hq := freq_pos ξ
  have hg := Real.one_le_rpow (freq_one ξ) (by norm_num : (0:ℝ) ≤ 1/8)
  have ht := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (1/8))
  rw [Real.log_rpow hq] at ht
  apply (Real.log_le_log hu hle).trans
  rw [Real.log_mul (by norm_num) hq.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]

set_option maxHeartbeats 900000 in
lemma F_line (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ξ : ℝ, ‖F A (line (51/100) ξ)‖ ≤ K * freq ξ ^ (1/8 : ℝ) := by
  obtain ⟨U,hU⟩ := F_vertical ha ht (σ:=101/200) (by norm_num)
  obtain ⟨V,hV⟩ := F_deep
  refine ⟨596 * (|U| + 32) + 597*|V|,by positivity,fun ξ => ?_⟩
  let q := freq ξ ^ (1/8 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow (freq_one ξ) (by norm_num)
  let M := (|U|+32) * q
  have hM : 0 < M := by unfold M;exact mul_pos (by positivity) (by linarith)
  let v := line 2 ξ
  let g := fun w => F A (v+w)
  let r : ℝ := 299/200
  have hv : v.re = 2 := line_re _ _
  have hd (w : ℂ) (hw : w ∈ Metric.ball 0 r) : 101/200 ≤ (v+w).re := by
    rw [Complex.add_re,hv]
    have h := mem_ball_zero_iff.mp hw
    unfold r at h
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro w hw
    exact ((smooth_F ha (by norm_num) (z:=v+w) (by linarith [hd w hw])).comp w
      ((differentiableAt_const v).add differentiableAt_id)).differentiableWithinAt
  have hp : Set.MapsTo g (Metric.ball 0 r) {w | w.re ≤ M} := by
    intro w hw
    apply (hU _ (hd w hw)).trans
    have hn : 0 < ‖v+w‖ := lt_of_lt_of_le (by linarith [hd w hw]) (Complex.re_le_norm _)
    have hu : 2*‖v+w‖ ≤ 24 * freq ξ := by
      have h := mem_ball_zero_iff.mp hw
      unfold r at h
      have h₀ : ‖v‖ ≤ 8 * freq ξ := line_high (by norm_num) _
      linarith [norm_add_le v w,freq_one ξ]
    apply (add_le_add (show U ≤ |U| * q from (le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hq)) (log_freq (by positivity) hu)).trans
    unfold M q;exact le_of_eq (by ring)
  let d : ℂ := ↑(-149/100:ℝ)
  have hd' : ‖d‖ = 149/100 := by norm_num [d]
  have he := Complex.borelCaratheodory hM hg hp (by unfold r;norm_num)
    (z:=d) (by rw [mem_ball_zero_iff,hd'];unfold r;norm_num)
  have hl : v+d = line (51/100) ξ := by unfold v d line;push_cast;ring
  have h₀ : ‖g 0‖ ≤ |V| * q := by
    simp only [g,add_zero]
    exact ((hV v hv.ge).trans (le_abs_self _)).trans
      (le_mul_of_one_le_right (abs_nonneg _) hq)
  rw [show g d = F A (line (51/100) ξ) by rw [←hl],hd'] at he
  change _ ≤ _ * q
  unfold r M at he
  norm_num at he
  linarith

end

/-! ### Plancherel for the integral transform via density of Schwartz functions -/

section

open scoped FourierTransform ComplexInnerProductSpace

lemma pair_schwartz {g : ℝ → ℂ} (hi : Integrable g) (q : SchwartzMap ℝ ℂ) :
    (∫ t, ⟪𝓕 g t, q t⟫) = ∫ t, ⟪g t, 𝓕⁻ q t⟫ := by
  simpa [SchwartzMap.fourierInv_coe] using!
    VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E:=ℂ))
      (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi q.integrable

set_option maxHeartbeats 900000 in
lemma pair_Lp {g : ℝ → ℂ} (hg : MemLp g 2) (q : SchwartzMap ℝ ℂ) :
    ⟪hg.toLp g, q.toLp 2 volume⟫ = ∫ t, ⟪g t,q t⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp,q.coeFn_toLp 2 volume] with t ht ht'
  rw [ht,ht']

set_option maxHeartbeats 900000 in
lemma Plancherel_lp {g : ℝ → ℂ} (hi : Integrable g) (hg : MemLp g 2) (hh : MemLp (𝓕 g) 2) :
    hh.toLp (𝓕 g) = 𝓕 (hg.toLp g) := by
  have aux (v : Lp ℂ 2 (volume : Measure ℝ)) :
      ⟪hh.toLp (𝓕 g),v⟫ = ⟪𝓕 (hg.toLp g),v⟫ := by
    apply DenseRange.induction_on (p:=fun w => ⟪hh.toLp (𝓕 g),w⟫ = ⟪𝓕 (hg.toLp g),w⟫)
      (SchwartzMap.denseRange_toLpCLM (p:=2) ENNReal.ofNat_ne_top) v
    · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    intro q
    change ⟪hh.toLp (𝓕 g), q.toLp 2 volume⟫ = ⟪𝓕 (hg.toLp g), q.toLp 2 volume⟫
    rw [pair_Lp hh,pair_schwartz hi,←pair_Lp hg,←SchwartzMap.toLp_fourierInv_eq]
    simpa using
      (Lp.inner_fourier_eq (hg.toLp g) (𝓕⁻ (q.toLp 2 volume))).symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left,aux,sub_self]

set_option maxHeartbeats 900000 in
lemma lp_norm_integral {g : ℝ → ℂ} (hg : MemLp g 2) :
    ‖hg.toLp g‖^2 = ∫ t, ‖g t‖^2 := by
  have hh : ⟪hg.toLp g,hg.toLp g⟫ = ∫ t, ⟪g t,g t⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with t ht
    rw [ht]
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hh

lemma Plancherel {g : ℝ → ℂ} (hi : Integrable g) (hg : MemLp g 2) (hh : MemLp (𝓕 g) 2) :
    (∫ t, ‖g t‖^2) = ∫ ξ, ‖𝓕 g ξ‖^2 := by
  rw [←lp_norm_integral hg,←lp_norm_integral hh,Plancherel_lp hi hg hh,Lp.norm_fourier_eq]

end

/-! ### Weighted translations and the Fourier integral -/

section

open scoped FourierTransform

def σ : ℝ := 51/100

def gap (h t : ℝ) : ℂ := ((S A (t+h):ℂ) - S A t) * Complex.exp (-(σ:ℂ)*t)

lemma gap_norm (h t : ℝ) : ‖gap h t‖ = |S A (t+h) - S A t| * Real.exp (-σ*t) := by
  rw [gap,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  simp

lemma gap_forms (h t : ℝ) (z : ℂ) :
    ((S A (t+h):ℂ) - S A t) * Complex.exp (-z*t) =
    Complex.exp (z*h) * f A z (t+h) - f A z t := by
  rw [f,f,mul_left_comm (Complex.exp _),←Complex.exp_add,sub_mul,Complex.ofReal_add,
    show z*h + -z*((t:ℂ)+h) = -z*t by ring]

lemma gap_int (ha : Growth A (1/2)) (h : ℝ) : Integrable (gap h) := by
  have hi := f_int ha (by norm_num) (z:=(σ:ℂ)) (by unfold σ;norm_num)
  unfold gap
  simp_rw [gap_forms]
  exact ((hi.comp_add_right h).const_mul _).sub hi

set_option maxHeartbeats 900000 in
lemma f_memLp (ha : Growth A (1/2)) : MemLp (f A (σ:ℂ)) 2 := by
  have hi := f_int ha (by norm_num) (z:=(σ:ℂ)) (by unfold σ;norm_num)
  obtain ⟨U,hU,hb⟩ := ha
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.const_mul U).mono' ((f_meas A (σ:ℂ)).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (f_bound hb hU.le (by norm_num) _ t).trans
  apply mul_le_of_le_one_right hU.le
  rcases lt_or_ge t 0 with ht|ht
  · simp [w,Set.indicator_of_notMem,not_le.mpr ht]
  rw [w,Set.indicator_of_mem (Set.mem_Ici.mpr ht),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by unfold σ;norm_num) ht

lemma gap_Lp (ha : Growth A (1/2)) (h : ℝ) : MemLp (gap h) 2 := by
  have hi := f_memLp ha
  unfold gap
  simp_rw [gap_forms]
  exact ((hi.comp_measurePreserving (measurePreserving_add_right volume h)).const_mul _).sub hi

set_option maxHeartbeats 900000 in
lemma gap_fourier (ha : Growth A (1/2)) (h ξ : ℝ) :
    𝓕 (gap h) ξ = (Complex.exp (line σ ξ * h)-1) * (∫ t : ℝ, f A (line σ ξ) t) := by
  let z := line σ ξ
  have hi := f_int ha (by norm_num) (z:=z) (by unfold z;rw [line_re];unfold σ;norm_num)
  rw [Real.fourier_real_eq_integral_exp_smul,sub_mul,one_mul]
  have hu := integral_add_right_eq_self (μ:=volume) (f A z) h
  conv_rhs => lhs;rhs;rw [←hu]
  rw [←integral_const_mul]
  rw [←integral_sub ((hi.comp_add_right h).const_mul _) hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [←gap_forms,gap,smul_eq_mul,mul_left_comm (Complex.exp _),←Complex.exp_add]
  unfold line
  push_cast
  ring_nf

end

/-! ### A summable majorant for squared translates in frequency space -/

section

open scoped FourierTransform

def shiftCap := (Real.exp 1 + 2)^2

set_option maxHeartbeats 900000 in
lemma norm_shift {z : ℂ} (hz : z.re ≤ 1) :
    ‖Complex.exp z - 1‖^2 ≤ shiftCap * Real.sqrt ‖z‖ := by
  rcases le_total ‖z‖ 1 with h|h
  · apply (pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_exp_sub_one_le h) 2).trans
    rw [mul_pow]
    apply mul_le_mul _ _ (sq_nonneg _) (by unfold shiftCap;positivity)
    · unfold shiftCap;nlinarith [Real.exp_pos 1]
    exact (pow_le_of_le_one (norm_nonneg _) h (by decide : 2 ≠ 0)).trans
      ((Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr (by nlinarith [norm_nonneg z]))
  apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ shiftCap by unfold shiftCap;positivity)
    (Real.one_le_sqrt.mpr h))
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,norm_one]
  linarith [Real.exp_le_exp.mpr hz]

set_option maxHeartbeats 900000 in
lemma mult_sq {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (ξ : ℝ) :
    ‖Complex.exp (line σ ξ * h) - 1‖^2 ≤ shiftCap * 3 * Real.sqrt h * Real.sqrt (freq ξ) := by
  have hl : (line σ ξ * h).re ≤ 1 := by
    rw [Complex.mul_re,line_re,Complex.ofReal_re,Complex.ofReal_im]
    unfold σ;linarith
  apply (norm_shift hl).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,
    Real.sqrt_mul (norm_nonneg _)]
  have hx : Real.sqrt ‖line σ ξ‖ ≤ 3 * Real.sqrt (freq ξ) := by
    have hq := freq_pos ξ
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt hq.le]
    exact ⟨by positivity,by linarith [line_high (show |σ| ≤ 2 by unfold σ;norm_num) ξ]⟩
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _))
    (show 0 ≤ shiftCap by unfold shiftCap;positivity)).trans
  exact le_of_eq (by ring)

lemma freq_algebra {u : ℝ} (hu : 0 < u) :
    (Real.sqrt u) * (u^(1/8:ℝ))^2 = u^(-5/4:ℝ) * u^2 := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hu.le,←Real.rpow_add hu,
    ←Real.rpow_natCast u 2,←Real.rpow_add hu]
  norm_num

set_option maxHeartbeats 900000 in
lemma fourier_sq (ha : Growth A (1/2)) {K : ℝ} (_hk : 0 < K)
    (hF : ∀ ξ : ℝ, ‖F A (line σ ξ)‖ ≤ K * freq ξ ^ (1/8 : ℝ))
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (ξ : ℝ) :
    ‖𝓕 (gap h) ξ‖^2 ≤ 27*shiftCap*K^2 * Real.sqrt h * freq ξ ^ (-5/4:ℝ) := by
  have hp := freq_pos ξ
  let z := line σ ξ
  have hm : ‖𝓕 (gap h) ξ‖ * freq ξ ≤ 3 * ‖Complex.exp (z*h) - 1‖ * ‖F A z‖ := by
    apply (mul_le_mul_of_nonneg_left (line_low ξ) (norm_nonneg _)).trans
    rw [gap_fourier ha,F,norm_mul,norm_mul]
    unfold z σ
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [←mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  rw [mul_pow,mul_pow]
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (mult_sq hh hh' ξ) (sq_nonneg 3))
    (pow_le_pow_left₀ (norm_nonneg _) (hF ξ) 2) (by positivity)
    (by unfold shiftCap;positivity)).trans
  rw [mul_pow, mul_assoc (27*shiftCap*K^2 * Real.sqrt h),←freq_algebra hp]
  exact le_of_eq (by ring)

end

/-! ### Square-integral control of all small logarithmic translates -/

section

open scoped FourierTransform

lemma measure_gap (ha : Growth A (1/2)) (h : ℝ) :
    Integrable (fun t => ‖gap h t‖^2) :=
  (memLp_two_iff_integrable_sq_norm (gap_int ha h).aestronglyMeasurable).mp (gap_Lp ha h)

def Energy (K : ℝ) : Prop :=
  0 < K ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → (∫ t, ‖gap h t‖^2) ≤ K * Real.sqrt h

set_option maxHeartbeats 900000 in
lemma energy (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) : ∃ K, Energy K := by
  obtain ⟨K,hk,hF⟩ := F_line ha ht
  let U := 27*shiftCap*K^2
  let J := fun ξ => freq ξ ^ (-5/4:ℝ)
  have hj : Integrable J := by
    have hh := integrable_one_add_norm (μ:=volume) (E:=ℝ) (r:=5/4) (by simp;norm_num)
    simpa [J,freq,Real.norm_eq_abs,neg_div] using hh
  refine ⟨|U * ∫ ξ, J ξ| + 1,by positivity,fun h hh hh' => ?_⟩
  have hc : Continuous (𝓕 (gap h)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (gap_int ha h)
  have hd := fourier_sq ha hk hF hh hh'
  have hv := hj.const_mul (U * Real.sqrt h)
  have hi : Integrable (fun ξ => ‖𝓕 (gap h) ξ‖^2) := by
    refine hv.mono' ((hc.norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hd ξ
  rw [Plancherel (gap_int ha h) (gap_Lp ha h)
    ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hi)]
  apply (integral_mono hi hv hd).trans
  rw [integral_const_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (lt_add_one _).le) (Real.sqrt_nonneg _)

end

/-! ### A mesh of possible shifts, and a cumulative length-plus-energy bound -/

section

def mesh (n : ℝ) := 1 / n^22

def offsets (N : ℕ) := range (2*N^4 + 1)

def loadAt (N : ℕ) (t : ℝ) := ∑ m ∈ offsets N, ‖gap (m * mesh N) t‖^2

def pot (N : ℕ) (i : ℕ) := (i:ℝ) * mesh N +
    4 * (N:ℝ)^24 * ∫ t in Set.Iic (Real.log i), loadAt N t

lemma load_int (ha : Growth A (1/2)) (N : ℕ) : Integrable (loadAt N) :=
  integrable_finsetSum _ (fun _ _ => measure_gap ha _)

lemma load_nonneg (N : ℕ) : 0 ≤ loadAt N := fun _ =>
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma pot_pos (N i : ℕ) : 0 ≤ pot N i :=
  add_nonneg (by unfold mesh;positivity)
    (mul_nonneg (by positivity) (integral_nonneg (load_nonneg N)))

set_option maxHeartbeats 900000 in
lemma pot_mono (ha : Growth A (1/2)) (N i j : ℕ)
    (hi : 0 < i) (hij : i ≤ j) :
    pot N i + ((j:ℝ) - i)*mesh N ≤ pot N j := by
  have hx : Real.log i ≤ Real.log j :=
    Real.log_le_log (by positivity) (by exact_mod_cast hij)
  have hti := setIntegral_mono_set (s:=Set.Iic (Real.log i)) (t:=Set.Iic (Real.log j))
    (load_int ha N).integrableOn (Eventually.of_forall (load_nonneg N))
    (Eventually.of_forall (Set.Iic_subset_Iic.mpr hx))
  unfold pot
  linarith [mul_le_mul_of_nonneg_left hti (show 0 ≤ 4*(N:ℝ)^24 by positivity)]

set_option maxHeartbeats 900000 in
lemma mesh_bound {n : ℝ} (hn : 32 ≤ n) : 0 < mesh n ∧ 2 * mesh n ≤ 1/2 := by
  have hp : 0 < n := by linarith
  have h : n ≤ n^22 := le_self_pow₀ (by linarith) (by decide)
  unfold mesh
  constructor
  · positivity
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 900000 in
lemma offset_bound {N m : ℕ} (hN : 32 ≤ (N:ℝ)) (hm : m ∈ offsets N) :
    (m:ℝ) * mesh N ≤ 1 ∧ Real.sqrt (m * mesh N) ≤ 2 / (N:ℝ)^9 := by
  have h0 : 0 < (N:ℝ) := by linarith
  have hm' : (m:ℝ) ≤ 2*N^4 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm)
  have h : (m:ℝ) * mesh N ≤ 2 / (N:ℝ)^18 := by
    apply (mul_le_mul_of_nonneg_right hm' (mesh_bound hN).1.le).trans
    unfold mesh;field_simp;exact le_rfl
  constructor
  · apply h.trans;rw [div_le_iff₀ (by positivity)];linarith [le_self_pow₀ (by linarith : 1 ≤ (N:ℝ)) (by decide : 18 ≠ 0)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,h.trans ?_⟩
  rw [div_pow,←pow_mul]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 900000 in
lemma load_total (ha : Growth A (1/2)) {K : ℝ} (hk : Energy K) {N : ℕ}
    (hN : 32 ≤ (N:ℝ)) : (∫ t, loadAt N t) ≤ 6*K/(N:ℝ)^5 := by
  have h0 : 0 < (N:ℝ) := by linarith
  have hm := (mesh_bound hN).1
  unfold loadAt
  rw [integral_finsetSum _ (fun _ _ => measure_gap ha _)]
  apply (sum_le_sum (g:=fun _ => K * (2/(N:ℝ)^9)) (fun i hi =>
    (hk.2 _ (by positivity) (offset_bound hN hi).1).trans
      (mul_le_mul_of_nonneg_left (offset_bound hN hi).2 hk.1.le))).trans
  rw [sum_const,nsmul_eq_mul,offsets,card_range]
  push_cast
  have hh : 2*(N:ℝ)^4+1 ≤ 3*(N:ℝ)^4 := by
    linarith [one_le_pow₀ (by linarith : 1 ≤ (N:ℝ)) (n:=4)]
  apply (mul_le_mul_of_nonneg_right hh (mul_nonneg hk.1.le (by positivity))).trans
  exact le_of_eq (by field_simp;ring)

set_option maxHeartbeats 900000 in
lemma pot_bound (ha : Growth A (1/2)) {K : ℝ} (hk : Energy K) {N i : ℕ}
    (hN : 32 ≤ (N:ℝ)) (hi : i ≤ N^41) :
    pot N i ≤ (1 + 24*K) * (N:ℝ)^19 := by
  have h0 : 0 < (N:ℝ) := by linarith
  unfold pot
  apply (add_le_add (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ (N:ℝ)^41 by exact_mod_cast hi)
      (mesh_bound hN).1.le)
    (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (load_int ha N) (Eventually.of_forall (load_nonneg N))).trans
        (load_total ha hk hN)) (by positivity))).trans
  unfold mesh
  exact le_of_eq (by field_simp;ring)

end

/-! ### Endpoint rounding on the logarithmic mesh -/

section

lemma slack {n : ℝ} (hn : 32 ≤ n) : 32*n^19 ≤ n^20 := by
  calc
    _ ≤ n*n^19 := mul_le_mul_of_nonneg_right hn (pow_nonneg (by linarith) _)
    _ = n^20 := by ring

set_option maxHeartbeats 900000 in
lemma logmesh {n l t : ℝ} (hn : 32 ≤ n) (hl : 0 < l) (hl' : l ≤ n^41)
    (ht : t ≤ Real.log l + 2*mesh n) : Real.exp t ≤ l + 4*n^19 := by
  have hm := mesh_bound hn
  have hp : 0 < n := by linarith
  have he : Real.exp (2*mesh n) ≤ 1 + 4*mesh n := by
    apply (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith : 2 * mesh n < 1)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hm.1,hm.2]
  apply (Real.exp_le_exp.mpr ht).trans
  rw [Real.exp_add,Real.exp_log hl]
  apply (mul_le_mul_of_nonneg_left he hl.le).trans
  rw [mul_add,mul_one]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_right hl' (by linarith : 0 ≤ 4*mesh n)).trans
  unfold mesh
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 900000 in
lemma close_D {n t : ℝ} {l : ℕ} (hn : 32 ≤ n) (hl : 0 < (l:ℝ)) (hl' : (l:ℝ) ≤ n^41)
    (ht : Real.log l ≤ t) (ht' : t ≤ Real.log l + 2*mesh n) :
    |S A t - D l| ≤ 5*n^19 := by
  rw [S,tally_A]
  have hi : l ≤ ⌊Real.exp t⌋₊ := Nat.le_floor ((Real.log_le_iff_le_exp hl).mp ht)
  apply (D_lipschitz (by omega : l ≤ ⌊Real.exp t⌋₊ + 1)).trans
  push_cast
  linarith [Nat.floor_le (Real.exp_pos t).le,logmesh hn hl hl' ht',
    one_le_pow₀ (by linarith : (1:ℝ) ≤ n) (n:=19)]

set_option maxHeartbeats 900000 in
lemma decay_bound {n t : ℝ} (hn : 32 ≤ n) (ht : Real.exp t ≤ n^41) :
    1 / n^21 ≤ Real.exp (-σ*t) := by
  have hp : 0 < n := by linarith
  rw [neg_mul,Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  rw [mul_comm,Real.exp_mul]
  apply (Real.rpow_le_rpow (Real.exp_pos _).le ht (show 0 ≤ σ by unfold σ;norm_num)).trans
  rw [←Real.rpow_natCast_mul hp.le,←Real.rpow_natCast n 21]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold σ;norm_num)

set_option maxHeartbeats 900000 in
lemma loground {N : ℕ} {i c : ℝ}
    (hN : 32 ≤ (N:ℝ)) (hi : 0 < i) (hi' : (N:ℝ)^40 ≤ 2*i)
    (hc : i ≤ c) (hc' : c - i ≤ (N:ℝ)^22) :
    ∃ m ∈ offsets N, Real.log c ≤ Real.log i + m * mesh N ∧
      Real.log i + m * mesh N ≤ Real.log c + mesh N := by
  have hp : 0 < (N:ℝ) := by linarith
  have hm := (mesh_bound hN).1
  have h₀ : 0 ≤ Real.log c - Real.log i := sub_nonneg.mpr (Real.log_le_log hi hc)
  let y := (Real.log c - Real.log i) / mesh N
  have hy : 0 ≤ y := div_nonneg h₀ hm.le
  have hy' : y ≤ 2 * (N:ℝ)^4 := by
    unfold y
    rw [div_le_iff₀ hm,←Real.log_div (hi.trans_le hc).ne' hi.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos (hi.trans_le hc) hi)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hi,add_mul,one_mul,←sub_le_iff_le_add]
    apply hc'.trans
    calc
      (N:ℝ)^22 = N^4 * mesh N * (N:ℝ)^40 := by unfold mesh;field_simp
      _ ≤ N^4 * mesh N * (2*i) :=
        mul_le_mul_of_nonneg_left hi' (by positivity)
      _ = _ := by ring
  refine ⟨⌈y⌉₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr (by push_cast;exact hy'))),?_,?_⟩
  · linarith [(div_le_iff₀ hm).mp (Nat.le_ceil y)]
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hy) hm
  rw [add_mul,one_mul,show y*mesh N = _ by unfold y;exact div_mul_cancel₀ _ hm.ne'] at hu
  linarith

end

/-! ### A large jump makes a whole window of shifts expensive -/

section

set_option maxHeartbeats 900000 in
lemma gap_window {N i c : ℕ} {t h : ℝ}
    (hN : 32 ≤ (N:ℝ)) (hi : 0 < (i:ℝ)) (hic : (i:ℝ) ≤ c)
    (hc : (c:ℝ) ≤ (N:ℝ)^41)
    (hj : (N:ℝ)^20 ≤ |D c - D i|) (ht : Real.log i ≤ t) (ht' : t ≤ Real.log i + mesh N)
    (hu : Real.log c ≤ Real.log i + h) (hu' : Real.log i + h ≤ Real.log c + mesh N)
    (hx : Real.exp t ≤ (N:ℝ)^41) :
    1/(4*(N:ℝ)^2) ≤ ‖gap h t‖^2 := by
  have hp : 0 < (N:ℝ) := by linarith
  have hm := (mesh_bound hN).1
  have h₁ := close_D hN hi (hic.trans hc) ht (by linarith)
  have h₂ := close_D (t:=t+h) hN (hi.trans_le hic) hc (by linarith) (by linarith)
  have hg : (N:ℝ)^20/2 ≤ |S A (t+h)-S A t| := by
    rcases le_abs.mp hj with hx|hx
    · apply le_trans _ (le_abs_self _)
      linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,slack hN]
    apply le_trans _ (neg_le_abs _)
    linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,slack hN]
  rw [gap_norm]
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hg (decay_bound hN hx) (by positivity) (abs_nonneg _)) 2)
  exact le_of_eq (by field_simp;ring)

set_option maxHeartbeats 900000 in
lemma load_window {N i c j : ℕ}
    (hN : 32 ≤ (N:ℝ)) (hi : 0 < (i:ℝ)) (hi' : (N:ℝ)^40 ≤ 2*i)
    (hic : (i:ℝ) ≤ c) (hc : (c:ℝ) ≤ j)
    (hj : (j:ℝ) ≤ (N:ℝ)^41)
    (hd : (N:ℝ)^20 ≤ |D c - D i|) (hlen : (j:ℝ) - i ≤ (N:ℝ)^22) :
    Real.log i + mesh N ≤ Real.log j ∧
      ∀ t ∈ Set.Ioc (Real.log i) (Real.log i + mesh N), 1/(4*(N:ℝ)^2) ≤ loadAt N t := by
  have hw : (N:ℝ)^20 ≤ (c:ℝ) - i :=
    hd.trans (D_lipschitz (by exact_mod_cast hic))
  have ht : Real.log i + mesh N ≤ Real.log j := by
    apply (Real.le_log_iff_exp_le (hi.trans_le (hic.trans hc))).mpr
    apply (logmesh hN hi (hic.trans (hc.trans hj)) (by linarith [(mesh_bound hN).1])).trans
    linarith [slack hN,show 0 ≤ (N:ℝ)^19 by positivity]
  refine ⟨ht,fun t ht' => ?_⟩
  obtain ⟨m,hm,hu,hu'⟩ := loground hN hi hi' hic (by linarith)
  have hx := ((Real.le_log_iff_exp_le (hi.trans_le (hic.trans hc))).mp (ht'.2.trans ht)).trans hj
  exact (gap_window hN hi hic (hc.trans hj) hd ht'.1.le ht'.2 hu hu' hx).trans
    (single_le_sum (f:=fun k : ℕ => ‖gap (k * mesh N) t‖^2) (fun _ _ => sq_nonneg _) hm)

end

/-! ### Each disjoint record interval costs at least one unit of the potential -/

section

set_option maxHeartbeats 900000 in
lemma pot_unit (ha : Growth A (1/2)) {N i j c : ℕ} (hN : 32 ≤ (N:ℝ))
    (hi : 0 < i) (hi' : N^40 ≤ 2*i) (hic : i ≤ c) (hc : c ≤ j) (hj : j ≤ N^41)
    (hd : (N:ℝ)^20 ≤ |D c - D i|) :
    pot N i + 1 ≤ pot N j := by
  have hm := (mesh_bound hN).1
  have hp : 0 < (N:ℝ) := by linarith
  rcases le_total ((N:ℝ)^22) ((j:ℝ) - i) with h|h
  · apply le_trans _ (pot_mono ha N i j hi (hic.trans hc))
    apply add_le_add_right
    rw [mesh,←mul_div_assoc,le_div_iff₀ (by positivity)]
    simpa using h
  have hi₀ : 0 < (i:ℝ) := by exact_mod_cast hi
  obtain ⟨hw,hl⟩ := load_window (N:=N) (i:=i) (j:=j) (c:=c) hN hi₀ (by exact_mod_cast hi')
    (by exact_mod_cast hic) (by exact_mod_cast hc) (by exact_mod_cast hj) hd h
  let v := Set.Ioc (Real.log i) (Real.log i + mesh N)
  have hsub : v ⊆ Set.Iic (Real.log j) \ Set.Iic (Real.log i) :=
    fun _ ht => ⟨ht.2.trans hw,not_le.mpr ht.1⟩
  have hlog : Real.log i ≤ Real.log j := by linarith
  have h₁ := setIntegral_mono_on (s:=v)
    (integrableOn_const (by unfold v;simp)) (load_int ha N).integrableOn measurableSet_Ioc hl
  have h₂ := setIntegral_mono_set (s:=v) (t:=Set.Iic (Real.log j) \ Set.Iic (Real.log i)) (load_int ha N).integrableOn
    (Eventually.of_forall (load_nonneg N)) (Eventually.of_forall hsub)
  have h₃ := h₁.trans h₂
  rw [setIntegral_const,setIntegral_sdiff measurableSet_Iic (load_int ha N).integrableOn
    (Set.Iic_subset_Iic.mpr hlog)] at h₃
  unfold v at h₃
  rw [Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left hm.le,smul_eq_mul] at h₃
  have hh := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*(N:ℝ)^24 by positivity)
  rw [show 4*(N:ℝ)^24 * (mesh N * (1/(4*(N:ℝ)^2))) = 1 by unfold mesh;field_simp] at hh
  have hj' : (i:ℝ) * mesh N ≤ (j:ℝ)*mesh N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hic.trans hc) hm.le
  unfold pot
  linarith

set_option maxHeartbeats 900000 in
lemma run_space (ha : Rows) {R H : ℕ} (he : Rising R) (hH : R ≤ H) (k : ℕ) :
    k * H ≤ x (H+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    have hu := grow ha he (r:=H+k) (by omega)
    omega

end

/-! ### Packing yields the strict power saving -/

section

set_option maxHeartbeats 900000 in
lemma packing (ha : Rows) {R : ℕ} (he : Rising R) {K : ℝ} (hk : Energy K)
    {N : ℕ} (hN : 32 ≤ (N:ℝ)) (hR : R ≤ N^20)
    (hx : x (2*N^20) ≤ N^41) : (N:ℝ) ≤ 3*(1+24*K) := by
  have h0 : 0 < (N:ℝ) := by linarith
  have hg := growth_half ha he
  let H := N^20
  let a := H + (H+1)/2
  have h3 : 3 ≤ H := by
    have hn : 32 ≤ N := by exact_mod_cast hN
    exact le_trans (by omega : 3 ≤ N) (Nat.le_self_pow (by decide) N)
  have hu (r : ℕ) (hr : a ≤ r) (hr' : r ≤ 2*H) :
      (r:ℝ) - a ≤ pot N (x r) := by
    induction r,hr using Nat.le_induction with
    | base => rw [sub_self];exact pot_pos _ _
    | succ r hr ih =>
      have hh : H ≤ r := by unfold a at hr;omega
      have hr₀ := hR.trans hh
      have h₀ : 0 < x r := (Nat.prime_nth_prime _).pos
      have h₁ : N^40 ≤ 2*x r := by
        have hspace := run_space ha he hR (r-H)
        rw [Nat.add_sub_of_le hh] at hspace
        calc
          _ = H * H := by unfold H;ring
          _ ≤ (2*(r-H))*H := Nat.mul_le_mul_right _ (by unfold a at hr;omega)
          _ = 2*((r-H)*H) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hspace
      have h₂ : x (r+1) ≤ N^41 :=
        (P_monotone (E_mono he (by omega : R ≤ r+1) hr')).trans hx
      obtain ⟨c,hc,hc',hD⟩ := jump ha he hr₀
      have h₃ : (N:ℝ)^20 ≤ |D c - D (x r)| := by
        rw [hD]
        exact (show (N:ℝ)^20 ≤ (r:ℝ) by exact_mod_cast hh).trans (by linarith)
      have h₄ := pot_unit hg hN h₀ h₁ hc.le hc' h₂ h₃
      push_cast
      linarith [ih (by omega)]
  have h₅ : (N:ℝ)^20 ≤ 3 * ((2*H:ℕ) - (a:ℝ)) := by
    have h : H + 3*a ≤ 3*(2*H) := by unfold a;omega
    have h' : (N:ℝ)^20 + 3*a ≤ 3*((2*H:ℕ):ℝ) := by exact_mod_cast h
    linarith
  have hv := hu (2*H) (by unfold a;omega) le_rfl
  have hb := pot_bound hg hk hN hx
  apply le_of_mul_le_mul_right _ (pow_pos h0 19)
  linarith

set_option maxHeartbeats 900000 in
lemma growth_gain (ha : Rows) {R : ℕ} (he : Rising R) : Growth A (20/41) := by
  obtain ⟨τ,hτ⟩ := one_tone ha
  obtain ⟨K,hk⟩ := energy (growth_half ha he) (τ:=τ) hτ
  have aux : ∀ᶠ N : ℕ in atTop, N^41 ≤ x (2*N^20) := by
    filter_upwards [eventually_ge_atTop 32,eventually_ge_atTop R,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (3*(1+24*K)))]
      with N hn hR hN
    by_contra! hx
    exact (not_le.mpr hN) (packing ha he hk (by exact_mod_cast hn)
      (hR.trans (Nat.le_self_pow (by decide) N)) hx.le)
  simpa using growth_A ha he 20 41 (by decide) (by decide) aux

end

/-! ### Regularizing the quotient at the critical line -/

section

set_option maxHeartbeats 900000 in
lemma dp_edge (p : Nat.Primes) : dp (3/7) p ≤ 3/4 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h : dp (3/7) p ^ 7 ≤ 1/8 := by
    rw [dp_pow,show (↑(7:ℕ):ℝ) * (3/7) = 3 by norm_num,dp,Real.rpow_neg (by positivity),
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hp 3)
  exact (pow_le_pow_iff_left₀ (dp_nonneg _ _) (by norm_num : (0:ℝ) ≤ 3/4)
    (by decide : 7 ≠ 0)).mp (h.trans (by norm_num))

set_option maxHeartbeats 900000 in
lemma R_edge {z : ℂ} (hz : 1/2 ≤ z.re) : AnalyticAt ℂ Remainder z := by
  have ho : IsOpen {s : ℂ | 3/7 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd (p : Nat.Primes) {y : ℂ} (hy : 3/7 < y.re) :
      ‖rod p y‖ ≤ dp (3/7) p := (rod_bound p y).trans (dp_anti p hy.le)
  have h₁ := ((dp_sum (σ:=9/7) (by norm_num)).mul_left 12)
  refine (Complex.differentiableOn_tsum_of_summable_norm (F:=fun p y => rem (rod p y)) h₁
    (fun p y (hy : 3/7 < y.re) =>
      (rem_analytic (rod_an p y) ((hd p hy).trans (dp_edge p))).differentiableAt.differentiableWithinAt)
    ho ?_).analyticAt (ho.mem_nhds (by show 3/7 < z.re;linarith))
  intro p y hy
  have hp := hd p hy
  apply (rem_bound (hp.trans (dp_edge p))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pow_le_pow_left₀ (norm_nonneg _) hp 3).trans
  rw [dp_pow];norm_num

def Z₁ (z : ℂ) := DirichletCharacter.LFunctionTrivChar₁ 3 (2*z)

lemma Z₁_eq {z : ℂ} (h : 2*z ≠ 1) : Z₁ z = (2*z-1)*Z z := by
  rw [Z₁,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h];rfl

set_option maxHeartbeats 900000 in
lemma Z₁_ne {z : ℂ} (hz : 1/2 ≤ z.re) : Z₁ z ≠ 0 := by
  by_cases h : 2*z = 1
  · rw [Z₁,h];exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 3
  rw [Z₁_eq h]
  exact mul_ne_zero (sub_ne_zero.mpr h)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1:DirichletCharacter ℂ 3)
      (.inr h) (by rw [Complex.mul_re];norm_num;linarith))

def den (z : ℂ) := Z₁ z * Complex.exp (2 * F A z + Remainder z)

def J (z : ℂ) := (2*z-1) / den z * L z^2

lemma den_ne {z : ℂ} (hz : 1/2 ≤ z.re) : den z ≠ 0 :=
  mul_ne_zero (Z₁_ne hz) (Complex.exp_ne_zero _)

set_option maxHeartbeats 900000 in
lemma den_diff (ha : Growth A (20/41)) {z : ℂ} (hz : 1/2 ≤ z.re) :
    DifferentiableAt ℂ den z := by
  have hF := smooth_F ha (by norm_num) (z:=z) (by linarith)
  have hR := (R_edge hz).differentiableAt
  have hZ : DifferentiableAt ℂ Z₁ z :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 3).differentiableAt.comp z
      (by fun_prop : DifferentiableAt ℂ (fun v => 2*v) z)
  exact hZ.mul (((differentiableAt_const _).mul hF).add hR).cexp

lemma J_eq {z : ℂ} (hz : 1/2 < z.re) : J z = H z := by
  rw [J,den,Z₁_eq (double_ne hz),H]
  have hn := sub_ne_zero.mpr (double_ne hz)
  have hZ := Z_ne hz
  field_simp

end

/-! ### A simple zero at 1/2 excludes double zeros elsewhere on that line -/

section

def half : ℂ := ↑(1/2:ℝ)

lemma half_re : half.re = 1/2 := rfl

lemma half_sub : 2*half-1 = 0 := by unfold half;norm_num

lemma J_half : J half = 0 := by rw [J,half_sub,zero_div,zero_mul]

set_option maxHeartbeats 900000 in
lemma J_simple (ha : Growth A (20/41)) :
    ∃ u : ℂ, u ≠ 0 ∧ HasDerivAt J u half := by
  have hz := half_re.ge
  have h₁ := (((hasDerivAt_id' half).const_mul 2).sub_const 1).div
    (den_diff ha hz).hasDerivAt (den_ne hz)
  have h₂ := h₁.mul ((L_smooth half).hasDerivAt.pow 2)
  obtain ⟨b,hb,hl⟩ := L_pos (s:=1/2) (by norm_num)
  have hL : L half ≠ 0 := hl.symm ▸ Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨_,?_,h₂⟩
  simp [half_sub,hL,den_ne hz]

set_option maxHeartbeats 900000 in
lemma J_double (ha : Growth A (20/41)) {z : ℂ} (hz : 1/2 ≤ z.re) (hL : L z = 0) :
    HasDerivAt J 0 z := by
  have h₁ := (((hasDerivAt_id' z).const_mul 2).sub_const 1).div
    (den_diff ha hz).hasDerivAt (den_ne hz)
  have h₂ := h₁.mul ((L_smooth z).hasDerivAt.pow 2)
  change HasDerivAt J _ z at h₂
  simpa [hL] using h₂

set_option maxHeartbeats 900000 in
lemma J_maj (ha : Growth A (1/2)) {τ : ℝ} (ht : Tone τ) {s : ℝ} (hs : 1/2 < s)
    {z : ℂ} (hz : s ≤ z.re) (h : ‖J s‖ ≤ 1) : ‖J s‖ ≤ ‖J z‖ := by
  have h0 (w : ℂ) (hw : 1/2 < w.re) :
      ‖J w‖ = Real.exp (2 * τ * (G w).re) := by
    rw [J_eq hw,H_eq ha ht le_rfl (by norm_num) (absG_le ha ht) hw,Complex.norm_exp]
    simp
  rw [h0 _ hs,Real.exp_le_one_iff] at h
  rw [h0 _ hs,h0 _ (hs.trans_le hz),Real.exp_le_exp]
  have hg : |τ*(G z).re| ≤ (G s).re := by
    rw [abs_mul,ht.1,one_mul];exact (Complex.abs_re_le_norm _).trans (G_maj ha ht hs hz)
  have he : |τ * (G s).re| = (G s).re := by
    rw [abs_mul,ht.1,one_mul,←G_real,abs_of_nonneg (norm_nonneg _)]
  rw [abs_of_nonpos (by linarith)] at he
  linarith [(abs_le.mp hg).1]

set_option maxHeartbeats 900000 in
lemma half_limit : Tendsto (fun d : ℝ => (d:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hd)

set_option maxHeartbeats 900000 in
lemma critical (ha : Rows) {R : ℕ} (he : Rising R) {z : ℂ} (hz : z.re = 1/2) : L z ≠ 0 := by
  intro hL
  have hg := growth_gain ha he
  obtain ⟨u,hu,du⟩ := J_simple hg
  obtain ⟨τ,hτ⟩ := one_tone ha
  have dz := J_double hg hz.ge hL
  have hh : ∀ᶠ d : ℝ in 𝓝[>] 0, ‖J (half+d)‖ < 1 := by
    have hh' : Tendsto (fun d : ℝ => half + (d:ℂ)) (𝓝[>] 0) (𝓝 half) := by
      simpa using (tendsto_const_nhds (x:=half)).add
        (half_limit.mono_right nhdsWithin_le_nhds)
    exact (du.continuousAt.tendsto.comp hh').norm.eventually (gt_mem_nhds (by rw [J_half];simp))
  have hc : ‖u‖ ≤ ‖(0:ℂ)‖ := by
    apply le_of_tendsto_of_tendsto (du.tendsto_slope_zero.norm.comp half_limit)
      (dz.tendsto_slope_zero.norm.comp half_limit)
    filter_upwards [hh,self_mem_nhdsWithin] with d hd hd'
    have hp : 0 < d := hd'
    simp only [Function.comp_apply,J_half,show J z = 0 by simp [J,hL],sub_zero,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh' : half + (d:ℂ) = ↑(1/2+d:ℝ) := by rw [Complex.ofReal_add];rfl
    rw [hh'] at hd ⊢
    exact J_maj (growth_half ha he) (τ:=τ) hτ (by linarith)
      (by rw [Complex.add_re,hz,Complex.ofReal_re]) hd.le
  exact hu (norm_eq_zero.mp (le_antisymm (by simpa using hc) (norm_nonneg _)))

set_option maxHeartbeats 900000 in
lemma right_nonzero (ha : Rows) {R : ℕ} (he : Rising R) {z : ℂ}
    (hz : 1/2 ≤ z.re) : L z ≠ 0 := by
  rcases hz.eq_or_lt with hz|hz
  · exact critical ha he hz.symm
  obtain ⟨τ,hτ⟩ := one_tone ha
  exact L_ne (growth_half ha he) (τ:=τ) hτ hz

end

/-! ### Primitivity, reflection and the completed L-function -/

section

def completed := DirichletCharacter.completedLFunction χ

lemma completed_diff : Differentiable ℂ completed :=
  DirichletCharacter.differentiable_completedLFunction chi_ne

lemma primitive : χ.IsPrimitive := by
  have h₁ : χ.conductor ≠ 1 := fun he =>
    chi_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he)
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left h₁

lemma completed_div (z : ℂ) : L z = completed z / Complex.Gammaℝ (z+1) := by
  have ho : χ.Odd := chi_minus
  rw [L,χ.LFunction_eq_completed_div_gammaFactor z (.inr (by decide)),ho.gammaFactor_def]
  rfl

lemma completed_eq {z : ℂ} (h : L z ≠ 0) :
    completed z = L z * Complex.Gammaℝ (z+1) := by
  exact ((eq_div_iff (fun he => h ((completed_div z).trans (by simp [he])))).mp
    (completed_div z)).symm

lemma completed_ne {z : ℂ} (h : L z ≠ 0) : completed z ≠ 0 :=
  fun he => h ((completed_div z).trans (by simp [he]))

lemma reflect_aux (z : ℂ) :
    completed (1-z) = (3:ℂ)^(z-1/2) * χ.rootNumber * completed z := by
  simpa [completed,chi_inv] using primitive.completedLFunction_one_sub z

set_option maxHeartbeats 900000 in
lemma unit_root : χ.rootNumber = 1 := by
  obtain ⟨b,hb,he⟩ := L_pos (s:=1/2) (by norm_num)
  have hn : L half ≠ 0 := he.symm ▸ Complex.ofReal_ne_zero.mpr hb.ne'
  have hf := reflect_aux half
  rw [show 1-half=half by unfold half;push_cast;ring,
    show half - 1 / 2 = 0 by unfold half;push_cast;ring,Complex.cpow_zero,one_mul] at hf
  exact mul_right_cancel₀ (completed_ne hn) (hf.symm.trans (one_mul _).symm)

lemma reflect (z : ℂ) :
    completed z = (3:ℂ)^(1/2-z) * completed (1-z) := by
  simpa only [sub_sub_cancel,unit_root,mul_one,show 1-z-1/2 = 1/2-z by ring]
    using reflect_aux (1-z)

set_option maxHeartbeats 900000 in
lemma completed_full (ha : Rows) {R : ℕ} (he : Rising R) (z : ℂ) : completed z ≠ 0 := by
  rcases le_total (1/2) z.re with h|h
  · exact completed_ne (right_nonzero ha he h)
  rw [reflect]
  exact mul_ne_zero (by simp [Complex.cpow_eq_zero_iff])
    (completed_ne (right_nonzero ha he (by simp;linarith)))

end

/-! ### An elementary gamma estimate -/

section

set_option maxHeartbeats 900000 in
lemma gamma_real {q : ℂ} (hq : 0 < q.re) : ‖Complex.Gamma q‖ ≤ Real.Gamma q.re := by
  rw [Complex.Gamma_eq_integral hq,Complex.GammaIntegral,Real.Gamma_eq_integral hq]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hq)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

set_option maxHeartbeats 900000 in
lemma gamma_shift {u : ℝ} (hu : 1/2 ≤ u) :
    Real.Gamma u ≤ 4 * Real.Gamma (u+2) := by
  have hu' : 0 < u := by linarith
  rw [show u+2=u+1+1 by ring,Real.Gamma_add_one (by positivity : u+1 ≠ 0),
    Real.Gamma_add_one hu'.ne']
  have hx : 1 ≤ 4*(u+1)*u := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hx (Real.Gamma_pos_of_pos hu').le]

set_option maxHeartbeats 900000 in
lemma factorial_bound {R : ℝ} (hR : 2 ≤ R) {m : ℕ} (hm : 0 < (m:ℝ))
    (hm' : (m:ℝ) ≤ 6*R^2) :
    (m.factorial:ℝ) ≤ Real.exp (48*R^3) := by
  have hp : 0 < R := by linarith
  have hl : Real.log m ≤ 8 * R := by
    apply (Real.log_le_log hm (by nlinarith : (m:ℝ) ≤ (4*R)^2)).trans
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_self (x:=4*R) (by positivity)]
  apply le_trans (show (m.factorial:ℝ) ≤ (m:ℝ)^m by exact_mod_cast Nat.factorial_le_pow m)
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left hl hm.le,
    mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 8*R)]

set_option maxHeartbeats 900000 in
lemma gamma_bound {R : ℝ} (hR : 2 ≤ R) {z : ℂ} (hz : 1/2 ≤ z.re)
    (hn : ‖z‖ ≤ 4*R^2) : ‖Complex.Gammaℝ (z+1)‖ ≤ 4 * Real.exp (48*R^3) := by
  let q := (z+1)/2
  let m := ⌈4*R^2⌉₊ + 2
  have hR' : 4 ≤ R^2 := by nlinarith
  have hq : q.re = (z.re+1)/2 := by unfold q;simp
  have he : 1/2 ≤ q.re := by linarith
  have hp : 0 < q.re := by linarith
  have hm : 0 < (m:ℝ) := by unfold m;positivity
  have hm' : (m:ℝ) ≤ 6*R^2 := by
    unfold m;push_cast;linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4*R^2)]
  have hu : q.re+2 ≤ m+ (1:ℝ) := by
    unfold m;push_cast;linarith [Complex.re_le_norm z,Nat.le_ceil (4*R^2)]
  have hγ := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (Set.mem_Ici.mpr (by linarith : 2 ≤ q.re+2))
    (Set.mem_Ici.mpr (by linarith : 2 ≤ (m:ℝ)+1)) hu
  rw [Real.Gamma_nat_eq_factorial] at hγ
  rw [Complex.Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    neg_div,Complex.neg_re]
  apply (mul_le_of_le_one_left (norm_nonneg _) (show π ^ (-q.re) ≤ 1 from
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith))).trans
  apply (gamma_real hp).trans
  exact (gamma_shift he).trans (mul_le_mul_of_nonneg_left
    (hγ.trans (factorial_bound hR hm hm')) (by norm_num))

end

/-! ### Subquadratic growth of the logarithm's real part -/

section

set_option maxHeartbeats 900000 in
lemma comp_bound_right {R : ℝ} (hR : 2 ≤ R) {z : ℂ} (hz : 1/2 ≤ z.re)
    (hn : ‖z‖ ≤ 4*R^2) (hL : L z ≠ 0) :
    ‖completed z‖ ≤ Real.exp (80*R^3) := by
  rw [completed_eq hL,norm_mul]
  have hp : 0 < R := by linarith
  have hv : R^2 ≤ R^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg R)]
  apply (mul_le_mul ((L_bound hz).trans (by linarith : 2 * ‖z‖ ≤ 8*R^2))
    (gamma_bound hR hz hn) (norm_nonneg _) (by positivity)).trans
  rw [←mul_assoc,show 80*R^3=32*R^3+48*R^3 by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (32*R^3)])
    (Real.exp_pos _).le

set_option maxHeartbeats 900000 in
lemma comp_bound (ha : Rows) {B₀ : ℕ} (he : Rising B₀)
    {R : ℝ} (hR : 2 ≤ R) {z : ℂ} (hn : ‖z‖ ≤ 3*R^2) :
    ‖completed z‖ ≤ Real.exp (100*R^3) := by
  have hp : 0 < R := by linarith
  have hv : R^2 ≤ R^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg R)]
  rcases le_total (1/2) z.re with hz|hz
  · apply (comp_bound_right hR hz (by nlinarith) (right_nonzero ha he hz)).trans
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hh : 1/2 ≤ (1-z).re := by simp;linarith
  have h' : ‖1-z‖ ≤ 4 * R^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one];nlinarith
  have hx : (1/(2:ℂ)-z).re ≤ 4*R^2 := by
    rw [Complex.sub_re];norm_num
    nlinarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have h4 : ‖(3:ℂ)^(1/2-z)‖ ≤ Real.exp (20*R^3) := by
    rw [show (3:ℂ) = (↑(3:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<3),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),Real.exp_le_exp]
    apply (mul_le_mul_of_nonneg_left hx (Real.log_nonneg (by norm_num))).trans
    nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_self (by norm_num : (0:ℝ)≤3))
      (show 0 ≤ 4*R^2 by positivity)]
  rw [reflect,norm_mul,show 100*R^3=20*R^3+80*R^3 by ring, Real.exp_add]
  exact mul_le_mul h4 (comp_bound_right hR hh h' (right_nonzero ha he hh)) (norm_nonneg _)
    (Real.exp_pos _).le

set_option maxHeartbeats 900000 in
lemma log_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hn : ∀ z, g z ≠ 0) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ z, g z = Complex.exp (u z) := by
  obtain ⟨v,hv⟩ := (hg.deriv.div hg hn).isExactOn_univ
  have hv' (z : ℂ) : HasDerivAt v (deriv g z / g z) z := hv z (Set.mem_univ _)
  have hvd : Differentiable ℂ v := fun z => (hv' z).differentiableAt
  let b : ℂ → ℂ := fun z => g z * Complex.exp (-v z)
  have hb (z : ℂ) : HasDerivAt b 0 z := by
    have h := (hg z).hasDerivAt.mul (hv' z).neg.cexp
    have hp : deriv g z * Complex.exp (-v z) +
        g z * (Complex.exp (-v z) * -(deriv g z / g z)) = 0 := by
      have := hn z
      field_simp;ring
    simp only [Pi.neg_apply,hp] at h
    exact h
  have he := is_const_of_deriv_eq_zero (f:=b) (𝕜:=ℂ) (fun z => (hb z).differentiableAt)
    (fun z => (hb z).deriv)
  have h0 : b 0 ≠ 0 := mul_ne_zero (hn _) (Complex.exp_ne_zero _)
  refine ⟨fun z => Complex.log (b 0) + v z, (differentiable_const _).add hvd,fun z => ?_⟩
  rw [Complex.exp_add,Complex.exp_log h0,he 0 z]
  unfold b
  rw [mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

end

/-! ### Cauchy's estimate forces a constant two-step ratio -/

section

def Gentle (u : ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 2 ≤ R → ∀ z : ℂ, ‖z‖ ≤ 3*R^2 → (u z).re ≤ 100*R^3

set_option maxHeartbeats 900000 in
lemma gentle_log (ha : Rows) {B₀ : ℕ} (he : Rising B₀) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ Gentle u ∧ ∀ z, completed z = Complex.exp (u z) := by
  obtain ⟨u,hu,he'⟩ := log_entire completed_diff (completed_full ha he)
  refine ⟨u,hu,fun R hR z hz => ?_,he'⟩
  have h := comp_bound ha he hR hz
  rwa [he',Complex.norm_exp,Real.exp_le_exp] at h

set_option maxHeartbeats 900000 in
lemma gentle_circle {u : ℂ → ℂ} (hu : Differentiable ℂ u) (hg : Gentle u)
    {a : ℂ} {R : ℝ} (hR : 2 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖u a‖ ≤ R) :
    ‖iteratedDeriv 2 u a‖ ≤ 406 / R := by
  have hp : 0 < R := by linarith
  have hv : R ≤ R^2 := by nlinarith
  have hv' : R ≤ R^3 := hv.trans (by nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg R)])
  let q := fun z : ℂ => u (a+z)
  have hq : Differentiable ℂ q := hu.comp ((differentiable_const a).add differentiable_id)
  have hm : Set.MapsTo q (Metric.ball 0 (2*R^2)) {z | z.re ≤ 100 * R^3} := by
    intro z hz
    have hl := mem_ball_zero_iff.mp hz
    exact hg R hR (a+z) ((norm_add_le _ _).trans (by linarith))
  have hc : ∀ z ∈ Metric.sphere (0:ℂ) (R^2), ‖q z‖ ≤ 203 * R^3 := by
    intro z hz
    have hz' : ‖z‖ = R^2 := by simpa [Metric.mem_sphere] using hz
    have he := Complex.borelCaratheodory (by positivity) hq.differentiableOn hm
      (by positivity) (z:=z) (by rw [mem_ball_zero_iff,hz'];nlinarith)
    rw [hz',show q 0 = u a by simp [q],show 2*R^2-R^2 = R^2 by ring] at he
    apply he.trans
    rw [mul_div_cancel_right₀ _ (by positivity : R^2 ≠ 0),show 2*R^2 + R^2 = 3*R^2 by ring,
      ←mul_assoc ‖u a‖ 3,mul_div_cancel_right₀ _ (by positivity : R^2 ≠ 0)]
    linarith
  have hx := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by positivity : 0 < R^2) hq.diffContOnCl hc
  unfold q at hx
  simp only [iteratedDeriv_comp_const_add,add_zero] at hx
  apply hx.trans
  exact le_of_eq (by norm_num [Nat.factorial];field_simp;ring)

set_option maxHeartbeats 900000 in
lemma affine_log {u : ℂ → ℂ} (hu : Differentiable ℂ u) (hg : Gentle u) :
    ∀ a : ℂ, deriv (deriv u) a = 0 := by
  intro a
  suffices h : iteratedDeriv 2 u a = 0 by
    rw [show 2 = 0+1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero] at h
    exact h
  by_contra hn
  let s := ‖iteratedDeriv 2 u a‖
  have hs : 0 < s := norm_pos_iff.mpr hn
  let R := 3 + ‖a‖ + ‖u a‖ + 406/s
  have hv : 0 ≤ 406/s := by positivity
  have hr : 2 ≤ R := by unfold R;linarith [norm_nonneg a,norm_nonneg (u a)]
  have hr' : 406/s < R := by unfold R;linarith [norm_nonneg a,norm_nonneg (u a)]
  have he := gentle_circle hu hg (a:=a) hr (by unfold R;linarith [norm_nonneg (u a)])
    (by unfold R;linarith [norm_nonneg a])
  exact (not_le.mpr ((div_lt_iff₀ hs).mp hr'))
    (by rw [mul_comm];exact (le_div_iff₀ (by linarith : 0 < R)).mp he)

set_option maxHeartbeats 900000 in
lemma ratio_const (ha : Rows) {B₀ : ℕ} (he : Rising B₀) :
    ∃ r : ℂ, ∀ z : ℂ, completed (z+2) = r * completed z := by
  obtain ⟨u,hu,hg,he'⟩ := gentle_log ha he
  have hd := is_const_of_deriv_eq_zero hu.deriv (affine_log hu hg)
  let p := fun z => u (z+2) - u z
  have hp (z : ℂ) : HasDerivAt p 0 z := by
    have h := (((hu (z+2)).hasDerivAt).comp z ((hasDerivAt_id' z).add_const 2)).sub
      ((hu z).hasDerivAt)
    simpa only [mul_one,hd (z+2) z,sub_self] using! h
  have hx := is_const_of_deriv_eq_zero (f:=p) (𝕜:=ℂ) (fun z => (hp z).differentiableAt)
    (fun z => (hp z).deriv)
  refine ⟨Complex.exp (p 0),fun z => ?_⟩
  rw [he',he',hx 0 z,←Complex.exp_add]
  simp [p]

end

/-! ### The gamma recurrence contradicts this ratio -/

section

set_option maxHeartbeats 900000 in
lemma L_deep :
    ∃ K : ℝ, ∀ z : ℂ, 2 ≤ z.re → Real.exp (-K) ≤ ‖L z‖ ∧ ‖L z‖ ≤ Real.exp K := by
  let K := ∑' p : Nat.Primes, 4 * dp 2 p
  refine ⟨K,fun z hz => ?_⟩
  let P := fun p : Nat.Primes => lg (rod p z)
  have hs := (dp_sum (by norm_num : (1:ℝ)<2)).mul_left 4
  have he (p : Nat.Primes) : ‖P p‖ ≤ 4 * dp 2 p := by
    exact (lg_bound (rod_small p (by linarith : 1/2 ≤ z.re))).trans
      (mul_le_mul_of_nonneg_left ((rod_bound p z).trans (dp_anti p hz)) (by norm_num))
  have hb : ‖∑' p, P p‖ ≤ K := (hs.of_norm_bounded he).hasSum.norm_le_of_bounded hs.hasSum he
  have hx : 1 < z.re := by linarith
  have hχ : L z = Complex.exp (∑' p, P p) :=
    (χ.LFunction_eq_LSeries hx).trans (χ.LSeries_eulerProduct_exp_log hx).symm
  rw [hχ,Complex.norm_exp,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp ((Complex.abs_re_le_norm _).trans hb)

set_option maxHeartbeats 900000 in
lemma no_growth (ha : Rows) {R : ℕ} (he : Rising R) : False := by
  obtain ⟨r,hr⟩ := ratio_const ha he
  obtain ⟨K,hK⟩ := L_deep
  let x := 2 + ‖r‖ * Real.exp K * 2 * π / Real.exp (-K)
  have hx : 2 ≤ x := le_add_of_nonneg_right (by positivity)
  have hq : x+1 > ‖r‖ * Real.exp K * 2 * π / Real.exp (-K) := by unfold x;linarith
  have hz : 2 ≤ (x:ℂ).re := hx
  have hw : 2 ≤ ((x:ℂ)+2).re := by simp;linarith
  have hL := right_nonzero ha he (z:=(x:ℂ)) (by linarith)
  have hL' := right_nonzero ha he (z:=(x:ℂ)+2) (by linarith)
  have hγ : Complex.Gammaℝ (x+1) ≠ 0 :=
    fun hh => hL ((completed_div _).trans (by simp [hh]))
  have hu : (x:ℂ)+1 ≠ 0 := fun hh => by
    apply_fun Complex.re at hh
    simp at hh;linarith
  have hv := hr x
  rw [completed_eq hL',completed_eq hL,
    show (x:ℂ)+2+1=x+1+2 by ring,Complex.Gammaℝ_add_two hu] at hv
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh : L (x+2) * (x+1) = r*L x*2*π := by
    field_simp at hv
    linear_combination hv
  have hh' := congrArg (fun u => ‖u‖) hh
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,show (x:ℂ)+1 = ↑(x+1:ℝ) by push_cast;rfl,
    abs_of_pos (show 0 < x+1 by linarith)] at hh'
  have h₀ := mul_le_mul_of_nonneg_right (hK _ hw).1 (by linarith : 0 ≤ x+1)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hK _ hz).2 (norm_nonneg r)) (by norm_num : (0:ℝ)≤2))
    Real.pi_pos.le
  linarith [(div_lt_iff₀ (Real.exp_pos (-K))).mp hq]

set_option maxHeartbeats 900000 in
lemma no_rise : ¬ (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → OMA.S_oeis_a379402.A n k < OMA.S_oeis_a379402.A (n + 1) k) := by
  intro h
  obtain ⟨R,hR,hu⟩ := h 1 le_rfl
  have he : Rising R := by
    refine ⟨hR,fun r hr => ?_⟩
    exact hu (r+1) (by omega)
  exact no_growth (all_rows he) he

end

end

end PrimeRun3

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379402.main) := PrimeRun3.no_rise
