import FormalConjectures.OEIS.«262403»
import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Factorization

/-! The dyadic estimate through dyadic_sum below is from @heavydawson,
open-math-agents PR #175295, reductions/OeisA262403.conjecture_4.R1.H2.R1.lean.
The positive/negative strip observations also appear in @ahendricksjm notes #691395 and #702950. Here the denominator of the first strip bounds the start of the second independently of its length, and exact cancellation reconstructs the stated exception. -/
namespace OMA.R_OeisA262403_conjecture_4_R2
open Finset OeisA262403

private theorem count_monotone : Monotone primeCountTriangular := by
  intro i j hij
  unfold primeCountTriangular
  apply Nat.monotone_primeCounting
  change i * (i + 1) / 2 ≤ j * (j + 1) / 2
  exact Nat.div_le_div_right (Nat.mul_le_mul hij (by omega))

private theorem choose_upper {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.primeCounting (2 * n) := by
  let B := n.centralBinom
  have sub : B.primeFactors ⊆ Nat.primesLE (2 * n) := by
    intro p hp
    have ppos : 0 < B.factorization p := by
      rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_two_mul_of_factorization_centralBinom_pos ppos,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∏ p ∈ B.primeFactors, p ^ B.factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne'
    _ ≤ ∏ _ ∈ B.primeFactors, 2 * n := by
      exact prod_le_prod' (fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2 * n))
    _ = (2 * n) ^ B.primeFactors.card := by simp
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by omega)
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card sub

private theorem exponent_small (t : ℕ) : t + 7 ≤ (2 : ℕ) ^ (t + 3) := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
      omega

private theorem prime_count_power (d : ℕ) (hd : 7 ≤ d) :
    15 * (2 : ℕ) ^ (d - 4) ≤ d * Nat.primeCounting (2 ^ d) := by
  let n := (2 : ℕ) ^ (d - 1)
  have nbig : 4 ≤ n := by
    change 2 ^ 2 ≤ (2 : ℕ) ^ (d - 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2 * n = (2 : ℕ) ^ d := by
    dsimp [n]
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have bound := (Nat.four_pow_lt_mul_centralBinom n nbig).trans_le
    (Nat.mul_le_mul_left n (choose_upper (by omega : 0 < n)))
  rw [eq] at bound
  have exp : (2 : ℕ) ^ (2 * n) < (2 : ℕ) ^ (d - 1 + d * Nat.primeCounting (2 ^ d)) := by
    rw [pow_add, pow_mul, pow_mul]
    rw [show (2 : ℕ) ^ 2 = 4 by rfl]
    exact bound
  have degrees := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp exp
  have dSmall : d ≤ 2 ^ (d - 4) := by
    simpa only [show d - 7 + 7 = d by omega, show d - 7 + 3 = d - 4 by omega]
      using exponent_small (d - 7)
  have extend : (2 : ℕ) ^ d = 16 * 2 ^ (d - 4) := by
    nth_rewrite 1 [show d = 4 + (d - 4) by omega]
    rw [pow_add]
    rfl
  rw [eq] at degrees
  have large : 16 * 2 ^ (d - 4) < d - 1 + d * Nat.primeCounting (2 ^ d) :=
    extend.symm.trans_lt degrees
  omega

private theorem at_power_triangular {j n : ℕ} (j6 : 6 ≤ j) (lo : 2 ^ j ≤ n) :
    2 ^ (2 * j - 1) ≤ Nat.triangular n := by
  change (2 : ℕ) ^ (2 * j - 1) ≤ n * (n + 1) / 2
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [← pow_succ, show 2 * j - 1 + 1 = j + j by omega, pow_add]
  exact Nat.mul_le_mul lo (lo.trans (Nat.le_succ _))

private theorem reciprocal_dyadic {j n : ℕ} (j6 : 6 ≤ j) (lo : 2 ^ j ≤ n) :
    (primeCountTriangular n : ℚ)⁻¹ ≤ (2 * (j : ℚ) - 1) / (15 * (2 : ℚ) ^ (2 * j - 5)) := by
  have count := (prime_count_power (2 * j - 1) (by omega)).trans
    (Nat.mul_le_mul_left (2 * j - 1) (Nat.monotone_primeCounting (at_power_triangular j6 lo)))
  change 15 * (2 : ℕ) ^ (2 * j - 1 - 4) ≤ (2 * j - 1) * primeCountTriangular n at count
  rw [show 2 * j - 1 - 4 = 2 * j - 5 by omega] at count
  have pos : 0 < primeCountTriangular n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at count
    have positive : 0 < 15 * (2 : ℕ) ^ (2 * j - 5) := by positivity
    omega
  have cast : (15 : ℚ) * (2 : ℚ) ^ (2 * j - 5) ≤ ((2 * j - 1 : ℕ) : ℚ) * primeCountTriangular n := by
    exact_mod_cast count
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)] at cast
  push_cast at cast
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)).mpr
  simpa [mul_comm] using cast


private theorem reciprocal_block (j : ℕ) (j6 : 6 ≤ j) :
    (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), (primeCountTriangular n : ℚ)⁻¹) ≤ (fun j : ℕ => (32 / 15 : ℚ) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j) j - (fun j : ℕ => (32 / 15 : ℚ) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j) (j + 1) := by
  have point : (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), (primeCountTriangular n : ℚ)⁻¹) ≤
      ∑ _ ∈ Ico (2 ^ j) (2 ^ (j + 1)), (2 * (j : ℚ) - 1) / (15 * (2 : ℚ) ^ (2 * j - 5)) :=
    sum_le_sum (fun n hn => reciprocal_dyadic j6 (mem_Ico.mp hn).1)
  refine point.trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_succ,
    show 2 * j - 5 = j + (j - 5) by omega, pow_add]
  have powSplit : (2 : ℚ) ^ j = 32 * (2 : ℚ) ^ (j - 5) := by
    nth_rewrite 1 [show j = 5 + (j - 5) by omega]
    rw [pow_add]
    norm_num
  rw [powSplit]
  field_simp
  <;> ring

private theorem dyadic_sum {start finish : ℕ} (h : start ≤ finish) (start6 : 6 ≤ start) :
    (∑ n ∈ Ico (2 ^ start) (2 ^ finish), (primeCountTriangular n : ℚ)⁻¹) ≤ (fun j : ℕ => (32 / 15 : ℚ) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j) start - (fun j : ℕ => (32 / 15 : ℚ) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j) finish := by
  induction finish, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
      have hlow : (2 : ℕ) ^ start ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      have hhigh : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← sum_Ico_consecutive _ hlow hhigh]
      have hs := reciprocal_block j (by omega : 6 ≤ j)
      linarith


private theorem rec_nonneg (i : ℕ) : 0 ≤ (primeCountTriangular i : ℚ)⁻¹ := by positivity

private theorem rec_pos {i : ℕ} (h : 2 ≤ i) : 0 < (primeCountTriangular i : ℚ)⁻¹ := by
  have hp := (by decide : 0 < primeCountTriangular 2).trans_le (count_monotone h)
  exact inv_pos.mpr (by exact_mod_cast hp)

private theorem sum_pos' {j k : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) : 0 < (∑ n ∈ Icc j k, (primeCountTriangular n : ℚ)⁻¹) :=
  sum_pos (fun i hi => rec_pos (hj.trans (mem_Icc.mp hi).1)) (nonempty_Icc.mpr jk)

theorem tail_bound {j k e : ℕ} (he : 6 ≤ e) (hj : 2^e ≤ j) :
    (∑ n ∈ Icc j k, (primeCountTriangular n : ℚ)⁻¹) ≤ (32/15:ℚ)*(4*(e:ℚ)+2)/2^e := by
  let finish := k+e+1
  have big : k < (2:ℕ)^finish := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [finish];omega))
  have sub : Icc j k ⊆ Ico (2^e) (2^finish) := by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    exact mem_Ico.mpr ⟨hj.trans lo,up.trans_lt big⟩
  have small := sum_le_sum_of_subset_of_nonneg (f:=fun n => (primeCountTriangular n : ℚ)⁻¹) sub (fun i _ _ => rec_nonneg i)
  have est := dyadic_sum (show e ≤ finish by dsimp [finish];omega) he
  have pos : 0 ≤ (fun j : ℕ => (32 / 15 : ℚ) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j) finish := by positivity
  change _ ≤ (fun j : ℕ => (32 / 15 : ℚ) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j) e
  linarith

private theorem linear_pow (u : ℕ) : 8*(u:ℚ)+34 ≤ 34*2^u := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    push_cast
    rw [pow_succ]
    have h : (0:ℚ) ≤ u := by positivity
    linarith

private theorem low_grid (x : ℚ) (hx : 0 < x) : 1 ≤ x*x.den := by
  have h := (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp x.num_div_den
  rw [← h]
  exact_mod_cast (show (1:ℤ) ≤ x.num from Rat.num_pos.mpr hx)

theorem start_cutoff {j k u : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
    (h : ((∑ n ∈ Icc j k, (primeCountTriangular n : ℚ)⁻¹)).den ≤ 2^u) : j < 2^(2*u+8) := by
  by_contra! bad
  have tail := tail_bound (k:=k) (by omega : 6 ≤ 2*u+8) bad
  have pos := sum_pos' hj jk
  have low := low_grid _ pos
  have hd : (((∑ n ∈ Icc j k, (primeCountTriangular n : ℚ)⁻¹)).den:ℚ) ≤ (2:ℚ)^u := by exact_mod_cast h
  have hlow : 1 ≤ (∑ n ∈ Icc j k, (primeCountTriangular n : ℚ)⁻¹) * 2^u := low.trans (mul_le_mul_of_nonneg_left hd pos.le)
  have ht := (le_div_iff₀ (by positivity)).mp tail
  rw [pow_add, pow_mul', pow_two] at ht
  push_cast at ht
  have high := linear_pow u
  have power : (0:ℚ) < 2^u := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hlow power.le]



/-- A single nonempty consecutive strip cannot be integral. Starts at 64 or later
are excluded by the proved dyadic tail estimate. -/
def H1 : Prop := ∀ a b : ℕ, 2 ≤ a → a ≤ b → a < 64 →
  ∀ z : ℤ, (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) ≠ (z:ℚ)

/-- For a fixed left strip, exclude its residue on a disjoint right strip.
The possible right starts have an explicit bound independent of its length. -/
def H2 : Prop := ∀ a b c d : ℕ, 2 ≤ a → a ≤ b → b < c → c ≤ d →
  c < 2^(2*(((∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)).den.log2+1)+8) →
  ∀ z : ℤ, (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) - (∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹) ≠ (z:ℚ)

/-- For a fixed left strip, classify its negative residue on a separated right
strip. A nonempty gap is required so that the removed inner interval exists. -/
def H3 : Prop := ∀ a b c d : ℕ, 2 ≤ a → a ≤ b → b+1 < c → c ≤ d →
  c < 2^(2*(((∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)).den.log2+1)+8) →
  ∀ z : ℤ, (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) + (∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹) = (z:ℚ) →
    a=2 ∧ b=3 ∧ c=5 ∧ d=5

theorem split_strip (a m b : ℕ) (hm : 0 < m) (am : a ≤ m) (mb : m ≤ b+1) :
    (∑ n ∈ Icc a (m-1), (primeCountTriangular n : ℚ)⁻¹) + (∑ n ∈ Icc m b, (primeCountTriangular n : ℚ)⁻¹) = (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) := by
  have left : Icc a (m-1)=Ico a m := by ext i; simp <;> omega
  have edge (x : ℕ) : Icc x b=Ico x (b+1) := by ext i; simp <;> omega
  change (∑ n ∈ Icc a (m-1), (primeCountTriangular n : ℚ)⁻¹)+(∑ n ∈ Icc m b, (primeCountTriangular n : ℚ)⁻¹)=_
  rw [left,edge,show (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)=∑ n ∈ Ico a (b+1), (primeCountTriangular n : ℚ)⁻¹ by rw [← edge]]
  exact sum_Ico_consecutive _ am mb

private theorem not_integer (single : H1) {a b : ℕ} (ha : 2 ≤ a) (ab : a ≤ b)
    (z : ℤ) : (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) ≠ (z:ℚ) := by
  by_cases small : a < 64
  · exact single a b ha ab small z
  · intro eq
    have tail := tail_bound (k:=b) (by decide : 6 ≤ 6) (by omega : 2^6 ≤ a)
    have pos := sum_pos' ha ab
    have hi : (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) < 1 := lt_of_le_of_lt tail (by norm_num)
    rw [eq] at pos hi
    have loz : 0 < z := by exact_mod_cast pos
    have hiz : z < 1 := by exact_mod_cast hi
    omega

private theorem ordered_bound {A : ℚ} {c d : ℕ} (hc : 2 ≤ c) (cd : c ≤ d)
    (den : ((∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)).den=A.den) :
    c < 2^(2*(A.den.log2+1)+8) := by
  apply start_cutoff hc cd
  rw [den]
  exact Nat.lt_log2_self.le

private theorem disjoint (apart : H2) {a b c d : ℕ} (ha : 2 ≤ a) (ab : a ≤ b)
    (bc : b < c) (cd : c ≤ d) (z : ℤ) (eq : (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)-(∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)=z) : False := by
  have den : ((∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)).den=((∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)).den := by
    rw [show (∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)=(∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)-z by linarith,Rat.sub_intCast_den]
  exact apart a b c d ha ab bc cd (ordered_bound (by omega) cd den) z eq

private theorem nested (separated : H3) {a b c d : ℕ} (ha : 2 ≤ a) (ab : a ≤ b)
    (bc : b+1 < c) (cd : c ≤ d) (z : ℤ) (eq : (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)+(∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)=z) :
    a=2 ∧ b=3 ∧ c=5 ∧ d=5 := by
  have den : ((∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)).den=((∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)).den := by
    rw [show (∑ n ∈ Icc c d, (primeCountTriangular n : ℚ)⁻¹)= -((∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹)-z) by linarith,Rat.neg_den,Rat.sub_intCast_den]
  exact separated a b c d ha ab bc cd (ordered_bound (by omega) cd den) z eq

theorem main : H1 → H2 → H3 → type_of% @OeisA262403.conjecture_4 := by
  intro single apart separated j k s t hj jk js st different same
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp same
  change (∑ n ∈ Icc j k, (primeCountTriangular n : ℚ)⁻¹) - (∑ n ∈ Icc s t, (primeCountTriangular n : ℚ)⁻¹) = z at hz
  by_cases equal : j=s
  · subst s
    rcases lt_trichotomy k t with lt|rfl|gt
    · have split := split_strip j (k+1) t (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at split
      exact (not_integer single (by omega : 2 ≤ k+1) (by omega : k+1 ≤ t) (-z) (by push_cast;linarith)).elim
    · exact (different rfl).elim
    · have split := split_strip j (t+1) k (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at split
      exact (not_integer single (by omega : 2 ≤ t+1) (by omega : t+1 ≤ k) z (by linarith)).elim
  by_cases gap : k < s
  · exact (disjoint apart (by omega) jk gap st z hz).elim
  have front := split_strip j s k (by omega) js (by omega)
  rcases lt_trichotomy k t with lt|rfl|gt
  · have back := split_strip s (k+1) t (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at back
    exact (disjoint apart (by omega : 2 ≤ j) (by omega : j ≤ s-1)
      (by omega : s-1 < k+1) (by omega : k+1 ≤ t) z (by linarith)).elim
  · exact (not_integer single (by omega : 2 ≤ j) (by omega : j ≤ s-1) z (by linarith)).elim
  · have back := split_strip s (t+1) k (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at back
    have ex := nested separated (by omega : 2 ≤ j) (by omega : j ≤ s-1)
      (by omega : s-1+1 < t+1) (by omega : t+1 ≤ k) z (by linarith)
    omega

end OMA.R_OeisA262403_conjecture_4_R2
