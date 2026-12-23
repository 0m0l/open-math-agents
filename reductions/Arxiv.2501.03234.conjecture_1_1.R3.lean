import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS
import Mathlib

-- Reduction Arxiv.2501.03234.conjecture_1_1.R3 of Conjecture 1.1
-- Credit: @BeiningWu

/-!
# Two shorter sums indexed by the denominator

For p = 2n + 1 put A(s) = sum over 1 ≤ j < s of the signs of floor(pj/s),
with sign +1 for even and -1 for odd. Two identities are useful:
A(s) + A(p-s) = -1, and the odd row with multiplier p-2s has sum
1 + 2 A(s) - A(2s). Fold the even denominators back into the lower half.
Twice the target sum becomes exactly

  3n + (n mod 2) + 2 sum_{s≤n} A(s) + 4 sum_{s≤n, s odd} A(s).

The steps ask for separate lower bounds on these two sums. Both allow
negative contributions. The parity split has no assumption on the sign
of the even-denominator subtotal, which can itself be negative.
-/

open Finset
namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R3

/-- All denominators in the lower half. -/
def H1 : Prop := ∀ n : ℕ, (2*n+1).Prime →
    -(n:ℤ) < 2 * (∑ s ∈ Ico 1 (n+1), ∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))

/-- Odd denominators in the lower half. -/
def H2 : Prop := ∀ n : ℕ, (2*n+1).Prime →
    -(n:ℤ) ≤ 2 * (∑ s ∈ (Ico 1 (n+1)).filter Odd,
      ∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7581b2ff48bf6f67f17de1e19b78d19b1d3c4e68/reductions/Arxiv.2501.03234.conjecture_1_1.R2.lean
-- Adapted from @sebastianbachmaier.
lemma floor_eq (h j k : ℕ) : ⌊((h * j : ℚ)) / k⌋₊ = h * j / k := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma refl_aux (p h j : ℕ) (hp : p.Prime) (h0 : 0 < h) (hh : h < p) (j0 : 0 < j) (hj : j < p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact absurd (Nat.le_of_dvd h0 hd) (by omega)
    · exact absurd (Nat.le_of_dvd j0 hd) (by omega)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun h' => hnd (Nat.dvd_of_mod_eq_zero h'))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by rw [← add_mul, Nat.sub_add_cancel hh.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by rw [← hsum, ← e1, ← e2]; ring
  have hlt : q1 + q2 < j := by
    by_contra hc; rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc; rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

lemma S_eq (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have hr : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hh hj
  rw [floor_eq]
  have := refl_aux p h j hp (by omega) (by omega) (by omega) (by omega)
  have e : j + 1 + (p - h) * j / p = h * j / p + 2 * ((p - h) * j / p + 1) := by omega
  rw [e, pow_add, pow_mul]
  simp


lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) = ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]; omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a, ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
      (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring



lemma alt_lin (a : ℕ) :
    2 * ((a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m) = 1 - (-1) ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp only [pow_succ] at ih ⊢
    push_cast
    linear_combination ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7581b2ff48bf6f67f17de1e19b78d19b1d3c4e68/reductions/Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.lean
-- Adapted from @steveDOTdigital.
lemma row_even (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (he : Even a) : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = 0 := by
  have aux (j : ℕ) (hj : j ∈ Ico 1 p) :
      (-1 : ℤ)^(a*(p-j)/p) = -((-1 : ℤ)^(a*j/p)) := by
    rcases mem_Ico.mp hj with ⟨hj1,hjp⟩
    have h := refl_aux p j a hp hj1 hjp ha hap
    rw [mul_comm (p-j) a, mul_comm j a] at h
    obtain ⟨b,hb⟩ := he
    have hpow : (-1 : ℤ)^(a*(p-j)/p) * (-1 : ℤ)^(a*j/p) = -1 := by
      rw [← pow_add, show a*(p-j)/p+a*j/p=2*(b-1)+1 by omega, pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℤ (a*j/p) with hh | hh <;> simp [hh] at hpow ⊢ <;> omega
  have href : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*(p-j)/p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ)^(a*j/p)) 1 (by omega)]
    congr 1
    ext j
    simp only [mem_Ico]
    omega
  have hneg := Finset.sum_congr (s₁:=Ico 1 p) (s₂:=Ico 1 p) rfl aux
  rw [Finset.sum_neg_distrib] at hneg
  change _ = -(∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) at hneg
  omega

lemma split_rows {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ a ∈ Ico 1 (2*n+1), f a =
      (∑ k ∈ range n, f (2*k+1)) + ∑ k ∈ range n, f (2*k+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]
    ac_rfl



lemma remove_one (m s p : ℕ) (hp : p.Prime) (hm : m ∈ Ico 1 p)
    (hs : 0 < s) (hsp : s < p) : (m*s-1)/p = m*s/p := by
  obtain ⟨hm0,hmp⟩ := mem_Ico.mp hm
  have hd : ¬p ∣ m*s := by
    intro hh
    rcases hp.dvd_mul.mp hh with h'|h'
    · exact Nat.not_le.mpr hmp (Nat.le_of_dvd hm0 h')
    · exact Nat.not_le.mpr hsp (Nat.le_of_dvd hs h')
  have hr : 0 < m*s % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have e := Nat.div_add_mod (m*s) p
  apply le_antisymm (Nat.div_le_div_right (by omega))
  exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)

lemma denom_expand {p s : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hsp : s < p) :
    (∑ j ∈ Ico 1 s, (-1 : ℤ)^(p*j/s)) =
      (s:ℤ)-1 - 2 * ∑ j ∈ Ico 1 p, (-1 : ℤ)^j * ((j*s/p:ℕ):ℤ) := by
  have ep : Even (p-1) := by obtain ⟨k,rfl⟩ := ho; exact ⟨k,by omega⟩
  rw [inner_eq s p hs hp.pos, ep.neg_one_pow, mul_one]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [remove_one j s p hp hj hs hsp]

lemma pair_denom {p s : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hsp : s < p) :
    (∑ j ∈ Ico 1 s, (-1 : ℤ)^(p*j/s)) +
    (∑ j ∈ Ico 1 (p-s), (-1 : ℤ)^(p*j/(p-s))) = -1 := by
  rw [denom_expand hp ho hs hsp, denom_expand hp ho (by omega : 0 < p-s) (by omega)]
  have pair : (∑ j ∈ Ico 1 p, (-1 : ℤ)^j * ((j*s/p:ℕ):ℤ)) +
      (∑ j ∈ Ico 1 p, (-1 : ℤ)^j * ((j*(p-s)/p:ℕ):ℤ)) =
      (∑ j ∈ Ico 1 p, (-1 : ℤ)^j * j) - ∑ j ∈ Ico 1 p, (-1 : ℤ)^j := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have h := refl_aux p s j hp hs hsp (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    rw [mul_comm j s, mul_comm j (p-s), ← mul_add,
        show ((s*j/p:ℕ):ℤ) + (((p-s)*j/p:ℕ):ℤ) = (j:ℤ)-1 by omega]
    ring
  have a := alt_lin p
  have b := neg_one_pow_eq (p-1)
  have ep : Even (p-1) := by obtain ⟨k,rfl⟩ := ho; exact ⟨k,by omega⟩
  rw [Nat.sub_add_cancel hp.pos, ep.neg_one_pow] at b
  rw [pow_succ, ho.neg_one_pow] at a
  rw [Nat.cast_sub hsp.le]
  linarith only [a,b,pair]

lemma double_bit (x p : ℕ) (hp : 0 < p) :
    (-1:ℤ)^(x*2/p) = 1 - 2 * (((x*2/p : ℕ) : ℤ) - 2*((x/p:ℕ):ℤ)) := by
  have low := (Nat.le_div_iff_mul_le hp).mpr
    (show 2*(x/p)*p ≤ x*2 by nlinarith [Nat.div_mul_le_self x p])
  have high := (Nat.div_lt_iff_lt_mul hp).mpr
    (show x*2 < (2*(x/p)+2)*p by
      have e : x < (x/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
      nlinarith)
  rcases (show x*2/p = 2*(x/p) ∨ x*2/p = 2*(x/p)+1 by omega) with h|h <;>
    rw [h] <;> simp [pow_succ, pow_mul]

lemma double_denom {p s : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hsp : 2*s < p) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ)^((p-2*s)*j/p)) =
    1 + 2 * (∑ j ∈ Ico 1 s, (-1 : ℤ)^(p*j/s)) -
      (∑ j ∈ Ico 1 (2*s), (-1 : ℤ)^(p*j/(2*s))) := by
  have ep : Even (p-1) := by obtain ⟨k,rfl⟩ := ho; exact ⟨k,by omega⟩
  have zero := neg_one_pow_eq (p-1)
  rw [Nat.sub_add_cancel hp.pos, ep.neg_one_pow] at zero
  have step (j : ℕ) (hj : j ∈ Ico 1 p) :
      (-1:ℤ)^((p-2*s)*j/p) = -(-1:ℤ)^j +
        (2*((-1:ℤ)^j * ((j*(2*s)/p:ℕ):ℤ)) - 4*((-1:ℤ)^j * ((j*s/p:ℕ):ℤ))) := by
    have h := refl_aux p (2*s) j hp (by omega) hsp (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    have eq : j + 1 + j*s*2/p = (p-2*s)*j/p + 2*(2*s*j/p+1) := by
      rw [show j*s*2 = 2*s*j by ring]
      omega
    have t : (-1:ℤ)^((p-2*s)*j/p) = (-1:ℤ)^(j+1+j*s*2/p) := by
      rw [eq,pow_add,pow_mul]
      simp
    rw [t,pow_add,pow_succ,double_bit _ _ hp.pos,show j*(2*s) = j*s*2 by ring]
    ring
  rw [sum_congr rfl step, sum_add_distrib, sum_neg_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, denom_expand hp ho hs (by omega),
    denom_expand hp ho (by omega) hsp]
  push_cast
  linarith only [zero]

lemma half_sum {n : ℕ} (hp : (2*n+1).Prime) :
    Arxiv.«2501.03234».S (2*n+1) =
    ∑ s ∈ Ico 1 (n+1), ∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^(((2*n+1)-2*s)*j/(2*n+1)) := by
  rw [S_eq _ hp, split_rows]
  have zero : (∑ k ∈ range n, (∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+2)*j/(2*n+1)))) = 0 := by
    apply sum_eq_zero
    intro k hk
    exact row_even _ _ hp (by omega) (by have := mem_range.mp hk; omega) ⟨k+1,by omega⟩
  rw [zero, add_zero]
  refine sum_bij' (fun i _ => n-i) (fun s _ => n-s) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; rw [mem_Ico]; omega
  · intro s hs; rw [mem_Ico] at hs; rw [mem_range]; omega
  · intro i hi; have := mem_range.mp hi; omega
  · intro s hs; have := mem_Ico.mp hs; omega
  · intro i hi; simp only [mem_range] at hi
    rw [show 2*n+1-2*(n-i) = 2*i+1 by omega]

lemma even_reindex (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ r ∈ Ico 1 (n+1), f r + f (2*n+1-r) = -1) :
    (∑ s ∈ Ico 1 (n+1), f (2*s)) =
      ∑ r ∈ Ico 1 (n+1), (if Odd r then -1-f r else f r) := by
  refine sum_bij' (fun s _ => if 2*s ≤ n then 2*s else 2*n+1-2*s)
    (fun r _ => if r%2 = 0 then r/2 else (2*n+1-r)/2) ?_ ?_ ?_ ?_ ?_
  · intro s hs; rw [mem_Ico] at hs ⊢; split <;> omega
  · intro r hr; rw [mem_Ico] at hr ⊢; split <;> omega
  · intro s hs; have := mem_Ico.mp hs; split_ifs <;> omega
  · intro r hr; have := mem_Ico.mp hr; split_ifs <;> omega
  · intro s hs
    rw [mem_Ico] at hs
    by_cases h : 2*s ≤ n
    · rw [if_pos h, if_neg (by rw [Nat.odd_iff]; omega : ¬Odd (2*s))]
    · rw [if_neg h, if_pos (by rw [Nat.odd_iff]; omega : Odd (2*n+1-2*s))]
      have hh := hf (2*n+1-2*s) (by rw [mem_Ico]; omega)
      rw [show 2*n+1-(2*n+1-2*s) = 2*s by omega] at hh
      omega

lemma odd_card (n : ℕ) :
    2 * (∑ r ∈ Ico 1 (n+1), if Odd r then (1:ℤ) else 0) =
      (n : ℤ) + ((n%2:ℕ):ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1)]
    split_ifs with h <;> rw [Nat.odd_iff] at h <;> omega

lemma fold_arithmetic (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ r ∈ Ico 1 (n+1), f r + f (2*n+1-r) = -1) :
    2 * (∑ s ∈ Ico 1 (n+1), (1 + 2*f s - f (2*s))) =
      3*(n:ℤ) + ((n%2:ℕ):ℤ) + 2 * (∑ s ∈ Ico 1 (n+1), f s) +
        4 * (∑ s ∈ (Ico 1 (n+1)).filter Odd, f s) := by
  rw [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, ← mul_sum, even_reindex n f hf]
  have e (r : ℕ) : (if Odd r then -1-f r else f r) =
      f r - 2*(if Odd r then f r else 0) - (if Odd r then (1:ℤ) else 0) := by
    split_ifs <;> ring
  simp_rw [e]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_filter]
  linarith only [odd_card n]

lemma fold_identity {n : ℕ} (hp : (2*n+1).Prime) :
    2 * Arxiv.«2501.03234».S (2*n+1) =
      3*(n:ℤ) + ((n%2:ℕ):ℤ) +
      2 * (∑ s ∈ Ico 1 (n+1), ∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s)) +
      4 * (∑ s ∈ (Ico 1 (n+1)).filter Odd, ∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s)) := by
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  rw [half_sum hp, sum_congr rfl (fun s hs => double_denom hp ho (mem_Ico.mp hs).1
    (by have := (mem_Ico.mp hs).2; omega))]
  exact fold_arithmetic n (fun s => ∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))
    fun r hr => pair_denom hp ho (mem_Ico.mp hr).1 (by have := (mem_Ico.mp hr).2; omega)


theorem main : H1 → H2 → type_of% @Arxiv.«2501.03234».conjecture_1_1 := by
  intro h₁ h₂ p hp ho
  obtain ⟨n,rfl⟩ := ho
  have ha := h₁ n hp
  have hb := h₂ n hp
  have h := fold_identity hp
  omega

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R3
