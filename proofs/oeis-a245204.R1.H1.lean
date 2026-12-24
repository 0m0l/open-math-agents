import OMAReductions.R_oeis_a245204_R1
import Mathlib

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A245204, Zhi-Hong Sun arXiv:1407.0636 Lemma 2.2.
-- uses note #1022020
-- The note reports the equivalence via localization. This implementation uses
-- common integer denominators in both fields. Infinitude is a separate question.

/-!
The finite sum over one complete period realizes every Euler polynomial
over the prime field. At a quarter, reflection selects the same positive
integer argument in both residue classes mod 4.
-/
open Finset OMA.S_oeis_a245204

namespace QuarterSum

variable {p : ℕ} [Fact p.Prime]

/-- A common denominator in the two fields, kept as an explicit witness. -/
def Res (q : ℚ) (x : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q * b = a ∧ x * b = a

namespace Res
variable {q r : ℚ} {x y : ZMod p}

lemma nat (n : ℕ) : Res n (n : ZMod p) := by
  exact ⟨n, 1, by simp, by simp, by simp⟩

lemma frac (a b : ℤ) (hb : (b : ZMod p) ≠ 0) : Res ((a : ℚ) / b) ((a : ZMod p) / (b : ZMod p)) := by
  have h : b ≠ 0 := by rintro rfl; simp at hb
  exact ⟨a, b, hb, div_mul_cancel₀ _ (by exact_mod_cast h), div_mul_cancel₀ _ hb⟩

lemma add (h : Res q x) (g : Res r y) : Res (q + r) (x + y) := by
  obtain ⟨a,b,hb,hq,hx⟩ := h
  obtain ⟨c,d,hd,hr,hy⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    rw [← hq, ← hr]
    ring
  · push_cast
    rw [← hx, ← hy]
    ring

lemma sub (h : Res q x) (g : Res r y) : Res (q - r) (x - y) := by
  obtain ⟨c,d,hd,hr,hy⟩ := g
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add ⟨-c,d,hd,by rw [neg_mul, hr, Int.cast_neg], by rw [neg_mul, hy, Int.cast_neg]⟩

lemma mul (h : Res q x) (g : Res r y) : Res (q * r) (x * y) := by
  obtain ⟨a,b,hb,hq,hx⟩ := h
  obtain ⟨c,d,hd,hr,hy⟩ := g
  refine ⟨a*c,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · rw [Int.cast_mul, Int.cast_mul, ← hq, ← hr]
    ring
  · rw [Int.cast_mul, Int.cast_mul, ← hx, ← hy]
    ring

lemma pow (h : Res q x) (n : ℕ) : Res (q ^ n) (x ^ n) := by
  obtain ⟨a,b,hb,hq,hx⟩ := h
  exact ⟨a^n,b^n,by rw [Int.cast_pow]; exact pow_ne_zero n hb,
    by rw [Int.cast_pow, Int.cast_pow, ← mul_pow, hq],
    by rw [Int.cast_pow, Int.cast_pow, ← mul_pow, hx]⟩

lemma sum (s : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → ZMod p)
    (h : ∀ j ∈ s, Res (f j) (g j)) : Res (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (nat (p := p) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma residue (h : Res q x) : (q.den : ZMod p) ≠ 0 ∧ (q : ZMod p) = x := by
  obtain ⟨a,b,hb,hq,hx⟩ := h
  have h : b ≠ 0 := by rintro rfl; simp at hb
  have eq : q = Rat.divInt a b := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff (by exact_mod_cast h : (b : ℚ) ≠ 0)).mpr hq
  rw [eq, Rat.cast_divInt_of_ne_zero a hb, ← hx, mul_div_cancel_right₀ _ hb]
  refine ⟨?_,rfl⟩
  intro he
  obtain ⟨d,hd⟩ := Rat.den_dvd a b
  apply hb
  conv_lhs => rw [hd]
  simp [he]

lemma vanish (h : Res q x) : (p : ℤ) ∣ q.num ↔ x = 0 := by
  obtain ⟨d,e⟩ := h.residue
  rw [← e, Rat.cast_def, div_eq_zero_iff, or_iff_left d,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

end Res

lemma tab_length (n : ℕ) : (eulerTab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eulerTab, ih]

lemma tab_get {k n : ℕ} (hk : k < n) : (eulerTab n).getD k 0 = eulerQuarter k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt
    · rfl
    rw [eulerTab, List.getD_append _ _ _ _ (by rwa [tab_length])]
    exact ih hlt

lemma quarter_rec (n : ℕ) :
    eulerQuarter n = (1/4 : ℚ)^n - 1/2 * ∑ k ∈ range n, (n.choose k : ℚ) * eulerQuarter k := by
  conv_lhs =>
    unfold eulerQuarter
    rw [eulerTab, List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length,
      Nat.sub_self]
  change (1/4 : ℚ)^n - 1/2 * ∑ k ∈ range n, (n.choose k : ℚ) * (eulerTab n).getD k 0 = _
  congr 2
  exact sum_congr rfl fun k hk => by rw [tab_get (mem_range.mp hk)]

def alt (n : ℕ) (x : ZMod p) : ZMod p :=
  ∑ j ∈ range p, (-1 : ZMod p)^j * (x + j)^n

lemma shift (ho : Odd p) (n : ℕ) (x : ZMod p) :
    alt n (x + 1) + alt n x = 2 * x ^ n := by
  let f := fun j : ℕ => (-1 : ZMod p)^j * (x + j)^n
  have h := (sum_range_succ f p).symm.trans (sum_range_succ' f p)
  have hs : ∑ j ∈ range p, f (j + 1) = -alt n (x + 1) := by
    rw [alt, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [f, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show x + (i + 1) = x + 1 + i by ring]
    ring
  rw [hs, show f 0 = x^n by simp [f],
    show f p = -(x^n) by simp [f, ho.neg_one_pow]] at h
  change alt n x + -(x^n) = -alt n (x+1) + x^n at h
  linear_combination h

lemma binomial (n : ℕ) (x : ZMod p) :
    alt n (x + 1) = ∑ k ∈ range (n + 1), (n.choose k : ZMod p) * alt k x := by
  unfold alt
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [show x + 1 + (j : ZMod p) = (x + j) + 1 by ring, add_pow, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [one_pow]
  ring

lemma short {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun d => (not_le_of_gt h) (Nat.le_of_dvd hn d)

lemma two_ne (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using (short (p := p) (n := 2) (by decide) (by omega))

lemma four_ne (h5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  simpa using (short (p := p) (n := 4) (by decide) (by omega))

lemma odd_p (h5 : 5 ≤ p) : Odd p :=
  (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)

lemma euler_res (h5 : 5 ≤ p) (n : ℕ) :
    Res (eulerQuarter n) (alt n (1/4 : ZMod p)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ha : Res (1/4 : ℚ) (1/4 : ZMod p) := by
      simpa using (Res.frac (p := p) 1 4 (by simpa using four_ne h5))
    have hb : Res (1/2 : ℚ) (1/2 : ZMod p) := by
      simpa using (Res.frac (p := p) 1 2 (by simpa using two_ne h5))
    have e := shift (odd_p h5) n (1/4 : ZMod p)
    rw [binomial, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at e
    have key : alt n (1/4 : ZMod p) = (1/4 : ZMod p)^n - 1/2 *
        ∑ k ∈ range n, (n.choose k : ZMod p) * alt k (1/4 : ZMod p) := by
      apply mul_left_cancel₀ (two_ne h5)
      rw [mul_sub, ← mul_assoc, mul_one_div_cancel (two_ne h5), one_mul]
      linear_combination e
    rw [quarter_rec, key]
    exact (ha.pow n).sub (hb.mul (Res.sum _ _ _ fun j hj =>
      (Res.nat (n.choose j)).mul (ih j (mem_range.mp hj))))

lemma reflect (ho : Odd p) {n : ℕ} (he : Even n) (x : ZMod p) :
    alt n (1-x) = alt n x := by
  unfold alt
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hb : (p - 1 - j) % 2 = j % 2 := by
    obtain ⟨m,hm⟩ := ho
    omega
  have hs : (-1 : ZMod p)^(p - 1 - j) = (-1 : ZMod p)^j := by
    rw [neg_one_pow_eq_pow_mod_two, hb, ← neg_one_pow_eq_pow_mod_two]
  have ha : 1 - x + ((p - 1 - j : ℕ) : ZMod p) = -(x + j) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
    ring
  rw [hs, ha, he.neg_pow]

lemma trunc (h5 : 5 ≤ p) {n : ℕ} (hn : 0 < n) (he : Even n) (k : ℕ) :
    alt n ((k : ZMod p) + 1) =
      2 * (-1 : ZMod p)^k * ∑ j ∈ Icc 1 k, (-1 : ZMod p)^j * (j : ZMod p)^n := by
  have ho := odd_p h5
  induction k with
  | zero =>
    have e := shift ho n (0 : ZMod p)
    have r := reflect ho he (0 : ZMod p)
    rw [sub_zero] at r
    rw [zero_add, zero_pow hn.ne', mul_zero, ← r, ← two_mul] at e
    simpa using (mul_eq_zero.mp e).resolve_left (two_ne h5)
  | succ k ih =>
    have e := shift ho n ((k : ZMod p) + 1)
    rw [ih] at e
    rw [Nat.cast_succ, sum_Icc_succ_top (by omega), Nat.cast_succ]
    have pow2 : ((-1 : ZMod p)^k)^2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    rw [pow_succ]
    linear_combination e - 2 * ((k : ZMod p) + 1)^n * pow2

lemma quarter_arg (h5 : 5 ≤ p) {n : ℕ} (he : Even n) :
    alt n (1 / 4 : ZMod p) = alt n (((p / 4 : ℕ) : ZMod p) + 1) := by
  have ho := odd_p h5
  have h : p = 4*(p/4) + 1 ∨ p = 4*(p/4) + 3 := by
    obtain ⟨m,hm⟩ := ho
    omega
  rcases h with h|h
  · have e := congrArg (fun z : ℕ => (z : ZMod p)) h
    simp only [ZMod.natCast_self, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
    rw [← reflect (odd_p h5) he]
    congr 1
    apply mul_left_cancel₀ (four_ne h5)
    rw [mul_sub, mul_one_div_cancel (four_ne h5)]
    linear_combination e
  · have e := congrArg (fun z : ℕ => (z : ZMod p)) h
    simp only [ZMod.natCast_self, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at e
    congr 1
    apply mul_left_cancel₀ (four_ne h5)
    rw [mul_one_div_cancel (four_ne h5)]
    linear_combination e

def harmonic (p : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 (p / 4), (-1 : ℚ)^j / (j : ℚ)^2

lemma harmonic_res (h5 : 5 ≤ p) :
    Res (harmonic p) (∑ j ∈ Icc 1 (p/4), (-1 : ZMod p)^j * (j : ZMod p)^(p-3)) := by
  refine Res.sum _ _ _ ?_
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hjp : (j : ZMod p) ≠ 0 := short hj₁ (by omega)
  have he : (-1 : ZMod p)^j * (j : ZMod p)^(p-3) = (-1 : ZMod p)^j / (j : ZMod p)^2 := by
    apply (eq_div_iff (pow_ne_zero _ hjp)).mpr
    rw [mul_assoc, ← pow_add, show p - 3 + 2 = p - 1 by omega,
      ZMod.pow_card_sub_one_eq_one hjp, mul_one]
  rw [he]
  have hm : Res (-1) (-1 : ZMod p) := ⟨-1,1,by simp,by simp,by simp⟩
  have hi : Res (j : ℚ)⁻¹ (j : ZMod p)⁻¹ := by
    simpa using (Res.frac (p := p) 1 j (by simpa using hjp))
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  exact (hm.pow j).mul (hi.pow 2)

/-- The precise residue, including its sign, with no rational division by p. -/
theorem identity (h5 : 5 ≤ p) :
    (eulerQuarter (p - 3) : ZMod p) =
      2 * (-1 : ZMod p)^(p/4) * (harmonic p : ZMod p) := by
  have he : Even (p - 3) := by
    obtain ⟨k,hk⟩ := odd_p h5
    rw [Nat.even_iff]
    omega
  rw [(euler_res h5 _).residue.2, quarter_arg h5 he, trunc h5 (by omega) he,
    (harmonic_res h5).residue.2]

theorem equivalence {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ (eulerQuarter (p - 3)).num ↔ (p : ℤ) ∣ 2 * (harmonic p).num := by
  let _ : Fact p.Prime := ⟨hp⟩
  have H := harmonic_res h5
  have E := euler_res h5 (p-3)
  have unit : (2 : ZMod p) * (-1 : ZMod p)^(p/4) ≠ 0 :=
    mul_ne_zero (two_ne h5) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [E.vanish, ← E.residue.2, identity h5, mul_eq_zero, or_iff_right unit,
    H.residue.2, ← H.vanish]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_mul, Int.cast_ofNat, mul_eq_zero, or_iff_right (two_ne h5)]

end QuarterSum

theorem OMA.solution : OMA.R_oeis_a245204_R1.H1 := by
  intro p hp h5
  exact (QuarterSum.equivalence hp h5).mpr
