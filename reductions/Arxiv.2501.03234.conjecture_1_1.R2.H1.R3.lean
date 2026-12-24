import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2

/-!
A finite Fourier decomposition for the upper block of the theta arithmetic sum.
The full-sum cotangent transform in Renneson, hexagon:2611.01493v1, Lemma 2,
motivates the transform. Here the frequency kernel has a moving cutoff. We
derive it directly by inversion on ZMod p.
-/

open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3

noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma cast_short {n : ℕ} (hn : n < p) : (n : ZMod p).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

lemma nonzero_short {n : ℕ} (hn : n ∈ Ico 1 p) : (n : ZMod p) ≠ 0 := by
  obtain ⟨hp, hq⟩ := mem_Ico.mp hn
  intro e
  have := cast_short hq
  rw [e, ZMod.val_zero] at this
  omega

lemma residue_sum (g : ZMod p → ℂ) (hg : g 0 = 0) :
    ∑ x, g x = ∑ j ∈ Ico 1 p, g j := by
  rw [sum_Ico_eq_sub _ (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)]
  simp only [sum_range_one, Nat.cast_zero, hg, sub_zero]
  symm
  apply sum_bij' (fun (j : ℕ) _ => (j : ZMod p)) (fun x _ => x.val)
  · intros; exact mem_univ _
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun _ h => cast_short (mem_range.mp h)
  · exact fun _ _ => ZMod.natCast_zmod_val _
  · intros; rfl

lemma odd_fold (hp : Odd p) (g : ZMod p → ℂ) (hg : g 0 = 0) :
    ∑ x, g x = ∑ n ∈ (Ico 1 p).filter Odd, (g n + g (-n)) := by
  rw [residue_sum g hg, sum_add_distrib]
  rw [← sum_filter_add_sum_filter_not (Ico 1 p) Odd (fun n => g n)]
  congr 1
  have hr (n : ℕ) (h : n ∈ Ico 1 p) : p - n ∈ Ico 1 p := by
    rw [mem_Ico] at h ⊢
    omega
  have ho := Nat.odd_iff.mp hp
  apply sum_bij' (fun n _ => p-n) (fun n _ => p-n)
  · intro n h
    obtain ⟨hn, he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hr n hn, ?_⟩
    rw [Nat.odd_iff] at he ⊢
    have := mem_Ico.mp hn
    omega
  · intro n h
    obtain ⟨hn, he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hr n hn, ?_⟩
    rw [Nat.odd_iff] at he ⊢
    have := mem_Ico.mp hn
    omega
  · intro n h
    exact Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp h).1).2.le
  · intro n h
    exact Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp h).1).2.le
  · intro n h
    rw [Nat.cast_sub (mem_Ico.mp (mem_filter.mp h).1).2.le, ZMod.natCast_self,
      zero_sub, neg_neg]

lemma sign_odd (hp : Odd p) (f : ZMod p → ℂ)
    (hf : ∀ x, f x = if x = 0 then 0 else (-1 : ℂ) ^ x.val) :
    Function.Odd f := by
  intro x
  by_cases hz : x = 0
  · simp [hz, hf]
  have : NeZero x := ⟨hz⟩
  rw [hf, hf, if_neg (neg_ne_zero.mpr hz), if_neg hz, ZMod.val_neg_of_ne_zero]
  have h := Nat.odd_iff.mp hp
  have hl := x.val_lt
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (R := ℂ) x.val]
  rcases show (p - x.val) % 2 = 0 ∧ x.val % 2 = 1 ∨
      (p - x.val) % 2 = 1 ∧ x.val % 2 = 0 by omega with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [h₁, h₂]

lemma sign_correlation (hp : Odd p) (f : ZMod p → ℂ)
    (hf : ∀ x, f x = if x = 0 then 0 else (-1 : ℂ) ^ x.val)
    (a : ℕ) (ha : a ∈ Ico 1 p) (ho : Odd a) :
    (∑ j : ZMod p, f j * f (a * j)) =
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p) : ℤ) : ℂ) := by
  rw [residue_sum (fun j => f j * f (a * j)) (by simp [hf])]
  push_cast
  apply sum_congr rfl
  intro j hj
  rw [hf, hf, if_neg (nonzero_short hj), if_neg (mul_ne_zero (nonzero_short ha)
    (nonzero_short hj)), cast_short (mem_Ico.mp hj).2, ← Nat.cast_mul, ZMod.val_natCast,
    ← pow_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (R := ℂ) (a*j/p)]
  have e := congrArg (fun x : ℕ => x % 2) (Nat.mod_add_div (a*j) p)
  change (a*j%p + p*(a*j/p))%2 = (a*j)%2 at e
  rw [Nat.add_mod, Nat.mul_mod p _ 2, Nat.mul_mod a j 2, Nat.odd_iff.mp hp,
    Nat.odd_iff.mp ho, one_mul, one_mul] at e
  congr 1
  omega

lemma fourier_pair (f : ZMod p → ℂ) (h : Function.Odd f) (a : ZMod p) :
    (p : ℂ) * (∑ j, f j * f (a * j)) =
      -(∑ x, ZMod.dft f x * ZMod.dft f (a * x)) := by
  have e (j : ZMod p) : (p : ℂ) * f (a * j) =
      -(∑ x, ZMod.dft f x * ZMod.stdAddChar (-(j * (a * x)))) := by
    have he := congrFun (ZMod.dft_dft f) (a * j)
    rw [ZMod.dft_apply] at he
    change (∑ x, ZMod.stdAddChar (-(x * (a * j))) • ZMod.dft f x) =
      (p : ℂ) • f (-(a * j)) at he
    rw [h, smul_eq_mul, mul_neg] at he
    rw [← neg_inj, neg_neg, ← he]
    apply sum_congr rfl
    intro x _
    rw [smul_eq_mul, mul_comm, show x * (a*j) = j*(a*x) by ring]
  rw [mul_sum]
  simp_rw [mul_left_comm (p : ℂ) (f _), e, mul_neg, mul_sum]
  rw [sum_neg_distrib, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [ZMod.dft_apply f (a * x), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_eq_mul]
  ring

lemma folded_correlation (hp : Odd p) (f : ZMod p → ℂ) (h : Function.Odd f)
    (a : ZMod p) :
    (p : ℂ) * (∑ j, f j * f (a * j)) =
      -2 * ∑ n ∈ (Ico 1 p).filter Odd,
        ZMod.dft f (n / 2 : ZMod p) * ZMod.dft f ((a*n)/2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hlt : 2 < p := by
      have := (Fact.out : Nat.Prime p).two_le
      have := Nat.odd_iff.mp hp
      omega
    simpa using nonzero_short (show 2 ∈ Ico 1 p from mem_Ico.mpr ⟨by decide, hlt⟩)
  have hd := ZMod.dft_odd_iff.mpr h
  have hz : ZMod.dft f 0 = 0 := by
    have he := hd 0
    rw [neg_zero] at he
    linear_combination he / 2
  let g := fun x : ZMod p => ZMod.dft f x * ZMod.dft f (a*x)
  have step : (∑ x, g x) = ∑ x : ZMod p, g (x / 2) := by
    symm
    exact Fintype.sum_equiv (Equiv.divRight₀ 2 h2) _ _ (fun x => rfl)
  rw [fourier_pair f h, step, odd_fold hp (fun x => g (x/2)) (by simp [g, hz])]
  rw [neg_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  dsimp only [g]
  rw [neg_div, mul_neg, hd, hd, neg_mul_neg, ← mul_div_assoc, two_mul]

lemma weighted_row (hp : Odd p) (f : ZMod p → ℂ) (h : Function.Odd f)
    (w : ZMod p → ℂ) (hw : ∀ a, w a = if Odd a.val ∧ p < 2*a.val then 1 else 0)
    (n : ℕ) (hn : n ∈ Ico 1 p) :
    (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a),
        f (((a : ZMod p)*n)/2)) =
      ∑ u ∈ (Ico 1 p).filter Odd, (w (u/n) - w (-(u/n))) * f (u/2) := by
  have hn0 := nonzero_short hn
  have hz : f 0 = 0 := by
    have he := h 0
    rw [neg_zero] at he
    linear_combination he / 2
  let g := fun a : ZMod p => w a * f (a*n/2)
  have hu : (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a) =
      (Ico 1 p).filter (fun a => Odd a ∧ p < 2*a) := by
    ext a
    simp only [mem_filter, mem_Ico, Nat.odd_iff]
    have := (Fact.out : Nat.Prime p).two_le
    omega
  have start : (∑ a, g a) =
      ∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a), f (((a : ZMod p)*n)/2) := by
    rw [residue_sum g (by simp [g, hz]), hu, sum_filter]
    apply sum_congr rfl
    intro a ha
    dsimp only [g]
    rw [hw, cast_short (mem_Ico.mp ha).2, ite_mul, one_mul, zero_mul]
  have step : (∑ a, g a) = ∑ u : ZMod p, w (u/n) * f (u/2) := by
    symm
    refine Fintype.sum_equiv (Equiv.divRight₀ _ hn0) _ _ ?_
    intro u
    change _ = w (u/n) * f (u/n*n/2)
    rw [div_mul_cancel₀ _ hn0]
  rw [← start, step, odd_fold hp (fun u => w (u/n) * f (u/2)) (by simp [hz])]
  apply sum_congr rfl
  intro u _
  rw [neg_div, neg_div, h, sub_mul, mul_neg, sub_eq_add_neg]

lemma dft_geometric (hp : Odd p) (f : ZMod p → ℂ)
    (hf : ∀ x, f x = if x = 0 then 0 else (-1 : ℂ)^x.val)
    (y : ZMod p) :
    ZMod.dft f y * (1 + ZMod.stdAddChar (-y)) = 1 - ZMod.stdAddChar (-y) := by
  let z := ZMod.stdAddChar (-y)
  have hp1 := (Fact.out : p.Prime).one_lt.le
  have hz : z ^ p = 1 := by
    dsimp [z]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hg : ZMod.dft f y = (∑ j ∈ range p, (-z)^j) - 1 := by
    rw [ZMod.dft_apply, residue_sum (fun j => ZMod.stdAddChar (-(j*y)) • f j)
      (by simp [hf])]
    have e : (∑ j ∈ Ico 1 p, (-z)^j) = (∑ j ∈ range p, (-z)^j) - 1 := by
      rw [sum_Ico_eq_sub _ hp1, sum_range_one, pow_zero]
    rw [← e]
    apply sum_congr rfl
    intro j hj
    rw [smul_eq_mul, hf, if_neg (nonzero_short hj), cast_short (mem_Ico.mp hj).2,
      ← mul_neg, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ← mul_pow, mul_neg_one]
  have e := geom_sum_mul (-z) p
  rw [hp.neg_pow, hz] at e
  change ZMod.dft f y * (1+z) = 1-z
  rw [hg]
  linear_combination -e

open Complex (I) in
lemma exp_cot_aux (x : ℝ) (hx : 0 < x) (hx' : x < Real.pi) (F : ℂ)
    (he : F * (1 - Complex.exp (-2 * x * I)) = 1 + Complex.exp (-2 * x * I)) :
    F = -I * (Real.cot x : ℂ) := by
  have hs : Complex.sin (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hx hx').ne'
  rw [Complex.ofReal_cot, Complex.cot_eq_cos_div_sin, ← mul_div_assoc, eq_div_iff hs]
  have hc : Complex.exp (-2*x*I) * Complex.exp (x*I) = Complex.exp (-(x : ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.sin, Complex.cos]
  linear_combination (-I/2 * Complex.exp (x*I)) * he + (-I/2 * (F+1)) * hc

omit [Fact p.Prime] in
lemma angle_bounds {n : ℕ} (hn : n ∈ Ico 1 p) :
    0 < Real.pi*n/(2*p) ∧ Real.pi*n/(2*p) < Real.pi/2 := by
  obtain ⟨hn, hl⟩ := mem_Ico.mp hn
  have hpos : 0 < p := by omega
  have hn0 : 0 < n := by omega
  constructor
  · positivity
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2*p)]
  have := mul_lt_mul_of_pos_left (show (n:ℝ) < p by exact_mod_cast hl) Real.pi_pos
  linarith

open Complex (I) in
lemma dft_cot (hp : Odd p) (f : ZMod p → ℂ)
    (hf : ∀ x, f x = if x = 0 then 0 else (-1 : ℂ)^x.val)
    (n : ℕ) (hn : n ∈ (Ico 1 p).filter Odd) :
    ZMod.dft f (n/2 : ZMod p) = -I * (Real.cot (Real.pi*n/(2*p)) : ℂ) := by
  obtain ⟨hi, ho⟩ := mem_filter.mp hn
  obtain ⟨hx, hx'⟩ := angle_bounds hi
  apply exp_cot_aux _ hx (by linarith [Real.pi_pos])
  have h0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hlt : 2 < p := by
      have := (Fact.out : Nat.Prime p).two_le
      have := Nat.odd_iff.mp hp
      omega
    simpa using nonzero_short (show 2 ∈ Ico 1 p from mem_Ico.mpr ⟨by decide, hlt⟩)
  let b := (p - n)/2
  have hb : b*2 + n = p := by
    have := (mem_Ico.mp hi).2
    have := Nat.odd_iff.mp hp
    have := Nat.odd_iff.mp ho
    dsimp [b]
    omega
  have hz : -((n : ZMod p)/2) = ((b : ℤ) : ZMod p) := by
    push_cast
    rw [← neg_div, div_eq_iff h2, neg_eq_iff_add_eq_zero.mpr]
    simpa [add_comm] using congrArg (fun z : ℕ => (z : ZMod p)) hb
  have hc : ZMod.stdAddChar (-(n/2 : ZMod p)) =
      -Complex.exp (-2 * (↑(Real.pi*n/(2*p)) : ℂ) * I) := by
    rw [hz, ZMod.stdAddChar_coe]
    push_cast
    have he : 2 * (Real.pi : ℂ) * I * b / p =
        (Real.pi : ℂ) * I + -2 * (Real.pi * n / (2 * (p : ℂ))) * I := by
      have e : (b:ℂ)*2 + n = p := by exact_mod_cast hb
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
      linear_combination e
    rw [he, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have e := dft_geometric hp f hf (n/2)
  rw [hc, sub_neg_eq_add, ← sub_eq_add_neg] at e
  exact e

lemma dual_coordinate {u n : ℕ} (hu : u ∈ Ico 1 p) (hn : n ∈ Ico 1 p) :
    let a := ((u : ZMod p)/n).val
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    a*n = u + s*p ∧ s < n := by
  let a := ((u : ZMod p)/n).val
  let t := a*n/p
  have ha : a < p := ZMod.val_lt _
  have ht : t < n := by
    apply (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).2
    rw [mul_comm n p]
    exact Nat.mul_lt_mul_of_pos_right ha (mem_Ico.mp hn).1
  have he : a*n = u + t*p := by
    have e : (a*n : ℕ) % p = u := by
      rw [← ZMod.val_natCast, Nat.cast_mul, show (a : ZMod p) = (u : ZMod p)/n
        from ZMod.natCast_zmod_val _, div_mul_cancel₀ _ (nonzero_short hn),
        cast_short (mem_Ico.mp hu).2]
    rw [← e, mul_comm t]
    exact (Nat.mod_add_div (a*n) p).symm
  have hcop : Nat.Coprime p n := by
    rw [Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
    exact fun hd => (mem_Ico.mp hn).2.not_ge (Nat.le_of_dvd (mem_Ico.mp hn).1 hd)
  have hb := Nat.gcd_eq_gcd_ab p n
  rw [hcop.gcd_eq_one, Nat.cast_one] at hb
  have hx : (a:ℤ)*n = u + (t:ℤ)*p := by exact_mod_cast he
  have hs : ((-Nat.gcdA p n * u) % (n : ℤ)).toNat = t := by
    have eq : -Nat.gcdA p n * u = (t:ℤ) +
        (n:ℤ) * (-(a:ℤ) * Nat.gcdA p n - (t:ℤ)*Nat.gcdB p n) := by
      linear_combination Nat.gcdA p n * hx - (t:ℤ) * hb
    rw [eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)
      (show (t:ℤ) < n by exact_mod_cast ht), Int.toNat_natCast]
  dsimp only
  rw [hs]
  exact ⟨he, ht⟩

lemma sign_count_aux {p a s n u : ℕ} (hh : p%2 = 1) (hap : a < p)
    (hepar : a%2%2 = (1+s%2%2)%2)
    (hcut : p < 2*a ↔ n ≤ 2*s ∨ (2*s+1 = n ∧ p < 2*u)) :
    (if a%2 = 1 ∧ p < 2*a then 1 else 0) - (if (p-a)%2 = 1 ∧ p < 2*(p-a) then 1 else 0) =
      ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℂ) +
        (if 2*s+1 = n ∧ p < 2*u then 1 else 0) := by
  have hbase : (if a%2 = 1 ∧ p < 2*a then 1 else 0) -
        (if (p-a)%2 = 1 ∧ p < 2*(p-a) then 1 else 0) =
      ((if p < 2*a then 1 else 0) - (s%2 : ℕ) : ℂ) := by
    by_cases he : s%2 = 0
    · have ea : a%2 = 1 := by omega
      have ep : (p-a)%2 ≠ 1 := by omega
      simp [he, ea, ep]
    · have ea : a%2 ≠ 1 := by omega
      have ep : (p-a)%2 = 1 := by omega
      simp only [show s%2 = 1 by omega, ea, ep, false_and, true_and, if_false, Nat.cast_one]
      split_ifs <;> first | norm_num1; done | exfalso; omega
  rw [hbase]
  by_cases hn : n ≤ 2*s
  · have hx : 2*s+1 ≠ n := by omega
    simp [hn, hx, hcut.mpr (.inl hn)]
  · have e : p < 2*a ↔ 2*s+1 = n ∧ p < 2*u := by tauto
    simp only [e, if_neg hn]
    ring

lemma signed_kernel (hp : Odd p) (w : ZMod p → ℂ)
    (hw : ∀ a, w a = if Odd a.val ∧ p < 2*a.val then 1 else 0)
    {u n : ℕ} (hu : u ∈ (Ico 1 p).filter Odd) (hn : n ∈ (Ico 1 p).filter Odd) :
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    w (u/n) - w (-(u/n)) =
      ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℂ) +
        (if 2*s+1 = n ∧ p < 2*u then 1 else 0) := by
  obtain ⟨hu, huo⟩ := mem_filter.mp hu
  obtain ⟨hn, hno⟩ := mem_filter.mp hn
  let a := ((u : ZMod p)/n).val
  let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
  obtain ⟨he, hs⟩ : a*n = u + s*p ∧ s < n := dual_coordinate hu hn
  have hh := Nat.odd_iff.mp hp
  have hn1 := Nat.odd_iff.mp hno
  have hu1 := Nat.odd_iff.mp huo
  have hap : a < p := ZMod.val_lt _
  have hepar := congrArg (fun x : ℕ => x%2) he
  change (a*n)%2 = (u+s*p)%2 at hepar
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod s p, hh, hn1, hu1, mul_one, mul_one] at hepar
  have h₁ := mem_Ico.mp hu
  have h₂ := mem_Ico.mp hn
  have hcut : p < 2*a ↔ n ≤ 2*s ∨ (2*s+1 = n ∧ p < 2*u) := by
    rw [← Nat.mul_lt_mul_right (show 0 < n by omega), mul_assoc, he]
    by_cases hg : n ≤ 2*s
    · have := Nat.mul_le_mul_right p hg
      rw [mul_comm p n]
      constructor
      · exact fun _ => Or.inl hg
      · intro _
        nlinarith
    by_cases hm : 2*s+1 = n
    · rw [← hm]
      simp only [hm, or_iff_right hg, true_and]
      constructor <;> intro h <;> nlinarith
    · have := Nat.mul_le_mul_right p (show 2*s+2 ≤ n by omega)
      constructor
      · intro h
        exfalso
        nlinarith
      · tauto
  have : NeZero ((u : ZMod p)/n) := ⟨div_ne_zero (nonzero_short hu) (nonzero_short hn)⟩
  dsimp only
  rw [hw, hw, ZMod.val_neg_of_ne_zero]
  simp only [Nat.odd_iff]
  change (if a%2 = 1 ∧ p < 2*a then 1 else 0) - (if (p-a)%2 = 1 ∧ p < 2*(p-a) then 1 else 0) =
      ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℂ) +
        (if 2*s+1 = n ∧ p < 2*u then 1 else 0)
  exact sign_count_aux hh hap hepar hcut

/-- The signed part has mean zero over one full period of odd numerators.
There is no sign restriction on the multiplier c. -/
lemma centered_row (c : ℤ) {n : ℕ} (hn : Odd n) :
    (∑ j ∈ range n, let s := (c * (2*(j : ℤ)+1) % (n : ℤ)).toNat
                    ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℤ)) = 0 := by
  let g (j : ℕ) : ℤ :=
    let s := (c * (2*(j : ℤ)+1) % (n : ℤ)).toNat
    (if n ≤ 2*s then 1 else 0) - (s%2 : ℕ)
  change (∑ j ∈ range n, g j) = 0
  have ho := Nat.odd_iff.mp hn
  have hn0 : (0 : ℤ) < n := by omega
  have hrefl (j : ℕ) (hj : j ∈ range n) : g (n-1-j) = -g j := by
    rw [mem_range] at hj
    let v := c * (2*(j : ℤ)+1)
    have e : c * (2*((n-1-j : ℕ) : ℤ)+1) = -v + 2*c*n := by
      dsimp [v]
      push_cast [show 1 ≤ n by omega, show j ≤ n-1 by omega]
      ring
    have h0 := Int.emod_nonneg v hn0.ne'
    have hl := Int.emod_lt_of_pos v hn0
    dsimp only [g]
    rw [e, Int.add_mul_emod_self_right, Int.neg_emod]
    change (let s := (if (n:ℤ) ∣ v then 0 else (n : ℤ).natAbs - v % n).toNat
            ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℤ)) =
      -(let s := (v % (n:ℤ)).toNat
        ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℤ))
    by_cases hd : (n : ℤ) ∣ v
    · rw [if_pos hd, Int.emod_eq_zero_of_dvd hd]
      dsimp
      omega
    rw [if_neg hd, Int.natAbs_natCast]
    have hne : v % (n : ℤ) ≠ 0 := fun e => hd (Int.dvd_of_emod_eq_zero e)
    dsimp only
    split_ifs <;> omega
  have hsum : ∑ j ∈ range n, g (n-1-j) = ∑ j ∈ range n, -g j :=
    sum_congr rfl hrefl
  rw [sum_range_reflect, sum_neg_distrib] at hsum
  omega

/-- Exact upper-block formula, including the nonnegative correction on a single
residue class of numerators in each row. -/
lemma upper_transform (hp : Odd p) (K : ℕ → ℝ)
    (hK : ∀ n, K n = Real.cot (Real.pi*n/(2*p)))
    (B : ℕ → ℕ → ℝ)
    (hB : ∀ n u, B n u =
      let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
      ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℝ) +
        (if 2*s+1 = n ∧ p < 2*u then 1 else 0)) :
    (p : ℝ) * ((∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a),
        ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p) : ℤ) : ℝ) =
      2 * ∑ n ∈ (Ico 1 p).filter Odd, ∑ u ∈ (Ico 1 p).filter Odd,
          B n u * K n * K u := by
  let O := (Ico 1 p).filter Odd
  let A := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let f := fun x : ZMod p => if x = 0 then 0 else (-1 : ℂ)^x.val
  let w := fun a : ZMod p => if Odd a.val ∧ p < 2*a.val then (1 : ℂ) else 0
  have hf := sign_odd hp f (fun _ => rfl)
  have hd := ZMod.dft_odd_iff.mpr hf
  have hv (a : ℕ) (ha : a ∈ A) :
      (p : ℂ) * ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p) : ℤ) : ℂ) =
        -2 * ∑ n ∈ O, ZMod.dft f (n/2 : ZMod p) * ZMod.dft f (a*n/2 : ZMod p) := by
    obtain ⟨ha, ho, _⟩ := mem_filter.mp ha
    rw [← sign_correlation hp f (fun _ => rfl) a
      (mem_Ico.mpr ⟨le_trans (by decide) (mem_Ico.mp ha).1, (mem_Ico.mp ha).2⟩) ho]
    exact folded_correlation hp f hf a
  have hr (n : ℕ) (hn : n ∈ O) :
      (∑ a ∈ A, ZMod.dft f (n/2 : ZMod p) * ZMod.dft f (a*n/2 : ZMod p)) =
      -(∑ u ∈ O, ((B n u : ℂ) * (K n : ℂ) * (K u : ℂ))) := by
    rw [← mul_sum, weighted_row hp _ hd w (fun _ => rfl) n (mem_filter.mp hn).1,
      mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro u hu
    have hb : w (u/n) - w (-(u/n)) = (B n u : ℂ) := by
      rw [signed_kernel hp w (fun _ => rfl) hu hn, hB]
      dsimp only
      push_cast
      split_ifs <;> simp
    rw [hb, dft_cot hp f (fun _ => rfl) n hn, dft_cot hp f (fun _ => rfl) u hu, ← hK, ← hK]
    linear_combination ((B n u : ℂ) * (K n : ℂ) * (K u : ℂ)) * Complex.I_sq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  simp only [Int.cast_sum (R := ℂ), Complex.ofReal_sum, Complex.ofReal_mul]
  rw [mul_sum]
  trans ∑ a ∈ A, (-2 : ℂ) * ∑ n ∈ O,
    ZMod.dft f (n/2 : ZMod p) * ZMod.dft f (a*n/2 : ZMod p)
  · apply sum_congr rfl
    intro a ha
    simpa only [Int.cast_sum] using hv a ha
  rw [← mul_sum, sum_comm, sum_congr rfl hr, sum_neg_distrib]
  ring

omit [Fact p.Prime] in
/-- Subtract the one Euclidean step on the chosen block. -/
lemma block_step (hp : p.Prime) :
    (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a),
        ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) =
      (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a),
        ∑ j ∈ Ico 1 (p%a), (-1 : ℤ)^(a*j/(p%a))) +
        ((Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)).card := by
  let A := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  have hc : (A.card : ℤ) = ∑ _ ∈ A, (1 : ℤ) := by simp
  rw [hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hr, ho, ht⟩ := mem_filter.mp ha
  rw [mem_Ico] at hr
  have hd : p/a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [F_step a p (by omega) (coprime_mod p a hp (by omega) hr.2).2, if_pos ho, hd,
    Nat.cast_one, add_comm]

/-- The signed short rows and the positive correction on the central residue.
The short row ends at seven times its denominator. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p →
  let O := (Ico 1 p).filter Odd
  let K (u : ℕ) := Real.cot (Real.pi*u/(2*p))
  let M := ∑ n ∈ O, ((p/n : ℕ) : ℝ)
  let A := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let C (n u : ℕ) : ℝ :=
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    (if u < 7*n then ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℝ) else 0) +
    (if 2*s+1 = n ∧ p < 2*u then 1 else 0)
  25 * (p : ℝ) * A.card ≤
    50 * (∑ n ∈ O, ∑ u ∈ O, C n u * K n * K u) + 8 * p * M

/-- One row beyond the cutoff. This estimate only needs cancellation of
complete periods, the size of a partial period, and monotonicity. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p →
  ∀ n ∈ (Ico 1 p).filter Odd,
  let K (u : ℕ) := Real.cot (Real.pi*u/(2*p))
  let D (u : ℕ) : ℝ :=
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    if u < 7*n then 0 else ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℝ)
  0 ≤ 25 * (∑ u ∈ (Ico 1 p).filter Odd, D u * K n * K u) +
    (p : ℝ) * (p/n : ℕ)

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2.H1 := by
  intro h₁ h₂ p hp h2
  have : Fact p.Prime := ⟨hp⟩
  let O := (Ico 1 p).filter Odd
  let A := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let K (u : ℕ) := Real.cot (Real.pi*u/(2*p))
  let C (n u : ℕ) : ℝ :=
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    (if u < 7*n then ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℝ) else 0) +
    (if 2*s+1 = n ∧ p < 2*u then 1 else 0)
  let D (n u : ℕ) : ℝ :=
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    if u < 7*n then 0 else ((if n ≤ 2*s then 1 else 0) - (s%2 : ℕ) : ℝ)
  let M := ∑ n ∈ O, ((p/n : ℕ) : ℝ)
  have hC : 25 * (p : ℝ) * A.card ≤
      50 * (∑ n ∈ O, ∑ u ∈ O, C n u * K n * K u) + 8 * p * M := h₁ p hp h2
  have hD : 0 ≤ 25 * (∑ n ∈ O, ∑ u ∈ O, D n u * K n * K u) + (p : ℝ)*M := by
    unfold M
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_nonneg (fun n hn => h₂ p hp h2 n hn)
  have ht := upper_transform (hp.odd_of_ne_two h2.ne') K (fun _ => rfl)
    (fun n u => C n u + D n u) (by
      intro n u
      dsimp only [C, D]
      split_ifs <;> ring)
  rw [block_step hp, Int.cast_add, Int.cast_natCast] at ht
  simp only [add_mul, sum_add_distrib] at ht
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hg : (0:ℝ) ≤
      5 * ((∑ a ∈ A, ∑ j ∈ Ico 1 (p%a), (-1 : ℤ)^(a*j/(p%a)) : ℤ) : ℝ) + 2*M := by
    apply nonneg_of_mul_nonneg_right _ hp0
    change (p : ℝ) * (_ + A.card) = 2 * ((∑ n ∈ O, ∑ u ∈ O, C n u * K n * K u) +
      (∑ n ∈ O, ∑ u ∈ O, D n u * K n * K u)) at ht
    linarith only [ht, hC, hD]
  dsimp only [M, O, A] at hg
  apply (Int.cast_le (R := ℝ)).mp
  push_cast at hg ⊢
  exact hg

end

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3
