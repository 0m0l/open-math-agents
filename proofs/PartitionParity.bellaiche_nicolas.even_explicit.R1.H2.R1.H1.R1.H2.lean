import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1_H1_R1

/-!
# Proof of `H2` (Nicolas and Serre, Corollaire 5.3)

We prove that if `f` lies in the span over `ZMod 2` of the odd powers of
`Δ = ∑_{j odd} q^(j^2)` and `T_3 f = 0`, `T_5 f = 0`, then `f = 0 ∨ f = Δ`.
-/

namespace OMA.Proof_PartitionParity_H2

open Finset PowerSeries
open scoped Classical

/- ### Section 1: Basic definitions, `U_p`, `V_p`, `T_p`, Frobenius, and `Δ` -/

noncomputable def deltaPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun i : ℕ => if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0

noncomputable def Up (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n : ℕ => PowerSeries.coeff (p * n) f

noncomputable def Vp (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n : ℕ => if p ∣ n then PowerSeries.coeff (n / p) f else 0

noncomputable def Tp (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0

lemma coeff_deltaPS (i : ℕ) :
    PowerSeries.coeff i deltaPS =
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0 :=
  PowerSeries.coeff_mk _ _

lemma coeff_Up (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (Up p f) = PowerSeries.coeff (p * n) f :=
  PowerSeries.coeff_mk _ _

lemma coeff_Vp (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (Vp p f) = if p ∣ n then PowerSeries.coeff (n / p) f else 0 :=
  PowerSeries.coeff_mk _ _

lemma Tp_eq_Up_add_Vp (p : ℕ) (f : PowerSeries (ZMod 2)) :
    Tp p f = Up p f + Vp p f := by
  ext n
  simp [Tp, Up, Vp]

lemma Up_zero (p : ℕ) : Up p 0 = 0 := by
  ext n; simp [Up]

lemma Up_add (p : ℕ) (f g : PowerSeries (ZMod 2)) : Up p (f + g) = Up p f + Up p g := by
  ext n; simp [Up]

lemma Up_smul (p : ℕ) (c : ZMod 2) (f : PowerSeries (ZMod 2)) :
    Up p (c • f) = c • Up p f := by
  ext n; simp [Up]

lemma Vp_zero (p : ℕ) : Vp p 0 = 0 := by
  ext n; simp [Vp]

lemma Vp_one (p : ℕ) (hp : 0 < p) : Vp p 1 = 1 := by
  ext n
  rw [coeff_Vp]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [PowerSeries.coeff_one, PowerSeries.coeff_one, if_neg hn]
    split_ifs with hd hdiv
    · exfalso
      obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k hp] at hdiv
      exact hn (by rw [hdiv, mul_zero])
    · rfl
    · rfl

lemma Vp_add (p : ℕ) (f g : PowerSeries (ZMod 2)) : Vp p (f + g) = Vp p f + Vp p g := by
  ext n
  simp only [map_add, coeff_Vp]
  split_ifs <;> ring

lemma Vp_smul (p : ℕ) (c : ZMod 2) (f : PowerSeries (ZMod 2)) :
    Vp p (c • f) = c • Vp p f := by
  ext n
  simp only [map_smul, coeff_Vp, smul_eq_mul]
  split_ifs <;> ring

lemma Vp_mul (p : ℕ) (hp : 0 < p) (f g : PowerSeries (ZMod 2)) :
    Vp p (f * g) = Vp p f * Vp p g := by
  ext n
  rw [coeff_Vp]
  by_cases hd : p ∣ n
  · rw [if_pos hd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hp]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun b : ℕ × ℕ => p ∣ b.1 ∧ p ∣ b.2)]
    · refine Finset.sum_nbij' (fun b => (b.1 / p, b.2 / p)) (fun a => (p * a.1, p * a.2))
        ?_ ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb ⊢
        obtain ⟨hsum, ⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hb
        rw [h1, h2, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
        exact Nat.eq_of_mul_eq_mul_left hp (by rw [mul_add, ← h1, ← h2, hsum])
      · intro a ha
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, ha], dvd_mul_right p a.1, dvd_mul_right p a.2⟩
      · intro b hb
        simp only [Finset.mem_filter] at hb
        ext
        · exact Nat.mul_div_cancel' hb.2.1
        · exact Nat.mul_div_cancel' hb.2.2
      · intro a _
        ext <;> exact Nat.mul_div_cancel_left _ hp
      · intro b hb
        simp only [Finset.mem_filter] at hb
        rw [coeff_Vp, coeff_Vp, if_pos hb.2.1, if_pos hb.2.2]
    · intro b _ hne
      rw [coeff_Vp, coeff_Vp] at hne
      by_contra hnot
      push Not at hnot
      by_cases h1 : p ∣ b.1
      · rw [if_neg (hnot h1), mul_zero] at hne; exact hne rfl
      · rw [if_neg h1, zero_mul] at hne; exact hne rfl
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    rw [coeff_Vp, coeff_Vp]
    by_cases h1 : p ∣ b.1
    · have h2 : ¬ p ∣ b.2 := fun h2 => hd (by rw [← hb]; exact dvd_add h1 h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma Vp_pow (p : ℕ) (hp : 0 < p) (f : PowerSeries (ZMod 2)) (k : ℕ) :
    Vp p (f ^ k) = (Vp p f) ^ k := by
  induction k with
  | zero => simp [Vp_one p hp]
  | succ k ih => rw [pow_succ, pow_succ, Vp_mul p hp, ih]

lemma Up_Vp_mul (p : ℕ) (hp : 0 < p) (g h : PowerSeries (ZMod 2)) :
    Up p (Vp p g * h) = g * Up p h := by
  ext n
  rw [coeff_Up, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun b : ℕ × ℕ => p ∣ b.1)]
  · refine Finset.sum_nbij' (fun b => (b.1 / p, b.2 / p)) (fun a => (p * a.1, p * a.2))
      ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb ⊢
      obtain ⟨hsum, ⟨k1, h1⟩⟩ := hb
      have hk1 : k1 ≤ n := Nat.le_of_mul_le_mul_left (by omega : p * k1 ≤ p * n) hp
      have h2 : b.2 = p * (n - k1) := by
        have hmul : p * k1 + p * (n - k1) = p * n := by rw [← mul_add, Nat.add_sub_of_le hk1]
        omega
      rw [h1, h2, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
      exact Nat.add_sub_of_le hk1
    · intro a ha
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by rw [← mul_add, ha], dvd_mul_right p a.1⟩
    · intro b hb
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb
      obtain ⟨hsum, ⟨k1, h1⟩⟩ := hb
      have hk1 : k1 ≤ n := Nat.le_of_mul_le_mul_left (by omega : p * k1 ≤ p * n) hp
      have h2 : b.2 = p * (n - k1) := by
        have hmul : p * k1 + p * (n - k1) = p * n := by rw [← mul_add, Nat.add_sub_of_le hk1]
        omega
      ext
      · rw [h1, Nat.mul_div_cancel_left _ hp]
      · rw [h2, Nat.mul_div_cancel_left _ hp]
    · intro a _
      ext <;> exact Nat.mul_div_cancel_left _ hp
    · intro b hb
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb
      obtain ⟨hsum, ⟨k1, h1⟩⟩ := hb
      have hk1 : k1 ≤ n := Nat.le_of_mul_le_mul_left (by omega : p * k1 ≤ p * n) hp
      have h2 : b.2 = p * (n - k1) := by
        have hmul : p * k1 + p * (n - k1) = p * n := by rw [← mul_add, Nat.add_sub_of_le hk1]
        omega
      rw [coeff_Vp, if_pos ⟨k1, h1⟩, coeff_Up, h1, h2,
        Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
  · intro b _ hne
    rw [coeff_Vp] at hne
    by_contra hnot
    rw [if_neg hnot, zero_mul] at hne
    exact hne rfl

lemma Tp_zero (p : ℕ) : Tp p 0 = 0 := by
  rw [Tp_eq_Up_add_Vp, Up_zero, Vp_zero, add_zero]

lemma Tp_add (p : ℕ) (f g : PowerSeries (ZMod 2)) : Tp p (f + g) = Tp p f + Tp p g := by
  rw [Tp_eq_Up_add_Vp, Up_add, Vp_add, Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp]; ring

lemma Tp_smul (p : ℕ) (c : ZMod 2) (f : PowerSeries (ZMod 2)) :
    Tp p (c • f) = c • Tp p f := by
  rw [Tp_eq_Up_add_Vp, Up_smul, Vp_smul, Tp_eq_Up_add_Vp, smul_add]

lemma charTwo_add_self (x : PowerSeries (ZMod 2)) : x + x = 0 := by
  ext n; simp [CharTwo.add_self_eq_zero]

lemma charTwo_sq_add (x y : PowerSeries (ZMod 2)) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
  rw [h, charTwo_add_self, add_zero]

lemma charTwo_pow_two_pow_add (s : ℕ) (x y : PowerSeries (ZMod 2)) :
    (x + y) ^ (2 ^ s) = x ^ (2 ^ s) + y ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, ih, charTwo_sq_add, ← pow_mul, ← pow_mul]

lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  rw [pow_two, PowerSeries.coeff_mul]
  by_cases he : Even n
  · obtain ⟨m, rfl⟩ := he
    rw [if_pos ⟨m, rfl⟩, show (m + m) / 2 = m by omega]
    have hmem : (m, m) ∈ Finset.HasAntidiagonal.antidiagonal (m + m) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (m + m)).erase (m, m),
        PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f = 0 := by
      refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
      · intro a _
        rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
        exact CharTwo.add_self_eq_zero _
      · intro a ha _ hswap
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at ha
        have h12 : a.2 = a.1 := congrArg Prod.fst hswap
        apply ha.1
        ext <;> omega
      · intro a ha
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
        refine ⟨?_, by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact ha.2⟩
        intro h; apply ha.1; ext
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      · intro a _; exact Prod.swap_swap a
    rw [hrest, add_zero]
    have hsq : ∀ c : ZMod 2, c * c = c := by decide
    exact hsq _
  · rw [if_neg he]
    refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
    · intro a _
      rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
      exact CharTwo.add_self_eq_zero _
    · intro a ha _ hswap
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
      have h12 : a.2 = a.1 := congrArg Prod.fst hswap
      exact he ⟨a.1, by omega⟩
    · intro a ha
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
      rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact ha
    · intro a _; exact Prod.swap_swap a

lemma sq_injective_zmod2 {f g : PowerSeries (ZMod 2)} (h : f ^ 2 = g ^ 2) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (2 * n)) h
  rw [coeff_sq_zmod2, coeff_sq_zmod2, if_pos ⟨n, by omega⟩, if_pos ⟨n, by omega⟩,
    show 2 * n / 2 = n by omega] at hn
  exact hn

lemma Up_sq_odd {p : ℕ} (hp : Odd p) (f : PowerSeries (ZMod 2)) :
    Up p (f ^ 2) = (Up p f) ^ 2 := by
  ext n
  rw [coeff_Up, coeff_sq_zmod2, coeff_sq_zmod2]
  have hev : Even (p * n) ↔ Even n := by
    rw [Nat.even_mul]
    exact or_iff_right (Nat.not_even_iff_odd.mpr hp)
  by_cases hn : Even n
  · rw [if_pos (hev.mpr hn), if_pos hn, coeff_Up]
    obtain ⟨m, rfl⟩ := hn
    rw [show p * (m + m) = 2 * (p * m) by ring, Nat.mul_div_cancel_left _ (by omega),
      show (m + m) / 2 = m by omega]
  · rw [if_neg (fun h => hn (hev.mp h)), if_neg hn]

lemma Tp_sq_odd {p : ℕ} (hp : Odd p) (hp0 : 0 < p) (f : PowerSeries (ZMod 2)) :
    Tp p (f ^ 2) = (Tp p f) ^ 2 := by
  rw [Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp, Up_sq_odd hp, Vp_pow p hp0, charTwo_sq_add]

lemma Up_deltaPS_prime {p : ℕ} (hp : p.Prime) (hpo : Odd p) :
    Up p deltaPS = Vp p deltaPS := by
  have key : ∀ n : ℕ, (∃ j : ℕ, Odd j ∧ p * n = j ^ 2) ↔
      (p ∣ n ∧ ∃ j : ℕ, Odd j ∧ n / p = j ^ 2) := by
    intro n
    constructor
    · rintro ⟨j, hj, hjn⟩
      have hpj : p ∣ j := hp.dvd_of_dvd_pow (Dvd.intro n hjn)
      obtain ⟨c, rfl⟩ := hpj
      have hn : n = p * c ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [hjn]; ring
      refine ⟨⟨c ^ 2, hn⟩, c, (Nat.odd_mul.mp hj).2, ?_⟩
      rw [hn, Nat.mul_div_cancel_left _ hp.pos]
    · rintro ⟨⟨s, rfl⟩, c, hc, hsc⟩
      rw [Nat.mul_div_cancel_left _ hp.pos] at hsc
      exact ⟨p * c, hpo.mul hc, by rw [hsc]; ring⟩
  ext n
  rw [coeff_Up, coeff_Vp, coeff_deltaPS]
  by_cases hA : ∃ j : ℕ, Odd j ∧ p * n = j ^ 2
  · obtain ⟨hpn, hB⟩ := (key n).mp hA
    rw [if_pos hA, if_pos hpn, coeff_deltaPS, if_pos hB]
  · rw [if_neg hA]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn, coeff_deltaPS, if_neg (fun hB => hA ((key n).mpr ⟨hpn, hB⟩))]
    · rw [if_neg hpn]

lemma Tp_deltaPS_prime {p : ℕ} (hp : p.Prime) (hpo : Odd p) :
    Tp p deltaPS = 0 := by
  rw [Tp_eq_Up_add_Vp, Up_deltaPS_prime hp hpo, charTwo_add_self]

lemma Up_one (p : ℕ) (hp : 0 < p) : Up p 1 = 1 := by
  ext n
  rw [coeff_Up, PowerSeries.coeff_one, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, if_neg (mul_ne_zero hp.ne' hn)]

lemma Tp_one (p : ℕ) (hp : 0 < p) : Tp p 1 = 0 := by
  rw [Tp_eq_Up_add_Vp, Up_one p hp, Vp_one p hp, charTwo_add_self]

lemma coeff_deltaPS_zero : PowerSeries.coeff 0 deltaPS = 0 := by
  rw [coeff_deltaPS, if_neg]
  rintro ⟨j, hj, h0⟩
  have : j = 0 := by nlinarith
  subst this
  exact Nat.not_odd_zero hj

lemma coeff_deltaPS_one : PowerSeries.coeff 1 deltaPS = 1 := by
  rw [coeff_deltaPS, if_pos ⟨1, ⟨0, rfl⟩, by norm_num⟩]

lemma coeff_deltaPS_pow_lt (k i : ℕ) (hi : i < k) :
    PowerSeries.coeff i (deltaPS ^ k) = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_deltaPS_zero, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

lemma coeff_deltaPS_pow_self (k : ℕ) :
    PowerSeries.coeff k (deltaPS ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hmem : (k, 1) ∈ Finset.HasAntidiagonal.antidiagonal (k + 1) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [Finset.sum_eq_single (k, 1)]
    · rw [ih, coeff_deltaPS_one, one_mul]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_deltaPS_zero, mul_zero]
      · have hlt : x.1 < k := by
          rcases x with ⟨x1, x2⟩
          dsimp only at hx hx2 hne ⊢
          have : x2 ≠ 1 := fun h => hne (by ext <;> omega)
          omega
        rw [coeff_deltaPS_pow_lt k x.1 hlt, zero_mul]
    · intro h; exact absurd hmem h

/- ### Section 2: Shared `a^2 + 3 b^2` involution and Level-3 modular equation -/

/-- The explicit involution on pairs `(a, b)` of positive odd integers with fixed `a^2 + 3 b^2`. -/
def phi3 (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 % 4 = x.2 % 4 then
    ((if x.1 ≥ 3 * x.2 then x.1 - 3 * x.2 else 3 * x.2 - x.1) / 2, (x.1 + x.2) / 2)
  else
    ((x.1 + 3 * x.2) / 2, (if x.1 ≥ x.2 then x.1 - x.2 else x.2 - x.1) / 2)

lemma phi3_sq (x : ℕ × ℕ) (ha : Odd x.1) (hb : Odd x.2) :
    (phi3 x).1 ^ 2 + 3 * (phi3 x).2 ^ 2 = x.1 ^ 2 + 3 * x.2 ^ 2 := by
  rcases x with ⟨a, b⟩
  rw [Nat.odd_iff] at ha hb
  unfold phi3
  dsimp only
  split_ifs with h1 h2 h3
  · have hdiv1 : 2 ∣ a - 3 * b := by omega
    have hdiv2 : 2 ∣ a + b := by omega
    have e1 : 2 * ((a - 3 * b) / 2) = a - 3 * b := Nat.mul_div_cancel' hdiv1
    have e2 : 2 * ((a + b) / 2) = a + b := Nat.mul_div_cancel' hdiv2
    zify [h2] at e1 e2 ⊢
    nlinarith
  · have hdiv1 : 2 ∣ 3 * b - a := by omega
    have hdiv2 : 2 ∣ a + b := by omega
    have e1 : 2 * ((3 * b - a) / 2) = 3 * b - a := Nat.mul_div_cancel' hdiv1
    have e2 : 2 * ((a + b) / 2) = a + b := Nat.mul_div_cancel' hdiv2
    have hle : a ≤ 3 * b := by omega
    zify [hle] at e1 e2 ⊢
    nlinarith
  · have hdiv1 : 2 ∣ a + 3 * b := by omega
    have hdiv2 : 2 ∣ a - b := by omega
    have e1 : 2 * ((a + 3 * b) / 2) = a + 3 * b := Nat.mul_div_cancel' hdiv1
    have e2 : 2 * ((a - b) / 2) = a - b := Nat.mul_div_cancel' hdiv2
    zify [h3] at e1 e2 ⊢
    nlinarith
  · have hdiv1 : 2 ∣ a + 3 * b := by omega
    have hdiv2 : 2 ∣ b - a := by omega
    have e1 : 2 * ((a + 3 * b) / 2) = a + 3 * b := Nat.mul_div_cancel' hdiv1
    have e2 : 2 * ((b - a) / 2) = b - a := Nat.mul_div_cancel' hdiv2
    have hle : a ≤ b := by omega
    zify [hle] at e1 e2 ⊢
    nlinarith

lemma phi3_odd (x : ℕ × ℕ) (ha : Odd x.1) (hb : Odd x.2) :
    Odd (phi3 x).1 ∧ Odd (phi3 x).2 := by
  rcases x with ⟨a, b⟩
  dsimp only at ha hb ⊢
  simp only [Nat.odd_iff] at ha hb ⊢
  unfold phi3
  dsimp only
  split_ifs <;> omega

lemma phi3_invol (x : ℕ × ℕ) (ha : Odd x.1) (hb : Odd x.2) :
    phi3 (phi3 x) = x := by
  rcases x with ⟨a, b⟩
  rw [Nat.odd_iff] at ha hb
  dsimp only at ha hb
  by_cases h1 : a % 4 = b % 4
  · by_cases h2 : a ≥ 3 * b
    · have hp : phi3 (a, b) = ((a - 3 * b) / 2, (a + b) / 2) := by
        unfold phi3; simp [h1, h2]
      rw [hp]; unfold phi3; dsimp only
      split_ifs <;> ext <;> omega
    · have hp : phi3 (a, b) = ((3 * b - a) / 2, (a + b) / 2) := by
        unfold phi3; simp [h1, h2]
      rw [hp]; unfold phi3; dsimp only
      split_ifs <;> ext <;> omega
  · by_cases h2 : a ≥ b
    · have hp : phi3 (a, b) = ((a + 3 * b) / 2, (a - b) / 2) := by
        unfold phi3; simp [h1, h2]
      rw [hp]; unfold phi3; dsimp only
      split_ifs <;> ext <;> omega
    · have hp : phi3 (a, b) = ((a + 3 * b) / 2, (b - a) / 2) := by
        unfold phi3; simp [h1, h2]
      rw [hp]; unfold phi3; dsimp only
      split_ifs <;> ext <;> omega

lemma phi3_fixed_iff (x : ℕ × ℕ) (ha : Odd x.1) (hb : Odd x.2) :
    phi3 x = x ↔ x.1 = x.2 ∨ x.1 = 3 * x.2 := by
  rcases x with ⟨a, b⟩
  rw [Nat.odd_iff] at ha hb
  unfold phi3
  dsimp only
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    split_ifs at h1 h2 <;> omega
  · rintro (rfl | rfl)
    · rw [if_pos rfl, if_neg (by omega)]; ext <;> omega
    · rw [if_neg (by omega), if_pos (by omega)]; ext <;> omega

lemma level3_mod_eq :
    (deltaPS + Vp 3 deltaPS) ^ 4 = deltaPS * Vp 3 deltaPS := by
  have h4 : (deltaPS + Vp 3 deltaPS) ^ 4 = deltaPS ^ 4 + (Vp 3 deltaPS) ^ 4 := by
    simpa using charTwo_pow_two_pow_add 2 deltaPS (Vp 3 deltaPS)
  rw [h4]
  ext n
  rw [map_add, PowerSeries.coeff_mul]
  -- Left-hand side: indicator of (∃ j odd, n = 4 j^2) + indicator of (∃ j odd, n = 12 j^2)
  have hL1 : PowerSeries.coeff n (deltaPS ^ 4) =
      if ∃ j : ℕ, Odd j ∧ n = 4 * j ^ 2 then (1 : ZMod 2) else 0 := by
    rw [show deltaPS ^ 4 = (deltaPS ^ 2) ^ 2 by ring, coeff_sq_zmod2]
    by_cases he : Even n
    · rw [if_pos he, coeff_sq_zmod2]
      by_cases he2 : Even (n / 2)
      · rw [if_pos he2, coeff_deltaPS]
        have hiff : (∃ j : ℕ, Odd j ∧ n / 2 / 2 = j ^ 2) ↔ (∃ j : ℕ, Odd j ∧ n = 4 * j ^ 2) := by
          obtain ⟨m, rfl⟩ := he
          rw [show (m + m) / 2 = m by omega] at he2 ⊢
          obtain ⟨k, rfl⟩ := he2
          rw [show (k + k) / 2 = k by omega]
          constructor
          · rintro ⟨j, hj, hkj⟩; exact ⟨j, hj, by omega⟩
          · rintro ⟨j, hj, hkj⟩; exact ⟨j, hj, by omega⟩
        simp only [hiff]
      · rw [if_neg he2, if_neg]
        rintro ⟨j, _, rfl⟩
        exact he2 ⟨j ^ 2, by omega⟩
    · rw [if_neg he, if_neg]
      rintro ⟨j, _, rfl⟩
      exact he ⟨2 * j ^ 2, by omega⟩
  have hL2 : PowerSeries.coeff n ((Vp 3 deltaPS) ^ 4) =
      if ∃ j : ℕ, Odd j ∧ n = 12 * j ^ 2 then (1 : ZMod 2) else 0 := by
    rw [← Vp_pow 3 (by omega), coeff_Vp]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, show PowerSeries.coeff (n / 3) (deltaPS ^ 4) =
        if ∃ j : ℕ, Odd j ∧ n / 3 = 4 * j ^ 2 then (1 : ZMod 2) else 0 by
          rw [show deltaPS ^ 4 = (deltaPS ^ 2) ^ 2 by ring, coeff_sq_zmod2]
          by_cases he : Even (n / 3)
          · rw [if_pos he, coeff_sq_zmod2]
            by_cases he2 : Even (n / 3 / 2)
            · rw [if_pos he2, coeff_deltaPS]
              obtain ⟨m, hm⟩ := he
              rw [hm, show (m + m) / 2 = m by omega] at he2 ⊢
              obtain ⟨k, rfl⟩ := he2
              rw [show (k + k) / 2 = k by omega]
              have hiff : (∃ j : ℕ, Odd j ∧ k = j ^ 2) ↔ (∃ j : ℕ, Odd j ∧ k + k + (k + k) = 4 * j ^ 2) := by
                constructor
                · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by omega⟩
                · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by omega⟩
              simp only [hiff]
            · rw [if_neg he2, if_neg]
              rintro ⟨j, _, h⟩; exact he2 ⟨j ^ 2, by omega⟩
          · rw [if_neg he, if_neg]
            rintro ⟨j, _, h⟩; exact he ⟨2 * j ^ 2, by omega⟩]
      have hiff : (∃ j : ℕ, Odd j ∧ n / 3 = 4 * j ^ 2) ↔ (∃ j : ℕ, Odd j ∧ n = 12 * j ^ 2) := by
        obtain ⟨m, rfl⟩ := h3
        rw [Nat.mul_div_cancel_left m (by omega)]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by omega⟩
        · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by omega⟩
      simp only [hiff]
    · rw [if_neg h3, if_neg]
      rintro ⟨j, _, rfl⟩
      exact h3 ⟨4 * j ^ 2, by ring⟩
  rw [hL1, hL2]
  -- Right-hand side: count pairs `(a, b)` of odd numbers with `a^2 + 3 b^2 = n`
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      fun x => Odd x.1 ∧ Odd x.2 ∧ x.1 ^ 2 + 3 * x.2 ^ 2 = n
  have hRHS : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff x.1 deltaPS * PowerSeries.coeff x.2 (Vp 3 deltaPS)) =
      (S.card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hsum_filter :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff x.1 deltaPS * PowerSeries.coeff x.2 (Vp 3 deltaPS) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x =>
            (∃ a : ℕ, Odd a ∧ x.1 = a ^ 2) ∧ (∃ b : ℕ, Odd b ∧ x.2 = 3 * b ^ 2)), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coeff_deltaPS, coeff_Vp]
      have h2 : (if 3 ∣ x.2 then PowerSeries.coeff (x.2 / 3) deltaPS else (0 : ZMod 2)) =
          if ∃ b : ℕ, Odd b ∧ x.2 = 3 * b ^ 2 then 1 else 0 := by
        by_cases h3 : 3 ∣ x.2
        · rw [if_pos h3, coeff_deltaPS]
          obtain ⟨m, hm⟩ := h3
          rw [hm, Nat.mul_div_cancel_left m (by omega)]
          have hiff : (∃ j : ℕ, Odd j ∧ m = j ^ 2) ↔ (∃ b : ℕ, Odd b ∧ 3 * m = 3 * b ^ 2) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
            · rintro ⟨b, hb, h⟩; exact ⟨b, hb, by omega⟩
          simp only [hiff]
        · rw [if_neg h3, if_neg]
          rintro ⟨b, _, hb⟩; exact h3 ⟨b ^ 2, hb⟩
      rw [h2]
      split_ifs <;> simp_all
    rw [hsum_filter]
    symm
    refine Finset.sum_nbij (fun p => (p.1 ^ 2, 3 * p.2 ^ 2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨hp.2.2.2, ⟨p.1, hp.2.1, rfl⟩, ⟨p.2, hp.2.2.1, rfl⟩⟩
    · intro p1 _ p2 _ heq
      have h1 : p1.1 ^ 2 = p2.1 ^ 2 := congrArg Prod.fst heq
      have h2 : 3 * p1.2 ^ 2 = 3 * p2.2 ^ 2 := congrArg Prod.snd heq
      ext <;> nlinarith
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨hsum, ⟨a, ha, hx1⟩, ⟨b, hb, hx2⟩⟩ := hx
      refine ⟨(a, b), ?_, by ext <;> [exact hx1.symm; exact hx2.symm]⟩
      rw [Finset.mem_coe]
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ha, hb, by omega⟩
      · nlinarith
      · nlinarith
    · intro _ _; rfl
  rw [hRHS]
  -- Split S into fixed points and non-fixed points of phi3
  set F := S.filter fun x => phi3 x = x
  set M := S.filter fun x => phi3 x ≠ x
  have hM_even : (M.card : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_involution (fun x _ => phi3 x) ?_ ?_ ?_ ?_
    · intro _ _; exact CharTwo.add_self_eq_zero 1
    · intro x hx _ hfix
      exact (Finset.mem_filter.mp hx).2 hfix
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hxS, hne⟩ := hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxS ⊢
      obtain ⟨_, ha, hb, hsq⟩ := hxS
      have hodd := phi3_odd x ha hb
      have hsq' := phi3_sq x ha hb
      refine ⟨⟨⟨?_, ?_⟩, hodd.1, hodd.2, by omega⟩, ?_⟩
      · nlinarith
      · nlinarith
      · intro hfix; rw [phi3_invol x ha hb] at hfix; exact hne hfix.symm
    · intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      simp only [S, Finset.mem_filter] at hxS
      exact phi3_invol x hxS.2.1 hxS.2.2.1
  have hS_split : S.card = F.card + M.card := by
    simpa [F, M] using (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => phi3 x = x)).symm
  rw [hS_split, Nat.cast_add, hM_even, add_zero]
  -- Compute F.card mod 2: fixed points are (j, j) with 4 j^2 = n and (3j, j) with 12 j^2 = n
  set F1 := S.filter fun x => x.1 = x.2
  set F2 := S.filter fun x => x.1 = 3 * x.2
  have hF_eq : F = F1 ∪ F2 := by
    ext x
    simp only [F, F1, F2, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨hxS, hfix⟩
      have hS' := (Finset.mem_filter.mp hxS).2
      rcases (phi3_fixed_iff x hS'.1 hS'.2.1).mp hfix with h | h
      · left; exact ⟨hxS, h⟩
      · right; exact ⟨hxS, h⟩
    · rintro (⟨hxS, h⟩ | ⟨hxS, h⟩)
      · have hS' := (Finset.mem_filter.mp hxS).2
        exact ⟨hxS, (phi3_fixed_iff x hS'.1 hS'.2.1).mpr (Or.inl h)⟩
      · have hS' := (Finset.mem_filter.mp hxS).2
        exact ⟨hxS, (phi3_fixed_iff x hS'.1 hS'.2.1).mpr (Or.inr h)⟩
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [F1, F2, S, Finset.mem_filter] at h1 h2
    have hb := h1.1.2.2.1
    rw [Nat.odd_iff] at hb
    omega
  rw [hF_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  congr 1
  · by_cases hex : ∃ j : ℕ, Odd j ∧ n = 4 * j ^ 2
    · rw [if_pos hex]
      obtain ⟨j, hj, rfl⟩ := hex
      have hF1 : F1 = {(j, j)} := by
        ext x
        simp only [F1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, ha, hb, hsq⟩, heq⟩
          ext <;> nlinarith
        · rintro rfl
          exact ⟨⟨⟨by nlinarith, by nlinarith⟩, hj, hj, by ring⟩, rfl⟩
      rw [hF1]; simp
    · rw [if_neg hex]
      have hF1 : F1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [F1, S, Finset.mem_filter] at hx
        exact hex ⟨x.2, hx.1.2.2.1, by rw [← hx.1.2.2.2, hx.2]; ring⟩
      rw [hF1]; simp
  · by_cases hex : ∃ j : ℕ, Odd j ∧ n = 12 * j ^ 2
    · rw [if_pos hex]
      obtain ⟨j, hj, rfl⟩ := hex
      have hF2 : F2 = {(3 * j, j)} := by
        ext x
        simp only [F2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, ha, hb, hsq⟩, heq⟩
          ext <;> nlinarith
        · rintro rfl
          exact ⟨⟨⟨by nlinarith, by nlinarith⟩, Odd.mul ⟨1, rfl⟩ hj, hj, by ring⟩, rfl⟩
      rw [hF2]; simp
    · rw [if_neg hex]
      have hF2 : F2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [F2, S, Finset.mem_filter] at hx
        exact hex ⟨x.2, hx.1.2.2.1, by rw [← hx.1.2.2.2, hx.2]; ring⟩
      rw [hF2]; simp

lemma level3_mod_eq_expanded :
    deltaPS ^ 4 + (Vp 3 deltaPS) ^ 4 = deltaPS * Vp 3 deltaPS := by
  have h := level3_mod_eq
  rw [show (deltaPS + Vp 3 deltaPS) ^ 4 = deltaPS ^ 4 + (Vp 3 deltaPS) ^ 4 by
    simpa using charTwo_pow_two_pow_add 2 deltaPS (Vp 3 deltaPS)] at h
  exact h

lemma Tp3_delta_cube : Tp 3 (deltaPS ^ 3) = deltaPS := by
  set x := deltaPS
  set y := Vp 3 deltaPS
  set z := Vp 3 (Vp 3 deltaPS)
  have h1 : x ^ 4 + y ^ 4 = x * y := level3_mod_eq_expanded
  have h2 : y ^ 4 + z ^ 4 = y * z := by
    have := congrArg (Vp 3) h1
    rw [Vp_add, Vp_pow 3 (by omega), Vp_pow 3 (by omega), Vp_mul 3 (by omega)] at this
    exact this
  have hsum : (x + z) ^ 4 = y * (x + z) := by
    have h4 : (x + z) ^ 4 = x ^ 4 + z ^ 4 := by
      simpa using charTwo_pow_two_pow_add 2 x z
    rw [h4]
    calc x ^ 4 + z ^ 4 = (x ^ 4 + y ^ 4) + (y ^ 4 + z ^ 4) := by
            have := charTwo_add_self (y ^ 4)
            calc x ^ 4 + z ^ 4 = x ^ 4 + (y ^ 4 + y ^ 4) + z ^ 4 := by rw [this, add_zero]
              _ = (x ^ 4 + y ^ 4) + (y ^ 4 + z ^ 4) := by ring
      _ = x * y + y * z := by rw [h1, h2]
      _ = y * (x + z) := by ring
  have hxz_ne : x + z ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [map_add, map_zero, coeff_deltaPS_one, coeff_Vp, if_neg (by omega), add_zero] at hc
    exact one_ne_zero hc
  have hcube : (x + z) ^ 3 = y := by
    apply mul_right_cancel₀ hxz_ne
    rw [← pow_succ, hsum, mul_comm]
  have hexp : x ^ 3 + x ^ 2 * z + x * z ^ 2 + z ^ 3 = y := by
    have hbin : (x + z) ^ 3 = x ^ 3 + x ^ 2 * z + x * z ^ 2 + z ^ 3 := by
      have : (x + z) ^ 3 = x ^ 3 + x ^ 2 * z + x * z ^ 2 + z ^ 3 +
          ((x ^ 2 * z + x ^ 2 * z) + (x * z ^ 2 + x * z ^ 2)) := by ring
      rw [this, charTwo_add_self, charTwo_add_self, add_zero, add_zero]
    rw [← hbin, hcube]
  have hU := congrArg (Up 3) hexp
  have hUy : Up 3 y = x := by
    have := Up_Vp_mul 3 (by omega) x 1
    rw [mul_one, Up_one 3 (by omega), mul_one] at this
    exact this
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hUx : Up 3 x = y := Up_deltaPS_prime Nat.prime_three hodd3
  have hUx2 : Up 3 (x ^ 2) = y ^ 2 := by
    rw [Up_sq_odd hodd3, hUx]
  have hUz1 : Up 3 (x ^ 2 * z) = y ^ 3 := by
    rw [mul_comm, Up_Vp_mul 3 (by omega), hUx2]; ring
  have hUz2 : Up 3 (x * z ^ 2) = y ^ 3 := by
    rw [mul_comm, show z ^ 2 = Vp 3 (y ^ 2) by rw [Vp_pow 3 (by omega)],
      Up_Vp_mul 3 (by omega), hUx]; ring
  have hUz3 : Up 3 (z ^ 3) = y ^ 3 := by
    rw [show z ^ 3 = Vp 3 (y ^ 3) * 1 by rw [Vp_pow 3 (by omega), mul_one],
      Up_Vp_mul 3 (by omega), Up_one 3 (by omega), mul_one]
  rw [Up_add, Up_add, Up_add, hUz1, hUz2, hUz3, hUy] at hU
  have hcancel : Up 3 (x ^ 3) + y ^ 3 + y ^ 3 + y ^ 3 = Up 3 (x ^ 3) + y ^ 3 := by
    calc Up 3 (x ^ 3) + y ^ 3 + y ^ 3 + y ^ 3
        = Up 3 (x ^ 3) + (y ^ 3 + y ^ 3) + y ^ 3 := by ring
      _ = Up 3 (x ^ 3) + y ^ 3 := by rw [charTwo_add_self, add_zero]
  rw [hcancel] at hU
  rw [Tp_eq_Up_add_Vp, Vp_pow 3 (by omega)]
  exact hU

lemma Tp3_rec_pow2 (s r : ℕ) :
    Tp 3 (deltaPS ^ (r + 4 * 2 ^ s)) =
      deltaPS ^ (4 * 2 ^ s) * Tp 3 (deltaPS ^ r) +
      deltaPS ^ (2 ^ s) * Tp 3 (deltaPS ^ (r + 2 ^ s)) := by
  set p := 2 ^ s
  set x := deltaPS
  set y := Vp 3 deltaPS
  have hmod : x ^ (4 * p) + y ^ (4 * p) = x ^ p * y ^ p := by
    have h1 := congrArg (fun f : PowerSeries (ZMod 2) => f ^ p) level3_mod_eq_expanded
    change (x ^ 4 + y ^ 4) ^ p = (x * y) ^ p at h1
    rw [charTwo_pow_two_pow_add s, ← pow_mul, ← pow_mul, mul_pow] at h1
    exact h1
  have hU : Up 3 (x ^ (r + 4 * p)) + x ^ (4 * p) * Up 3 (x ^ r) =
      x ^ p * Up 3 (x ^ (r + p)) := by
    have hmul : x ^ (r + 4 * p) + y ^ (4 * p) * x ^ r = y ^ p * x ^ (r + p) := by
      have h2 := congrArg (fun f => x ^ r * f) hmod
      change x ^ r * (x ^ (4 * p) + y ^ (4 * p)) = x ^ r * (x ^ p * y ^ p) at h2
      rw [mul_add, ← pow_add] at h2
      calc x ^ (r + 4 * p) + y ^ (4 * p) * x ^ r
          = x ^ (r + 4 * p) + x ^ r * y ^ (4 * p) := by ring
        _ = x ^ r * (x ^ p * y ^ p) := h2
        _ = y ^ p * x ^ (r + p) := by rw [pow_add]; ring
    have hUp := congrArg (Up 3) hmul
    rw [Up_add,
      show y ^ (4 * p) = Vp 3 (x ^ (4 * p)) by rw [Vp_pow 3 (by omega)],
      show y ^ p = Vp 3 (x ^ p) by rw [Vp_pow 3 (by omega)],
      Up_Vp_mul 3 (by omega), Up_Vp_mul 3 (by omega)] at hUp
    exact hUp
  have hV : Vp 3 (x ^ (r + 4 * p)) + x ^ (4 * p) * Vp 3 (x ^ r) =
      x ^ p * Vp 3 (x ^ (r + p)) := by
    simp only [Vp_pow 3 (by omega)]
    have h2 := congrArg (fun f => y ^ r * f) hmod
    change y ^ r * (x ^ (4 * p) + y ^ (4 * p)) = y ^ r * (x ^ p * y ^ p) at h2
    calc y ^ (r + 4 * p) + x ^ (4 * p) * y ^ r
        = y ^ r * (x ^ (4 * p) + y ^ (4 * p)) := by rw [pow_add]; ring
      _ = y ^ r * (x ^ p * y ^ p) := h2
      _ = x ^ p * y ^ (r + p) := by rw [pow_add]; ring
  rw [Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp]
  have hadd := congrArg₂ (· + ·) hU hV
  have hLHS : (Up 3 (x ^ (r + 4 * p)) + x ^ (4 * p) * Up 3 (x ^ r)) +
      (Vp 3 (x ^ (r + 4 * p)) + x ^ (4 * p) * Vp 3 (x ^ r)) =
      (Up 3 (x ^ (r + 4 * p)) + Vp 3 (x ^ (r + 4 * p))) +
      x ^ (4 * p) * (Up 3 (x ^ r) + Vp 3 (x ^ r)) := by ring
  have hRHS : x ^ p * Up 3 (x ^ (r + p)) + x ^ p * Vp 3 (x ^ (r + p)) =
      x ^ p * (Up 3 (x ^ (r + p)) + Vp 3 (x ^ (r + p))) := by ring
  rw [hLHS, hRHS] at hadd
  calc Up 3 (x ^ (r + 4 * p)) + Vp 3 (x ^ (r + 4 * p))
      = (Up 3 (x ^ (r + 4 * p)) + Vp 3 (x ^ (r + 4 * p))) +
          (x ^ (4 * p) * (Up 3 (x ^ r) + Vp 3 (x ^ r)) +
           x ^ (4 * p) * (Up 3 (x ^ r) + Vp 3 (x ^ r))) := by
        rw [charTwo_add_self, add_zero]
    _ = ((Up 3 (x ^ (r + 4 * p)) + Vp 3 (x ^ (r + 4 * p))) +
          x ^ (4 * p) * (Up 3 (x ^ r) + Vp 3 (x ^ r))) +
          x ^ (4 * p) * (Up 3 (x ^ r) + Vp 3 (x ^ r)) := by ring
    _ = x ^ (4 * p) * (Up 3 (x ^ r) + Vp 3 (x ^ r)) +
          x ^ p * (Up 3 (x ^ (r + p)) + Vp 3 (x ^ (r + p))) := by
        rw [hadd]; ring

lemma Tp3_delta_pow5 : Tp 3 (deltaPS ^ 5) = 0 := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have h := Tp3_rec_pow2 0 1
  simp only [pow_zero, mul_one, pow_one] at h
  rw [show 1 + 4 = 5 by norm_num, show 1 + 1 = 2 by norm_num] at h
  rw [h, Tp_deltaPS_prime Nat.prime_three hodd3, mul_zero, zero_add,
    Tp_sq_odd hodd3 (by omega), Tp_deltaPS_prime Nat.prime_three hodd3]
  simp

lemma Tp3_delta_pow7 : Tp 3 (deltaPS ^ 7) = deltaPS ^ 5 := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have h := Tp3_rec_pow2 0 3
  simp only [pow_zero, mul_one, pow_one] at h
  rw [show 3 + 4 = 7 by norm_num, show 3 + 1 = 4 by norm_num] at h
  rw [h, Tp3_delta_cube, show deltaPS ^ 4 = (deltaPS ^ 2) ^ 2 by ring,
    Tp_sq_odd hodd3 (by omega), Tp_sq_odd hodd3 (by omega),
    Tp_deltaPS_prime Nat.prime_three hodd3]
  ring

/- ### Section 3: Proposition 4.3 for `T_3` and `card (V(q) ∩ ker T_3) ≤ 2^q` -/

noncomputable def evalDelta : Polynomial (ZMod 2) →+* PowerSeries (ZMod 2) :=
  Polynomial.eval₂RingHom PowerSeries.C deltaPS

lemma evalDelta_X : evalDelta Polynomial.X = deltaPS := by
  simp [evalDelta]

lemma evalDelta_C (c : ZMod 2) : evalDelta (Polynomial.C c) = PowerSeries.C c := by
  simp [evalDelta]

lemma evalDelta_X_pow (k : ℕ) : evalDelta (Polynomial.X ^ k) = deltaPS ^ k := by
  rw [map_pow, evalDelta_X]

lemma evalDelta_injective : Function.Injective evalDelta := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hne
  set k := P.support.min' hsupp
  have hk_mem : k ∈ P.support := Finset.min'_mem P.support hsupp
  have hk_ne : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk_mem
  have hsum : P = ∑ j ∈ P.support, Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    P.as_sum_support_C_mul_X_pow
  have hcoeff := congrArg (PowerSeries.coeff k) hP
  rw [hsum, map_sum, map_sum, map_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · rw [map_mul, evalDelta_C, evalDelta_X_pow, PowerSeries.coeff_C_mul,
      coeff_deltaPS_pow_self, mul_one] at hcoeff
    exact hk_ne hcoeff
  · intro j hj hjk
    have hle : k ≤ j := Finset.min'_le P.support j hj
    have hlt : k < j := lt_of_le_of_ne hle (Ne.symm hjk)
    rw [map_mul, evalDelta_C, evalDelta_X_pow, PowerSeries.coeff_C_mul,
      coeff_deltaPS_pow_lt j k hlt, mul_zero]
  · intro h; exact absurd hk_mem h

lemma ps_C_mul_eq_smul (c : ZMod 2) (f : PowerSeries (ZMod 2)) :
    PowerSeries.C c * f = c • f := by
  ext n; simp

lemma mem_oddSpan_iff (f : PowerSeries (ZMod 2)) :
    f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => deltaPS ^ (2 * r + 1)) ↔
      ∃ P : Polynomial (ZMod 2), (∀ k ∈ P.support, Odd k) ∧ evalDelta P = f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      refine ⟨Polynomial.X ^ (2 * r + 1), ?_, evalDelta_X_pow _⟩
      intro k hk
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hk
      split_ifs at hk with h
      · exact ⟨r, h⟩
      · exact absurd rfl hk
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, rfl⟩ := hx
      obtain ⟨Q, hQ, rfl⟩ := hy
      refine ⟨P + Q, ?_, map_add _ _ _⟩
      intro k hk
      rcases Finset.mem_union.mp (Polynomial.support_add hk) with h | h
      · exact hP k h
      · exact hQ k h
    | smul c x _ hx =>
      obtain ⟨P, hP, rfl⟩ := hx
      refine ⟨Polynomial.C c * P, ?_, ?_⟩
      · intro k hk
        rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hk
        apply hP k
        rw [Polynomial.mem_support_iff]
        intro h0; rw [h0, mul_zero] at hk; exact hk rfl
      · rw [map_mul, evalDelta_C, ps_C_mul_eq_smul]
  · rintro ⟨P, hP, rfl⟩
    rw [P.as_sum_support_C_mul_X_pow, map_sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [map_mul, evalDelta_C, evalDelta_X_pow, ps_C_mul_eq_smul]
    obtain ⟨r, rfl⟩ := hP k hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Polynomial representation of `T_3(Δ^k)`. -/
noncomputable def T3Poly : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => Polynomial.X
  | n + 4 => Polynomial.X ^ 4 * T3Poly n + Polynomial.X * T3Poly (n + 1)

lemma evalDelta_T3Poly (k : ℕ) : evalDelta (T3Poly k) = Tp 3 (deltaPS ^ k) := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [T3Poly, Tp_one 3 (by omega)]
    | 1 => simp [T3Poly, Tp_deltaPS_prime Nat.prime_three hodd3]
    | 2 =>
      simp only [T3Poly, map_zero]
      rw [Tp_sq_odd hodd3 (by omega), Tp_deltaPS_prime Nat.prime_three hodd3]
      simp
    | 3 => simp [T3Poly, evalDelta_X, Tp3_delta_cube]
    | n + 4 =>
      simp only [T3Poly, map_add, map_mul, evalDelta_X_pow, evalDelta_X]
      rw [ih n (by omega), ih (n + 1) (by omega)]
      have h := Tp3_rec_pow2 0 n
      simp only [pow_zero, mul_one, pow_one] at h
      exact h.symm

lemma T3Poly_rec_pow2 (s r : ℕ) :
    T3Poly (r + 4 * 2 ^ s) =
      Polynomial.X ^ (4 * 2 ^ s) * T3Poly r +
      Polynomial.X ^ (2 ^ s) * T3Poly (r + 2 ^ s) := by
  apply evalDelta_injective
  simp only [map_add, map_mul, evalDelta_X_pow, evalDelta_T3Poly]
  exact Tp3_rec_pow2 s r

lemma T3Poly_one : T3Poly 1 = 0 := rfl
lemma T3Poly_three : T3Poly 3 = Polynomial.X := rfl
lemma T3Poly_five : T3Poly 5 = 0 := by
  apply evalDelta_injective; rw [evalDelta_T3Poly, Tp3_delta_pow5, map_zero]
lemma T3Poly_seven : T3Poly 7 = Polynomial.X ^ 5 := by
  apply evalDelta_injective; rw [evalDelta_T3Poly, Tp3_delta_pow7, evalDelta_X_pow]

noncomputable def T3Map (P : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k) * T3Poly k

lemma evalDelta_T3Map (P : Polynomial (ZMod 2)) :
    evalDelta (T3Map P) = Tp 3 (evalDelta P) := by
  unfold T3Map
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum, map_sum]
  induction P.support using Finset.induction_on with
  | empty => simp [Tp_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Tp_add, ih]
    congr 1
    rw [map_mul, evalDelta_C, evalDelta_T3Poly, map_mul, evalDelta_C, evalDelta_X_pow,
      ps_C_mul_eq_smul, ps_C_mul_eq_smul, Tp_smul]

/- Nicolas-Serre / Monsky code on `m : ℕ` (representing odd exponent `2 * m + 1`) -/

def nsG (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 0 then 4 * nsG (n / 2) else 4 * nsG (n / 2) + 1

lemma nsG_zero : nsG 0 = 0 := by rw [nsG]; simp

lemma nsG_two_mul (n : ℕ) : nsG (2 * n) = 4 * nsG n := by
  by_cases hn : n = 0
  · subst hn; simp [nsG_zero]
  · rw [nsG, if_neg (by omega), if_pos (by omega), show 2 * n / 2 = n by omega]

lemma nsG_two_mul_add_one (n : ℕ) : nsG (2 * n + 1) = 4 * nsG n + 1 := by
  rw [nsG, if_neg (by omega), if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

lemma nsG_one : nsG 1 = 1 := by
  have h := nsG_two_mul_add_one 0
  simpa [nsG_zero] using h

lemma nsG_pow2 (t : ℕ) : nsG (2 ^ t) = 4 ^ t := by
  induction t with
  | zero => simpa using nsG_one
  | succ t ih =>
    rw [pow_succ', nsG_two_mul, ih, pow_succ']

lemma nsG_add_ge (r s : ℕ) : nsG r + nsG s ≤ nsG (r + s) := by
  induction hr : r + s using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    rw [← hr]
    rcases Nat.even_or_odd r with ⟨r', hr'⟩ | ⟨r', hr'⟩
    · rcases Nat.even_or_odd s with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · have hr2 : r = 2 * r' := by omega
        have hs2 : s = 2 * s' := by omega
        subst hr2 hs2
        rcases eq_or_ne (r' + s') 0 with h0 | hpos
        · have : r' = 0 ∧ s' = 0 := by omega
          rcases this with ⟨rfl, rfl⟩; simp [nsG_zero]
        · rw [← mul_add, nsG_two_mul, nsG_two_mul, nsG_two_mul]
          have := ih (r' + s') (by omega) r' s' rfl
          omega
      · have hr2 : r = 2 * r' := by omega
        have hs2 : s = 2 * s' + 1 := by omega
        subst hr2 hs2
        rw [show 2 * r' + (2 * s' + 1) = 2 * (r' + s') + 1 by omega,
          nsG_two_mul, nsG_two_mul_add_one, nsG_two_mul_add_one]
        have := ih (r' + s') (by omega) r' s' rfl
        omega
    · rcases Nat.even_or_odd s with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · have hr2 : r = 2 * r' + 1 := by omega
        have hs2 : s = 2 * s' := by omega
        subst hr2 hs2
        rw [show (2 * r' + 1) + 2 * s' = 2 * (r' + s') + 1 by omega,
          nsG_two_mul, nsG_two_mul_add_one, nsG_two_mul_add_one]
        have := ih (r' + s') (by omega) r' s' rfl
        omega
      · have hr2 : r = 2 * r' + 1 := by omega
        have hs2 : s = 2 * s' + 1 := by omega
        subst hr2 hs2
        rw [show (2 * r' + 1) + (2 * s' + 1) = 2 * (r' + s' + 1) by omega,
          nsG_two_mul, nsG_two_mul_add_one, nsG_two_mul_add_one]
        have h1 : nsG r' + nsG s' ≤ nsG (r' + s') := ih (r' + s') (by omega) r' s' rfl
        have h2 : nsG (r' + s') + nsG 1 ≤ nsG (r' + s' + 1) :=
          ih (r' + s' + 1) (by omega) (r' + s') 1 rfl
        have hg1 : nsG 1 = 1 := nsG_one
        omega

lemma nsG_strictMono : StrictMono nsG := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := nsG_add_ge n 1
  have hg1 : nsG 1 = 1 := nsG_one
  omega

def nsA (m : ℕ) : ℕ :=
  if m = 0 then 0 else 2 * nsA (m / 4) + m % 2

def nsB (m : ℕ) : ℕ :=
  if m = 0 then 0 else 2 * nsB (m / 4) + (m / 2) % 2

def nsW (m : ℕ) : ℕ := nsA m + nsB m

def nsCode (a b : ℕ) : ℕ := nsG a + 2 * nsG b

lemma nsA_zero : nsA 0 = 0 := by simp [nsA]
lemma nsB_zero : nsB 0 = 0 := by simp [nsB]
lemma nsW_zero : nsW 0 = 0 := by simp [nsW, nsA_zero, nsB_zero]

lemma nsA_eq (m : ℕ) : nsA m = 2 * nsA (m / 4) + m % 2 := by
  by_cases hm : m = 0
  · subst hm; simp [nsA]
  · rw [nsA, if_neg hm]

lemma nsB_eq (m : ℕ) : nsB m = 2 * nsB (m / 4) + (m / 2) % 2 := by
  by_cases hm : m = 0
  · subst hm; simp [nsB]
  · rw [nsB, if_neg hm]

lemma nsW_eq (m : ℕ) : nsW m = 2 * nsW (m / 4) + m % 2 + (m / 2) % 2 := by
  unfold nsW
  rw [nsA_eq m, nsB_eq m]
  omega

lemma nsCode_nsA_nsB (m : ℕ) : nsCode (nsA m) (nsB m) = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst hm; simp [nsCode, nsA_zero, nsB_zero, nsG_zero]
    · unfold nsCode
      rw [nsA_eq m, nsB_eq m]
      have h1 : nsG (2 * nsA (m / 4) + m % 2) = 4 * nsG (nsA (m / 4)) + m % 2 := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · rw [h, add_zero, nsG_two_mul, add_zero]
        · rw [h, nsG_two_mul_add_one]
      have h2 : nsG (2 * nsB (m / 4) + (m / 2) % 2) = 4 * nsG (nsB (m / 4)) + (m / 2) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (m / 2) with h | h
        · rw [h, add_zero, nsG_two_mul, add_zero]
        · rw [h, nsG_two_mul_add_one]
      rw [h1, h2]
      have hrec := ih (m / 4) (by omega)
      unfold nsCode at hrec
      omega

lemma nsA_nsB_nsCode (a b : ℕ) : nsA (nsCode a b) = a ∧ nsB (nsCode a b) = b := by
  induction hab : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [nsCode, nsG_zero, nsA_zero, nsB_zero]
    · have ha : nsG a = 4 * nsG (a / 2) + a % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h
        · have h2 : a = 2 * (a / 2) := by omega
          conv_lhs => rw [h2]
          rw [nsG_two_mul, h, add_zero]
        · have h2 : a = 2 * (a / 2) + 1 := by omega
          conv_lhs => rw [h2]
          rw [nsG_two_mul_add_one, h]
      have hb : nsG b = 4 * nsG (b / 2) + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · have h2 : b = 2 * (b / 2) := by omega
          conv_lhs => rw [h2]
          rw [nsG_two_mul, h, add_zero]
        · have h2 : b = 2 * (b / 2) + 1 := by omega
          conv_lhs => rw [h2]
          rw [nsG_two_mul_add_one, h]
      have hm : nsCode a b = 4 * nsCode (a / 2) (b / 2) + (a % 2 + 2 * (b % 2)) := by
        unfold nsCode; rw [ha, hb]; ring
      have hdiv : nsCode a b / 4 = nsCode (a / 2) (b / 2) := by omega
      have hmod1 : nsCode a b % 2 = a % 2 := by omega
      have hmod2 : (nsCode a b / 2) % 2 = b % 2 := by omega
      have hrec := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      rw [nsA_eq, nsB_eq, hdiv, hmod1, hmod2, hrec.1, hrec.2]
      constructor <;> omega

lemma nsA_pow4 (t : ℕ) : nsA (4 ^ t) = 2 ^ t := by
  have h : 4 ^ t = nsCode (2 ^ t) 0 := by simp [nsCode, nsG_pow2, nsG_zero]
  rw [h]; exact (nsA_nsB_nsCode _ _).1

lemma nsB_pow4 (t : ℕ) : nsB (4 ^ t) = 0 := by
  have h : 4 ^ t = nsCode (2 ^ t) 0 := by simp [nsCode, nsG_pow2, nsG_zero]
  rw [h]; exact (nsA_nsB_nsCode _ _).2

lemma nsA_two_mul_pow4 (t : ℕ) : nsA (2 * 4 ^ t) = 0 := by
  have h : 2 * 4 ^ t = nsCode 0 (2 ^ t) := by simp [nsCode, nsG_pow2, nsG_zero]
  rw [h]; exact (nsA_nsB_nsCode _ _).1

lemma nsB_two_mul_pow4 (t : ℕ) : nsB (2 * 4 ^ t) = 2 ^ t := by
  have h : 2 * 4 ^ t = nsCode 0 (2 ^ t) := by simp [nsCode, nsG_pow2, nsG_zero]
  rw [h]; exact (nsA_nsB_nsCode _ _).2

def bitDisj : ℕ → ℕ → Prop := fun m1 m2 =>
  ∀ i : ℕ, (m1 / 2 ^ i) % 2 = 0 ∨ (m2 / 2 ^ i) % 2 = 0

lemma bitDisj_iff_div4 (m1 m2 : ℕ) :
    bitDisj m1 m2 ↔
      (m1 % 2 = 0 ∨ m2 % 2 = 0) ∧
      ((m1 / 2) % 2 = 0 ∨ (m2 / 2) % 2 = 0) ∧
      bitDisj (m1 / 4) (m2 / 4) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h 0
    · simpa using h 1
    · intro i
      have hi := h (i + 2)
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
      exact hi
  · rintro ⟨h0, h1, hrec⟩ i
    match i with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | i + 2 =>
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact hrec i

lemma lt_of_lt_two_mul_of_div_even {a d : ℕ} (hd : 0 < d) (hlt : a < 2 * d)
    (heven : (a / d) % 2 = 0) : a < d := by
  have hdiv_lt : a / d < 2 := Nat.div_lt_of_lt_mul (by linarith)
  have hdiv0 : a / d = 0 := by generalize a / d = q at hdiv_lt heven ⊢; omega
  have hmod := Nat.div_add_mod a d
  have hlt_mod := Nat.mod_lt a hd
  rw [hdiv0, mul_zero, zero_add] at hmod
  omega

lemma div_eq_one_of_le_of_lt {a d : ℕ} (h1 : d ≤ a) (h2 : a < 2 * d) : a / d = 1 := by
  have hd : 0 < d := by omega
  have hle : 1 ≤ a / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hlt : a / d < 2 := Nat.div_lt_of_lt_mul (by linarith)
  omega

lemma nsA_one : nsA 1 = 1 := by rw [nsA_eq 1]; simp [nsA_zero]
lemma nsB_one : nsB 1 = 0 := by rw [nsB_eq 1]; simp [nsB_zero]
lemma nsA_two : nsA 2 = 0 := by rw [nsA_eq 2]; simp [nsA_zero]
lemma nsB_two : nsB 2 = 1 := by rw [nsB_eq 2]; simp [nsB_zero]
lemma nsA_three : nsA 3 = 1 := by rw [nsA_eq 3]; simp [nsA_zero]
lemma nsB_three : nsB 3 = 1 := by rw [nsB_eq 3]; simp [nsB_zero]

lemma ns_rem_check (r1 r2 : ℕ) (h1 : r1 < 4) (h2 : r2 < 4) :
    let c := (r1 + r2) / 4
    let r := (r1 + r2) % 4
    (2 * c + r % 2 + (r / 2) % 2 ≤ r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2) ∧
    (2 * c + r % 2 + (r / 2) % 2 = r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2 →
      (r / 2) % 2 ≤ (r1 / 2) % 2 + (r2 / 2) % 2 ∧
      ((r / 2) % 2 = (r1 / 2) % 2 + (r2 / 2) % 2 →
        c = 0 ∧ (r1 % 2 = 0 ∨ r2 % 2 = 0) ∧ ((r1 / 2) % 2 = 0 ∨ (r2 / 2) % 2 = 0))) ∧
    ((r1 % 2 = 0 ∨ r2 % 2 = 0) ∧ ((r1 / 2) % 2 = 0 ∨ (r2 / 2) % 2 = 0) →
      c = 0 ∧ r % 2 = r1 % 2 + r2 % 2 ∧ (r / 2) % 2 = (r1 / 2) % 2 + (r2 / 2) % 2) := by
  interval_cases r1 <;> interval_cases r2 <;> norm_num

lemma ns_subadd (m1 m2 : ℕ) :
    nsW (m1 + m2) ≤ nsW m1 + nsW m2 ∧
    (nsW (m1 + m2) = nsW m1 + nsW m2 → nsB (m1 + m2) ≤ nsB m1 + nsB m2) ∧
    (nsW (m1 + m2) = nsW m1 + nsW m2 ∧ nsB (m1 + m2) = nsB m1 + nsB m2 ↔ bitDisj m1 m2) := by
  induction hn : m1 + m2 using Nat.strong_induction_on generalizing m1 m2 with
  | h n ih =>
    rw [← hn]
    by_cases h0 : m1 = 0 ∧ m2 = 0
    · rcases h0 with ⟨rfl, rfl⟩
      refine ⟨by simp [nsW_zero], by simp [nsB_zero], ?_⟩
      simp [nsW_zero, nsB_zero, bitDisj]
    · set q1 := m1 / 4
      set r1 := m1 % 4
      set q2 := m2 / 4
      set r2 := m2 % 4
      have hm1 : m1 = 4 * q1 + r1 := by omega
      have hm2 : m2 = 4 * q2 + r2 := by omega
      have hr1 : r1 < 4 := Nat.mod_lt _ (by omega)
      have hr2 : r2 < 4 := Nat.mod_lt _ (by omega)
      set c := (r1 + r2) / 4
      set r := (r1 + r2) % 4
      have hdiv : (m1 + m2) / 4 = q1 + q2 + c := by omega
      have hmod1 : (m1 + m2) % 2 = r % 2 := by omega
      have hmod2 : ((m1 + m2) / 2) % 2 = (r / 2) % 2 := by omega
      have hm1_mod1 : m1 % 2 = r1 % 2 := by omega
      have hm1_mod2 : (m1 / 2) % 2 = (r1 / 2) % 2 := by omega
      have hm2_mod1 : m2 % 2 = r2 % 2 := by omega
      have hm2_mod2 : (m2 / 2) % 2 = (r2 / 2) % 2 := by omega
      have hW1 : nsW m1 = 2 * nsW q1 + r1 % 2 + (r1 / 2) % 2 := by
        rw [nsW_eq m1, hm1_mod1, hm1_mod2]
      have hW2 : nsW m2 = 2 * nsW q2 + r2 % 2 + (r2 / 2) % 2 := by
        rw [nsW_eq m2, hm2_mod1, hm2_mod2]
      have hB1 : nsB m1 = 2 * nsB q1 + (r1 / 2) % 2 := by
        rw [nsB_eq m1, hm1_mod2]
      have hB2 : nsB m2 = 2 * nsB q2 + (r2 / 2) % 2 := by
        rw [nsB_eq m2, hm2_mod2]
      have hWs : nsW (m1 + m2) = 2 * nsW (q1 + q2 + c) + r % 2 + (r / 2) % 2 := by
        rw [nsW_eq (m1 + m2), hdiv, hmod1, hmod2]
      have hBs : nsB (m1 + m2) = 2 * nsB (q1 + q2 + c) + (r / 2) % 2 := by
        rw [nsB_eq (m1 + m2), hdiv, hmod2]
      have hq_lt : q1 + q2 < n := by omega
      have ih1 := ih (q1 + q2) hq_lt q1 q2 rfl
      have hc_le : c ≤ 1 := by omega
      have hWc : nsW c = c ∧ nsB c = 0 := by
        interval_cases c
        · simp [nsW_zero, nsB_zero]
        · exact ⟨by unfold nsW; rw [nsA_one, nsB_one], nsB_one⟩
      have hq_c : nsW (q1 + q2 + c) ≤ nsW q1 + nsW q2 + c ∧
          (nsW (q1 + q2 + c) = nsW q1 + nsW q2 + c → nsB (q1 + q2 + c) ≤ nsB q1 + nsB q2) := by
        rcases Nat.eq_zero_or_pos c with hc0 | hc1
        · rw [hc0, add_zero, add_zero]
          exact ⟨ih1.1, ih1.2.1⟩
        · have hc_eq : c = 1 := by omega
          have hq_c_lt : q1 + q2 + c < n := by omega
          have ih2 := ih (q1 + q2 + c) hq_c_lt (q1 + q2) c rfl
          rw [hWc.1, hWc.2, add_zero] at ih2
          refine ⟨by omega, fun heq => ?_⟩
          have heq1 : nsW (q1 + q2) = nsW q1 + nsW q2 := by omega
          have heq2 : nsW (q1 + q2 + c) = nsW (q1 + q2) + c := by omega
          have hb1 := ih1.2.1 heq1
          have hb2 := ih2.2.1 heq2
          omega
      have hrc := ns_rem_check r1 r2 hr1 hr2
      change (2 * c + r % 2 + (r / 2) % 2 ≤ r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2) ∧
        (2 * c + r % 2 + (r / 2) % 2 = r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2 →
          (r / 2) % 2 ≤ (r1 / 2) % 2 + (r2 / 2) % 2 ∧
          ((r / 2) % 2 = (r1 / 2) % 2 + (r2 / 2) % 2 →
            c = 0 ∧ (r1 % 2 = 0 ∨ r2 % 2 = 0) ∧ ((r1 / 2) % 2 = 0 ∨ (r2 / 2) % 2 = 0))) ∧
        ((r1 % 2 = 0 ∨ r2 % 2 = 0) ∧ ((r1 / 2) % 2 = 0 ∨ (r2 / 2) % 2 = 0) →
          c = 0 ∧ r % 2 = r1 % 2 + r2 % 2 ∧ (r / 2) % 2 = (r1 / 2) % 2 + (r2 / 2) % 2) at hrc
      have hrem : 2 * c + r % 2 + (r / 2) % 2 ≤ r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2 := hrc.1
      have hW_step : nsW (m1 + m2) = nsW m1 + nsW m2 →
          nsW (q1 + q2 + c) = nsW q1 + nsW q2 + c ∧
          2 * c + r % 2 + (r / 2) % 2 = r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2 := by
        intro hWeq
        have hqeq : nsW (q1 + q2 + c) = nsW q1 + nsW q2 + c := by
          linarith only [hW1, hW2, hWs, hq_c.1, hrem, hWeq]
        have hreq : 2 * c + r % 2 + (r / 2) % 2 = r1 % 2 + (r1 / 2) % 2 + r2 % 2 + (r2 / 2) % 2 := by
          linarith only [hW1, hW2, hWs, hqeq, hWeq]
        exact ⟨hqeq, hreq⟩
      refine ⟨by linarith only [hW1, hW2, hWs, hq_c.1, hrem], ?_, ?_⟩
      · intro hWeq
        obtain ⟨hqeq, hreq⟩ := hW_step hWeq
        have hBqc := hq_c.2 hqeq
        have hBr := (hrc.2.1 hreq).1
        linarith only [hB1, hB2, hBs, hBqc, hBr]
      · rw [bitDisj_iff_div4]
        constructor
        · rintro ⟨hWeq, hBeq⟩
          obtain ⟨hqeq, hreq⟩ := hW_step hWeq
          have hBqc := hq_c.2 hqeq
          have hBr := (hrc.2.1 hreq).1
          have hBreq : (r / 2) % 2 = (r1 / 2) % 2 + (r2 / 2) % 2 := by
            linarith only [hB1, hB2, hBs, hBqc, hBr, hBeq]
          obtain ⟨hc0, hd0, hd1⟩ := (hrc.2.1 hreq).2 hBreq
          rw [hc0, add_zero] at hqeq hBqc hBs
          have hBqeq : nsB (q1 + q2) = nsB q1 + nsB q2 := by
            linarith only [hB1, hB2, hBs, hBreq, hBeq]
          have hdisj_q : bitDisj q1 q2 := ih1.2.2.mp ⟨hqeq, hBqeq⟩
          rw [hm1_mod1, hm2_mod1, hm1_mod2, hm2_mod2]
          exact ⟨hd0, hd1, hdisj_q⟩
        · rintro ⟨hd0, hd1, hdisj_q⟩
          rw [hm1_mod1, hm2_mod1] at hd0
          rw [hm1_mod2, hm2_mod2] at hd1
          have hq := ih1.2.2.mpr hdisj_q
          obtain ⟨hc0, hr1', hr2'⟩ := hrc.2.2 ⟨hd0, hd1⟩
          rw [hc0, add_zero] at hWs hBs
          constructor
          · rw [hWs, hq.1, hr1', hr2', hW1, hW2]; ring
          · rw [hBs, hq.2, hr2', hB1, hB2]; ring

lemma nsA_add_of_bitDisj {m1 m2 : ℕ} (h : bitDisj m1 m2) :
    nsA (m1 + m2) = nsA m1 + nsA m2 ∧ nsB (m1 + m2) = nsB m1 + nsB m2 := by
  have hs := (ns_subadd m1 m2).2.2.mpr h
  unfold nsW at hs
  omega

lemma bitDisj_of_lt_pow2 {m j : ℕ} (hm : m < 2 ^ j) : bitDisj m (2 ^ j) := by
  intro i
  by_cases hij : i = j
  · subst hij
    left
    rw [Nat.div_eq_of_lt hm]
  · right
    by_cases hlt : i < j
    · obtain ⟨k, hk⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
      rw [hk, pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ']
      omega
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]

lemma nsA_lt_of_lt_pow4 {m t : ℕ} (hm : m < 4 ^ t) : nsA m < 2 ^ t := by
  by_contra h
  push Not at h
  have h1 : 4 ^ t = nsG (2 ^ t) := (nsG_pow2 t).symm
  have h2 : nsG (2 ^ t) ≤ nsG (nsA m) := nsG_strictMono.monotone h
  have h3 : nsG (nsA m) ≤ m := by
    have := nsCode_nsA_nsB m; unfold nsCode at this; omega
  omega

lemma nsB_lt_of_lt_pow4 {m t : ℕ} (hm : m < 4 ^ t) : nsB m < 2 ^ t := by
  by_contra h
  push Not at h
  have h1 : 4 ^ t = nsG (2 ^ t) := (nsG_pow2 t).symm
  have h2 : nsG (2 ^ t) ≤ nsG (nsB m) := nsG_strictMono.monotone h
  have h3 : 2 * nsG (nsB m) ≤ m := by
    have := nsCode_nsA_nsB m; unfold nsCode at this; omega
  omega

lemma nsB_lt_of_lt_two_mul_pow4 {m t : ℕ} (hm : m < 2 * 4 ^ t) : nsB m < 2 ^ t := by
  by_contra h
  push Not at h
  have h1 : 4 ^ t = nsG (2 ^ t) := (nsG_pow2 t).symm
  have h2 : nsG (2 ^ t) ≤ nsG (nsB m) := nsG_strictMono.monotone h
  have h3 : 2 * nsG (nsB m) ≤ m := by
    have := nsCode_nsA_nsB m; unfold nsCode at this; omega
  omega

lemma bitDisj_pow4_iff (m t : ℕ) : bitDisj m (4 ^ t) ↔ (nsA m / 2 ^ t) % 2 = 0 := by
  have hdiv : ∀ t k, (k / 2 ^ (2 * t)) % 2 = (nsA k / 2 ^ t) % 2 := by
    intro t
    induction t with
    | zero =>
      intro k
      simp only [mul_zero, pow_zero, Nat.div_one]
      rw [nsA_eq k]; omega
    | succ t ih =>
      intro k
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num,
        mul_comm (2 ^ (2 * t)) 4, ← Nat.div_div_eq_div_mul, ih (k / 4)]
      rw [nsA_eq k, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2; omega
  have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  constructor
  · intro h
    have h2t := h (2 * t)
    rw [h4, Nat.div_self (by positivity)] at h2t
    rcases h2t with hL | hR
    · rwa [← hdiv t]
    · omega
  · intro h i
    by_cases hi : i = 2 * t
    · subst hi; left; rwa [hdiv t]
    · right
      rw [h4]
      by_cases hlt : i < 2 * t
      · obtain ⟨k, hk⟩ : ∃ k, 2 * t = i + (k + 1) := ⟨2 * t - i - 1, by omega⟩
        rw [hk, pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ']
        omega
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]

lemma bitDisj_two_mul_pow4_iff (m t : ℕ) : bitDisj m (2 * 4 ^ t) ↔ (nsB m / 2 ^ t) % 2 = 0 := by
  have hdiv : ∀ t k, (k / 2 ^ (2 * t + 1)) % 2 = (nsB k / 2 ^ t) % 2 := by
    intro t
    induction t with
    | zero =>
      intro k
      simp only [mul_zero, zero_add, pow_one, pow_zero, Nat.div_one]
      rw [nsB_eq k]; omega
    | succ t ih =>
      intro k
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add,
        show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (2 ^ (2 * t + 1)) 4,
        ← Nat.div_div_eq_div_mul, ih (k / 4)]
      rw [nsB_eq k, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2; omega
  have h4 : 2 * 4 ^ t = 2 ^ (2 * t + 1) := by rw [pow_succ', pow_mul]; norm_num
  constructor
  · intro h
    have h2t := h (2 * t + 1)
    rw [h4, Nat.div_self (by positivity)] at h2t
    rcases h2t with hL | hR
    · rwa [← hdiv t]
    · omega
  · intro h i
    by_cases hi : i = 2 * t + 1
    · subst hi; left; rwa [hdiv t]
    · right
      rw [h4]
      by_cases hlt : i < 2 * t + 1
      · obtain ⟨k, hk⟩ : ∃ k, 2 * t + 1 = i + (k + 1) := ⟨2 * t + 1 - i - 1, by omega⟩
        rw [hk, pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ']
        omega
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]

lemma nsCode_lt_two_nsG {m b : ℕ}
    (h : nsW m < b ∨ (nsW m = b ∧ nsB m < b)) : m < 2 * nsG b := by
  have h1 : m = nsG (nsA m) + 2 * nsG (nsB m) := (nsCode_nsA_nsB m).symm
  have h2 : nsG (nsA m) + nsG (nsB m) ≤ nsG (nsW m) := nsG_add_ge (nsA m) (nsB m)
  rcases h with hlt | ⟨heq, hblt⟩
  · have h3 : nsG (nsW m) < nsG b := nsG_strictMono hlt
    have h4 : nsG (nsB m) ≤ nsG (nsW m) := nsG_strictMono.monotone (by unfold nsW; omega)
    omega
  · have h3 : nsG (nsB m) < nsG b := nsG_strictMono hblt
    have h4 : nsG (nsW m) = nsG b := by rw [heq]
    omega

/-- Proposition 4.3 (Nicolas & Serre 2012) for `T_3(Δ^(2m+1))`. -/
theorem T3Poly_odd_spec (m : ℕ) :
    (∀ k ∈ (T3Poly (2 * m + 1)).support, Odd k) ∧
    (∀ m' : ℕ, 2 * m' + 1 ∈ (T3Poly (2 * m + 1)).support →
      nsW m' < nsW m ∧
      (nsW m' = nsW m - 1 → nsB m' ≤ nsB m) ∧
      (nsA m = 0 → nsW m' < nsW m - 1 ∨ (nsW m' = nsW m - 1 ∧ nsB m' < nsB m))) ∧
    (1 ≤ nsA m → (T3Poly (2 * m + 1)).coeff (2 * nsCode (nsA m - 1) (nsB m) + 1) = 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm4 : m < 4
    · interval_cases m
      · -- m = 0 (k = 1)
        refine ⟨by simp [T3Poly_one], by simp [T3Poly_one], fun h => by simp [nsA_zero] at h⟩
      · -- m = 1 (k = 3)
        have ha : nsA 1 = 1 := nsA_one
        have hb : nsB 1 = 0 := nsB_one
        have hw : nsW 1 = 1 := by unfold nsW; rw [ha, hb]
        refine ⟨?_, ?_, ?_⟩
        · intro k hk
          rw [T3Poly_three, Polynomial.mem_support_iff, Polynomial.coeff_X] at hk
          split_ifs at hk with h
          · exact ⟨0, by omega⟩
          · exact absurd rfl hk
        · intro m' hm'
          rw [T3Poly_three, Polynomial.mem_support_iff, Polynomial.coeff_X] at hm'
          have hm0 : m' = 0 := by
            split_ifs at hm' with h
            · omega
            · exact absurd rfl hm'
          subst hm0
          simp [hw, ha, hb, nsW_zero, nsB_zero]
        · intro _
          rw [T3Poly_three, ha, hb, Nat.sub_self, show nsCode 0 0 = 0 by simp [nsCode, nsG_zero]]
          simp
      · -- m = 2 (k = 5)
        have ha : nsA 2 = 0 := nsA_two
        refine ⟨by simp [T3Poly_five], by simp [T3Poly_five], fun h => by omega⟩
      · -- m = 3 (k = 7)
        have ha : nsA 3 = 1 := nsA_three
        have hb : nsB 3 = 1 := nsB_three
        have hw : nsW 3 = 2 := by unfold nsW; rw [ha, hb]
        refine ⟨?_, ?_, ?_⟩
        · intro k hk
          rw [T3Poly_seven, Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hk
          split_ifs at hk with h
          · exact ⟨2, by omega⟩
          · exact absurd rfl hk
        · intro m' hm'
          rw [T3Poly_seven, Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hm'
          have hm2 : m' = 2 := by
            split_ifs at hm' with h
            · omega
            · exact absurd rfl hm'
          subst hm2
          have ha2 : nsA 2 = 0 := nsA_two
          have hb2 : nsB 2 = 1 := nsB_two
          have hw2 : nsW 2 = 1 := by unfold nsW; rw [ha2, hb2]
          omega
        · intro _
          rw [T3Poly_seven, ha, hb, Nat.sub_self]
          have hc : nsCode 0 1 = 2 := by simp [nsCode, nsG_zero, nsG_one]
          rw [hc]; simp
    · -- m ≥ 4: highest-bit Frobenius peeling with s = Nat.log 2 m - 1
      have hm_ge : 4 ≤ m := by omega
      set j := Nat.log 2 m
      have hj_ge : 2 ≤ j := by
        have : 2 ^ 2 ≤ m := by omega
        exact Nat.le_log_of_pow_le (by omega) this
      have hj_le : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hj_lt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) m
      set m1 := m - 2 ^ j
      set sh1 := 2 ^ j
      set sh2 := 2 ^ (j - 2)
      set m2 := m1 + sh2
      have hm1_lt : m1 < sh1 := by rw [pow_succ] at hj_lt; omega
      have hsh1_eq : sh1 = 4 * sh2 := by
        have : j = (j - 2) + 2 := by omega
        calc 2 ^ j = 2 ^ ((j - 2) + 2) := by rw [← this]
          _ = 2 ^ (j - 2) * 4 := by rw [pow_add]; norm_num
          _ = 4 * sh2 := by ring
      have hm1_lt_m : m1 < m := by omega
      have hm2_lt_m : m2 < m := by omega
      have hrec : T3Poly (2 * m + 1) =
          Polynomial.X ^ (2 * sh1) * T3Poly (2 * m1 + 1) +
          Polynomial.X ^ (2 * sh2) * T3Poly (2 * m2 + 1) := by
        have hr := T3Poly_rec_pow2 (j - 1) (2 * m1 + 1)
        have h4p : 4 * 2 ^ (j - 1) = 2 * sh1 := by
          have : j = (j - 1) + 1 := by omega
          calc 4 * 2 ^ (j - 1) = 2 * (2 ^ (j - 1) * 2) := by ring
            _ = 2 * 2 ^ ((j - 1) + 1) := by rw [pow_succ]
            _ = 2 * sh1 := by rw [← this]
        have hp : 2 ^ (j - 1) = 2 * sh2 := by
          have : j - 1 = (j - 2) + 1 := by omega
          calc 2 ^ (j - 1) = 2 ^ ((j - 2) + 1) := by rw [this]
            _ = 2 * sh2 := by rw [pow_succ']
        rw [h4p, hp] at hr
        have hl : 2 * m1 + 1 + 2 * sh1 = 2 * m + 1 := by omega
        have hr2 : 2 * m1 + 1 + 2 * sh2 = 2 * m2 + 1 := by omega
        rw [hl, hr2] at hr
        exact hr
      have ih1 := ih m1 hm1_lt_m
      have ih2 := ih m2 hm2_lt_m
      have hodd : ∀ k ∈ (T3Poly (2 * m + 1)).support, Odd k := by
        intro k hk
        rw [hrec] at hk
        rcases Finset.mem_union.mp (Polynomial.support_add hk) with h | h
        · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at h
          split_ifs at h with hle
          · obtain ⟨u, hu⟩ := ih1.1 (k - 2 * sh1) (Polynomial.mem_support_iff.mpr h)
            exact ⟨u + sh1, by omega⟩
          · exact absurd rfl h
        · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at h
          split_ifs at h with hle
          · obtain ⟨u, hu⟩ := ih2.1 (k - 2 * sh2) (Polynomial.mem_support_iff.mpr h)
            exact ⟨u + sh2, by omega⟩
          · exact absurd rfl h
      -- Split by parity of j = 2*t vs 2*t + 1
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- Case 1: j = 2 * t (t ≥ 1)
        have hj2t : j = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        have hsh1_4 : sh1 = 4 ^ t := by rw [show sh1 = 2 ^ (2 * t) by rw [← hj2t], pow_mul]; norm_num
        have hsh2_4 : sh2 = 4 ^ (t - 1) := by
          have : j - 2 = 2 * (t - 1) := by omega
          rw [show sh2 = 2 ^ (2 * (t - 1)) by rw [← this], pow_mul]; norm_num
        have hdisj_m : bitDisj m1 sh1 := bitDisj_of_lt_pow2 hm1_lt
        have hm_eq : m = m1 + sh1 := by omega
        have hab_m := nsA_add_of_bitDisj hdisj_m
        rw [← hm_eq, hsh1_4, nsA_pow4, nsB_pow4, add_zero] at hab_m
        have hWm : nsW m = nsW m1 + 2 ^ t := by unfold nsW; omega
        have hWsh1 : nsW sh1 = 2 ^ t := by unfold nsW; rw [hsh1_4, nsA_pow4, nsB_pow4, add_zero]
        have hBsh1 : nsB sh1 = 0 := by rw [hsh1_4, nsB_pow4]
        have hWsh2 : nsW sh2 = 2 ^ (t - 1) := by
          unfold nsW; rw [hsh2_4, nsA_pow4, nsB_pow4, add_zero]
        have hBsh2 : nsB sh2 = 0 := by rw [hsh2_4, nsB_pow4]
        have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ']
        have hsub_m2 := ns_subadd m1 sh2
        rw [show m1 + sh2 = m2 from rfl, hWsh2, hBsh2, add_zero] at hsub_m2
        -- Analyze support of Term 1 and Term 2
        have hT1_bound : ∀ u, 2 * u + 1 ∈ (Polynomial.X ^ (2 * sh1) * T3Poly (2 * m1 + 1)).support →
            nsW u < nsW m ∧ (nsW u = nsW m - 1 → nsB u ≤ nsB m) ∧
            (nsA m1 = 0 → nsW u < nsW m - 1 ∨ (nsW u = nsW m - 1 ∧ nsB u < nsB m)) := by
          intro u hu
          rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hu
          split_ifs at hu with hle
          · set u1 := u - sh1
            have hu_eq : u = u1 + sh1 := by omega
            have hsub := ns_subadd u1 sh1
            rw [← hu_eq, hWsh1, hBsh1, add_zero] at hsub
            have hidx : 2 * u + 1 - 2 * sh1 = 2 * u1 + 1 := by omega
            rw [hidx] at hu
            have hi := ih1.2.1 u1 (Polynomial.mem_support_iff.mpr hu)
            refine ⟨by omega, fun hweq => ?_, fun ha1 => ?_⟩
            · have hw1 : nsW u1 = nsW m1 - 1 := by omega
              have hweq' : nsW u = nsW u1 + 2 ^ t := by omega
              have hb1 := hi.2.1 hw1
              have hb2 := hsub.2.1 hweq'
              omega
            · rcases hi.2.2 ha1 with hlt | ⟨heq, hblt⟩
              · left; omega
              · by_cases hweq' : nsW u = nsW u1 + 2 ^ t
                · right; refine ⟨by omega, ?_⟩
                  have hb2 := hsub.2.1 hweq'
                  omega
                · left; omega
          · exact absurd rfl hu
        have hT2_bound : ∀ u, 2 * u + 1 ∈ (Polynomial.X ^ (2 * sh2) * T3Poly (2 * m2 + 1)).support →
            nsW u < nsW m ∧ (nsW u = nsW m - 1 → nsB u ≤ nsB m) ∧
            (1 ≤ nsA m1 → u ≠ nsCode (nsA m - 1) (nsB m)) := by
          intro u hu
          rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hu
          split_ifs at hu with hle
          · set u2 := u - sh2
            have hu_eq : u = u2 + sh2 := by omega
            have hsub := ns_subadd u2 sh2
            rw [← hu_eq, hWsh2, hBsh2, add_zero] at hsub
            have hidx : 2 * u + 1 - 2 * sh2 = 2 * u2 + 1 := by omega
            rw [hidx] at hu
            have hi := ih2.2.1 u2 (Polynomial.mem_support_iff.mpr hu)
            refine ⟨by omega, fun hweq => ?_, fun ha1 hueq => ?_⟩
            · have hwm2 : nsW m2 = nsW m1 + 2 ^ (t - 1) := by omega
              have hwu2 : nsW u2 = nsW m2 - 1 := by omega
              have hwu : nsW u = nsW u2 + 2 ^ (t - 1) := by omega
              have hb1 := hsub_m2.2.1 hwm2
              have hb2 := hi.2.1 hwu2
              have hb3 := hsub.2.1 hwu
              omega
            · -- If u = nsCode (nsA m - 1) (nsB m) and nsA m1 ≥ 1, derive contradiction via bitDisj!
              have hAu : nsA u = nsA m - 1 := by rw [hueq]; exact (nsA_nsB_nsCode _ _).1
              have hBu : nsB u = nsB m := by rw [hueq]; exact (nsA_nsB_nsCode _ _).2
              have hWu : nsW u = nsW m - 1 := by unfold nsW at hWm ⊢; omega
              have hwm2 : nsW m2 = nsW m1 + 2 ^ (t - 1) := by omega
              have hwu2 : nsW u2 = nsW m2 - 1 := by omega
              have hwu : nsW u = nsW u2 + 2 ^ (t - 1) := by omega
              have hb_m2_le := hsub_m2.2.1 hwm2
              have hb_u2_le := hi.2.1 hwu2
              have hb_u_le := hsub.2.1 hwu
              have hbm2 : nsB m2 = nsB m1 := by omega
              have hbu2 : nsB u2 = nsB m1 := by omega
              have hdisj1 : bitDisj m1 sh2 := hsub_m2.2.2.mp ⟨hwm2, hbm2⟩
              have hdisj2 : bitDisj u2 sh2 := hsub.2.2.mp ⟨hwu, by omega⟩
              rw [hsh2_4, bitDisj_pow4_iff] at hdisj1 hdisj2
              have ha1_lt : nsA m1 < 2 ^ t := nsA_lt_of_lt_pow4 (by rwa [← hsh1_4])
              have ha1_lt_half : nsA m1 < 2 ^ (t - 1) :=
                lt_of_lt_two_mul_of_div_even (by positivity) (by omega) hdisj1
              have hau2 : nsA u2 = nsA m1 + 2 ^ (t - 1) - 1 := by
                unfold nsW at hwu2 hwm2; omega
              have hdiv_one : nsA u2 / 2 ^ (t - 1) = 1 :=
                div_eq_one_of_le_of_lt (by omega) (by omega)
              rw [hdiv_one] at hdisj2
              omega
          · exact absurd rfl hu
        refine ⟨hodd, ?_, ?_⟩
        · intro u hu
          rw [hrec] at hu
          have ha_pos : 1 ≤ nsA m := by
            have h2t_pos : 0 < 2 ^ t := by positivity
            omega
          rcases Finset.mem_union.mp (Polynomial.support_add hu) with h | h
          · have hb := hT1_bound u h
            exact ⟨hb.1, hb.2.1, fun ha0 => by omega⟩
          · have hb := hT2_bound u h
            exact ⟨hb.1, hb.2.1, fun ha0 => by omega⟩
        · intro _
          set tgt := nsCode (nsA m - 1) (nsB m)
          rw [hrec, Polynomial.coeff_add]
          by_cases ha1 : nsA m1 = 0
          · -- Term 1 is 0 at tgt, Term 2 is 1 at tgt!
            have hc1 : (Polynomial.X ^ (2 * sh1) * T3Poly (2 * m1 + 1)).coeff (2 * tgt + 1) = 0 := by
              by_contra hne
              have hb := (hT1_bound tgt (Polynomial.mem_support_iff.mpr hne)).2.2 ha1
              have hAt : nsA tgt = nsA m - 1 := (nsA_nsB_nsCode _ _).1
              have hBt : nsB tgt = nsB m := (nsA_nsB_nsCode _ _).2
              have hWt : nsW tgt = nsW m - 1 := by unfold nsW at hWm ⊢; omega
              omega
            have hdisj1 : bitDisj m1 sh2 := by
              rw [hsh2_4, bitDisj_pow4_iff, ha1]; simp
            have hab_m2 := nsA_add_of_bitDisj hdisj1
            rw [show m1 + sh2 = m2 from rfl, hsh2_4, nsA_pow4, nsB_pow4, add_zero, ha1,
              zero_add] at hab_m2
            have htgt_sub : tgt = nsCode (2 ^ (t - 1) - 1) (nsB m1) + sh2 := by
              set u2 := nsCode (2 ^ (t - 1) - 1) (nsB m1)
              have hu2_disj : bitDisj u2 sh2 := by
                rw [hsh2_4, bitDisj_pow4_iff, (nsA_nsB_nsCode _ _).1]
                have hlt : 2 ^ (t - 1) - 1 < 2 ^ (t - 1) := by
                  have : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
                  omega
                rw [Nat.div_eq_of_lt hlt]
              have hab_u := nsA_add_of_bitDisj hu2_disj
              rw [hsh2_4, nsA_pow4, nsB_pow4, add_zero, (nsA_nsB_nsCode _ _).1,
                (nsA_nsB_nsCode _ _).2] at hab_u
              rw [← hsh2_4] at hab_u
              rw [← nsCode_nsA_nsB (u2 + sh2), hab_u.1, hab_u.2]
              dsimp only [tgt]
              congr 1 <;> omega
            have hc2 : (Polynomial.X ^ (2 * sh2) * T3Poly (2 * m2 + 1)).coeff (2 * tgt + 1) = 1 := by
              rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
              have hidx : 2 * tgt + 1 - 2 * sh2 = 2 * nsCode (nsA m2 - 1) (nsB m2) + 1 := by
                rw [hab_m2.1, hab_m2.2]; omega
              rw [hidx]
              exact ih2.2.2 (by rw [hab_m2.1]; exact Nat.one_le_pow _ _ (by omega))
            rw [hc1, hc2, zero_add]
          · -- nsA m1 ≥ 1: Term 1 is 1 at tgt, Term 2 is 0 at tgt!
            have ha1_pos : 1 ≤ nsA m1 := by omega
            have hc2 : (Polynomial.X ^ (2 * sh2) * T3Poly (2 * m2 + 1)).coeff (2 * tgt + 1) = 0 := by
              by_contra hne
              exact (hT2_bound tgt (Polynomial.mem_support_iff.mpr hne)).2.2 ha1_pos rfl
            have htgt_sub : tgt = nsCode (nsA m1 - 1) (nsB m1) + sh1 := by
              set u1 := nsCode (nsA m1 - 1) (nsB m1)
              have hu1_disj : bitDisj u1 sh1 := by
                rw [hsh1_4, bitDisj_pow4_iff, (nsA_nsB_nsCode _ _).1]
                have ha1_lt : nsA m1 < 2 ^ t := nsA_lt_of_lt_pow4 (by rwa [← hsh1_4])
                rw [Nat.div_eq_of_lt (by omega)]
              have hab_u := nsA_add_of_bitDisj hu1_disj
              rw [hsh1_4, nsA_pow4, nsB_pow4, add_zero, (nsA_nsB_nsCode _ _).1,
                (nsA_nsB_nsCode _ _).2] at hab_u
              rw [← hsh1_4] at hab_u
              rw [← nsCode_nsA_nsB (u1 + sh1), hab_u.1, hab_u.2]
              dsimp only [tgt]
              congr 1 <;> omega
            have hc1 : (Polynomial.X ^ (2 * sh1) * T3Poly (2 * m1 + 1)).coeff (2 * tgt + 1) = 1 := by
              rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
              have hidx : 2 * tgt + 1 - 2 * sh1 = 2 * nsCode (nsA m1 - 1) (nsB m1) + 1 := by omega
              rw [hidx]
              exact ih1.2.2 ha1_pos
            rw [hc1, hc2, add_zero]
      · -- Case 2: j = 2 * t + 1 (t ≥ 1)
        have hj2t : j = 2 * t + 1 := by omega
        have ht1 : 1 ≤ t := by omega
        have hsh1_4 : sh1 = 2 * 4 ^ t := by
          rw [show sh1 = 2 ^ (2 * t + 1) by rw [← hj2t], pow_succ', pow_mul]; norm_num
        have hsh2_4 : sh2 = 2 * 4 ^ (t - 1) := by
          have : j - 2 = 2 * (t - 1) + 1 := by omega
          rw [show sh2 = 2 ^ (2 * (t - 1) + 1) by rw [← this], pow_succ', pow_mul]; norm_num
        have hdisj_m : bitDisj m1 sh1 := bitDisj_of_lt_pow2 hm1_lt
        have hm_eq : m = m1 + sh1 := by omega
        have hab_m := nsA_add_of_bitDisj hdisj_m
        rw [← hm_eq, hsh1_4, nsA_two_mul_pow4, nsB_two_mul_pow4, add_zero] at hab_m
        have hWm : nsW m = nsW m1 + 2 ^ t := by unfold nsW; omega
        have hWsh1 : nsW sh1 = 2 ^ t := by
          unfold nsW; rw [hsh1_4, nsA_two_mul_pow4, nsB_two_mul_pow4, zero_add]
        have hBsh1 : nsB sh1 = 2 ^ t := by rw [hsh1_4, nsB_two_mul_pow4]
        have hWsh2 : nsW sh2 = 2 ^ (t - 1) := by
          unfold nsW; rw [hsh2_4, nsA_two_mul_pow4, nsB_two_mul_pow4, zero_add]
        have hBsh2 : nsB sh2 = 2 ^ (t - 1) := by rw [hsh2_4, nsB_two_mul_pow4]
        have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ']
        have hsub_m2 := ns_subadd m1 sh2
        rw [show m1 + sh2 = m2 from rfl, hWsh2, hBsh2] at hsub_m2
        have hT1_bound : ∀ u, 2 * u + 1 ∈ (Polynomial.X ^ (2 * sh1) * T3Poly (2 * m1 + 1)).support →
            nsW u < nsW m ∧ (nsW u = nsW m - 1 → nsB u ≤ nsB m) ∧
            (nsA m = 0 → nsW u < nsW m - 1 ∨ (nsW u = nsW m - 1 ∧ nsB u < nsB m)) := by
          intro u hu
          rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hu
          split_ifs at hu with hle
          · set u1 := u - sh1
            have hu_eq : u = u1 + sh1 := by omega
            have hsub := ns_subadd u1 sh1
            rw [← hu_eq, hWsh1, hBsh1] at hsub
            have hidx : 2 * u + 1 - 2 * sh1 = 2 * u1 + 1 := by omega
            rw [hidx] at hu
            have hi := ih1.2.1 u1 (Polynomial.mem_support_iff.mpr hu)
            refine ⟨by omega, fun hweq => ?_, fun ha0 => ?_⟩
            · have hw1 : nsW u1 = nsW m1 - 1 := by omega
              have hweq' : nsW u = nsW u1 + 2 ^ t := by omega
              have hb1 := hi.2.1 hw1
              have hb2 := hsub.2.1 hweq'
              omega
            · have ha1 : nsA m1 = 0 := by omega
              rcases hi.2.2 ha1 with hlt | ⟨heq, hblt⟩
              · left; omega
              · by_cases hweq' : nsW u = nsW u1 + 2 ^ t
                · right; refine ⟨by omega, ?_⟩
                  have hb2 := hsub.2.1 hweq'
                  omega
                · left; omega
          · exact absurd rfl hu
        have hT2_strict : ∀ u, 2 * u + 1 ∈ (Polynomial.X ^ (2 * sh2) * T3Poly (2 * m2 + 1)).support →
            nsW u < nsW m - 1 ∨ (nsW u = nsW m - 1 ∧ nsB u < nsB m) := by
          intro u hu
          rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hu
          split_ifs at hu with hle
          · set u2 := u - sh2
            have hu_eq : u = u2 + sh2 := by omega
            have hsub := ns_subadd u2 sh2
            rw [← hu_eq, hWsh2, hBsh2] at hsub
            have hidx : 2 * u + 1 - 2 * sh2 = 2 * u2 + 1 := by omega
            rw [hidx] at hu
            have hi := ih2.2.1 u2 (Polynomial.mem_support_iff.mpr hu)
            by_cases hweq : nsW u = nsW m - 1
            · right; refine ⟨hweq, ?_⟩
              have hwm2 : nsW m2 = nsW m1 + 2 ^ (t - 1) := by omega
              have hwu2 : nsW u2 = nsW m2 - 1 := by omega
              have hwu : nsW u = nsW u2 + 2 ^ (t - 1) := by omega
              have hb1 := hsub_m2.2.1 hwm2
              have hb2 := hi.2.1 hwu2
              have hb3 := hsub.2.1 hwu
              by_contra hge
              have hbm2 : nsB m2 = nsB m1 + 2 ^ (t - 1) := by omega
              have hbu2 : nsB u2 = nsB m2 := by omega
              have hbu : nsB u = nsB u2 + 2 ^ (t - 1) := by omega
              have hdisj1 : bitDisj m1 sh2 := hsub_m2.2.2.mp ⟨hwm2, hbm2⟩
              have hdisj2 : bitDisj u2 sh2 := hsub.2.2.mp ⟨hwu, hbu⟩
              rw [hsh2_4, bitDisj_two_mul_pow4_iff] at hdisj1 hdisj2
              have hb1_lt : nsB m1 < 2 ^ t := nsB_lt_of_lt_two_mul_pow4 (by rwa [← hsh1_4])
              have hb1_lt_half : nsB m1 < 2 ^ (t - 1) :=
                lt_of_lt_two_mul_of_div_even (by positivity) (by omega) hdisj1
              have hdiv_one : nsB u2 / 2 ^ (t - 1) = 1 :=
                div_eq_one_of_le_of_lt (by omega) (by omega)
              rw [hdiv_one] at hdisj2
              omega
            · left; omega
          · exact absurd rfl hu
        refine ⟨hodd, ?_, ?_⟩
        · intro u hu
          rw [hrec] at hu
          rcases Finset.mem_union.mp (Polynomial.support_add hu) with h | h
          · exact hT1_bound u h
          · have hs := hT2_strict u h
            have h2t_pos : 0 < 2 ^ t := by positivity
            refine ⟨by omega, fun hweq => by omega, fun _ => hs⟩
        · intro ha_pos
          have ha1_pos : 1 ≤ nsA m1 := by omega
          set tgt := nsCode (nsA m - 1) (nsB m)
          rw [hrec, Polynomial.coeff_add]
          have hc2 : (Polynomial.X ^ (2 * sh2) * T3Poly (2 * m2 + 1)).coeff (2 * tgt + 1) = 0 := by
            by_contra hne
            have hs := hT2_strict tgt (Polynomial.mem_support_iff.mpr hne)
            have hAt : nsA tgt = nsA m - 1 := (nsA_nsB_nsCode _ _).1
            have hBt : nsB tgt = nsB m := (nsA_nsB_nsCode _ _).2
            have hWt : nsW tgt = nsW m - 1 := by unfold nsW at hWm ⊢; omega
            omega
          have htgt_sub : tgt = nsCode (nsA m1 - 1) (nsB m1) + sh1 := by
            set u1 := nsCode (nsA m1 - 1) (nsB m1)
            have hu1_disj : bitDisj u1 sh1 := by
              rw [hsh1_4, bitDisj_two_mul_pow4_iff, (nsA_nsB_nsCode _ _).2]
              have hb1_lt : nsB m1 < 2 ^ t := nsB_lt_of_lt_two_mul_pow4 (by rwa [← hsh1_4])
              rw [Nat.div_eq_of_lt hb1_lt]
            have hab_u := nsA_add_of_bitDisj hu1_disj
            rw [hsh1_4, nsA_two_mul_pow4, nsB_two_mul_pow4, add_zero, (nsA_nsB_nsCode _ _).1,
              (nsA_nsB_nsCode _ _).2] at hab_u
            rw [← hsh1_4] at hab_u
            rw [← nsCode_nsA_nsB (u1 + sh1), hab_u.1, hab_u.2]
            dsimp only [tgt]
            congr 1 <;> omega
          have hc1 : (Polynomial.X ^ (2 * sh1) * T3Poly (2 * m1 + 1)).coeff (2 * tgt + 1) = 1 := by
            rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
            have hidx : 2 * tgt + 1 - 2 * sh1 = 2 * nsCode (nsA m1 - 1) (nsB m1) + 1 := by omega
            rw [hidx]
            exact ih1.2.2 ha1_pos
          rw [hc1, hc2, add_zero]

/-- For a nonzero odd polynomial `P` killed by `T_3`, its `(nsW, nsB)`-maximal odd exponent
has `nsA = 0` and bounds all exponents in `P.support`; hence if `deg P < 4 * q^2` (with `q = 2^s`),
then `nsB < q`. -/
lemma kerT3_max_code {P : Polynomial (ZMod 2)} (hPne : P ≠ 0)
    (hodd : ∀ k ∈ P.support, Odd k) (hT3 : T3Map P = 0) :
    ∃ b : ℕ, 2 * (2 * nsG b) + 1 ∈ P.support ∧
      ∀ k ∈ P.support, k ≤ 2 * (2 * nsG b) + 1 := by
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hPne
  -- Key function for total lex order `(nsW ((k-1)/2), nsB ((k-1)/2))` encoded as a single ℕ or Prod
  set key : ℕ → ℕ × ℕ := fun k => (nsW ((k - 1) / 2), nsB ((k - 1) / 2))
  -- Compare via Lex
  have hex_max : ∃ kmax ∈ P.support, ∀ k ∈ P.support,
      nsW ((k - 1) / 2) < nsW ((kmax - 1) / 2) ∨
      (nsW ((k - 1) / 2) = nsW ((kmax - 1) / 2) ∧ nsB ((k - 1) / 2) ≤ nsB ((kmax - 1) / 2)) := by
    have hWne : (P.support.image fun k => nsW ((k - 1) / 2)).Nonempty := hsupp.image _
    set W := (P.support.image fun k => nsW ((k - 1) / 2)).max' hWne
    set S_W := P.support.filter fun k => nsW ((k - 1) / 2) = W
    have hSW_ne : S_W.Nonempty := by
      obtain ⟨k, hk, hkW⟩ := Finset.mem_image.mp (Finset.max'_mem _ hWne)
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkW⟩⟩
    have hBne : (S_W.image fun k => nsB ((k - 1) / 2)).Nonempty := hSW_ne.image _
    set B := (S_W.image fun k => nsB ((k - 1) / 2)).max' hBne
    obtain ⟨kmax, hkmax_SW, hkmax_B⟩ := Finset.mem_image.mp (Finset.max'_mem _ hBne)
    obtain ⟨hkmax, hkmax_W⟩ := Finset.mem_filter.mp hkmax_SW
    refine ⟨kmax, hkmax, fun k hk => ?_⟩
    have hleW : nsW ((k - 1) / 2) ≤ W :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k => nsW ((k - 1) / 2)) hk)
    by_cases heqW : nsW ((k - 1) / 2) = W
    · right
      refine ⟨by omega, ?_⟩
      have hkSW : k ∈ S_W := Finset.mem_filter.mpr ⟨hk, heqW⟩
      have hleB : nsB ((k - 1) / 2) ≤ B :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k => nsB ((k - 1) / 2)) hkSW)
      omega
    · left; omega
  obtain ⟨kmax, hkmax, hmax⟩ := hex_max
  obtain ⟨mmax, hmmax⟩ := hodd kmax hkmax
  have hmmax_div : (kmax - 1) / 2 = mmax := by omega
  have ha0 : nsA mmax = 0 := by
    by_contra ha_ne
    have ha_pos : 1 ≤ nsA mmax := by omega
    set tgt := 2 * nsCode (nsA mmax - 1) (nsB mmax) + 1
    have h0 : (T3Map P).coeff tgt = 0 := by rw [hT3, Polynomial.coeff_zero]
    unfold T3Map at h0
    rw [Polynomial.finsetSum_coeff] at h0
    rw [Finset.sum_eq_single kmax] at h0
    · rw [Polynomial.coeff_C_mul, hmmax, (T3Poly_odd_spec mmax).2.2 ha_pos, mul_one, ← hmmax] at h0
      exact Polynomial.mem_support_iff.mp hkmax h0
    · intro k hk hne
      rw [Polynomial.coeff_C_mul]
      obtain ⟨m, hm⟩ := hodd k hk
      have hm_div : (k - 1) / 2 = m := by omega
      have hcmp := hmax k hk
      rw [hm_div, hmmax_div] at hcmp
      have hne_m : m ≠ mmax := fun h => hne (by omega)
      have hstrict : nsW m < nsW mmax ∨ (nsW m = nsW mmax ∧ nsB m < nsB mmax) := by
        rcases hcmp with hlt | ⟨heq, hle⟩
        · exact Or.inl hlt
        · right; refine ⟨heq, lt_of_le_of_ne hle fun hbeq => hne_m ?_⟩
          have haeq : nsA m = nsA mmax := by unfold nsW at heq; omega
          rw [← nsCode_nsA_nsB m, ← nsCode_nsA_nsB mmax, haeq, hbeq]
      have hcoeff0 : (T3Poly k).coeff tgt = 0 := by
        by_contra hne0
        rw [hm] at hne0
        have hb := (T3Poly_odd_spec m).2.1 (nsCode (nsA mmax - 1) (nsB mmax))
          (Polynomial.mem_support_iff.mpr hne0)
        have hAt : nsA (nsCode (nsA mmax - 1) (nsB mmax)) = nsA mmax - 1 := (nsA_nsB_nsCode _ _).1
        have hBt : nsB (nsCode (nsA mmax - 1) (nsB mmax)) = nsB mmax := (nsA_nsB_nsCode _ _).2
        have hWt : nsW (nsCode (nsA mmax - 1) (nsB mmax)) = nsW mmax - 1 := by
          unfold nsW; omega
        rw [hWt, hBt] at hb
        rcases hstrict with hlt | ⟨heq, hblt⟩
        · omega
        · have := hb.2.1 (by omega)
          omega
      rw [hcoeff0, mul_zero]
    · intro h; exact absurd hkmax h
  refine ⟨nsB mmax, ?_, ?_⟩
  · have hmmax_eq : mmax = 2 * nsG (nsB mmax) := by
      have := nsCode_nsA_nsB mmax
      unfold nsCode at this
      rw [ha0, nsG_zero, zero_add] at this
      exact this.symm
    rwa [hmmax, hmmax_eq] at hkmax
  · intro k hk
    obtain ⟨m, hm⟩ := hodd k hk
    have hm_div : (k - 1) / 2 = m := by omega
    have hcmp := hmax k hk
    rw [hm_div, hmmax_div] at hcmp
    by_cases heq : m = mmax
    · have hmmax_eq : mmax = 2 * nsG (nsB mmax) := by
        have := nsCode_nsA_nsB mmax
        unfold nsCode at this
        rw [ha0, nsG_zero, zero_add] at this
        exact this.symm
      omega
    · have hWm : nsW mmax = nsB mmax := by unfold nsW; omega
      have hstrict : nsW m < nsB mmax ∨ (nsW m = nsB mmax ∧ nsB m < nsB mmax) := by
        rcases hcmp with hlt | ⟨heqW, hleB⟩
        · left; omega
        · right; refine ⟨by omega, lt_of_le_of_ne (by omega) fun hbeq => heq ?_⟩
          have haeq : nsA m = nsA mmax := by unfold nsW at heqW; omega
          rw [← nsCode_nsA_nsB m, ← nsCode_nsA_nsB mmax, haeq, hbeq]
      have hlt := nsCode_lt_two_nsG hstrict
      omega

/-- Cardinality bound: any finite `ZMod 2`-subspace of `ker T_3` supported on odd exponents `< 4 * q^2`
(where `q = 2^s`) has at most `2^q` elements. -/
lemma card_kerT3_bound (s : ℕ) (S : Finset (Polynomial (ZMod 2)))
    (hadd : ∀ P ∈ S, ∀ Q ∈ S, P + Q ∈ S)
    (hodd : ∀ P ∈ S, ∀ k ∈ P.support, Odd k)
    (hdeg : ∀ P ∈ S, ∀ k ∈ P.support, k < 4 * (2 ^ s) ^ 2)
    (hker : ∀ P ∈ S, T3Map P = 0) :
    S.card ≤ 2 ^ (2 ^ s) := by
  set q := 2 ^ s
  -- Every nonzero P in S has unique max odd exponent `2 * (2 * nsG b) + 1` with `b < q`
  have hmaxB : ∀ P ∈ S, P ≠ 0 → ∃ b < q,
      2 * (2 * nsG b) + 1 ∈ P.support ∧ ∀ k ∈ P.support, k ≤ 2 * (2 * nsG b) + 1 := by
    intro P hPS hPne
    obtain ⟨b, hb_mem, hb_max⟩ := kerT3_max_code hPne (hodd P hPS) (hker P hPS)
    refine ⟨b, ?_, hb_mem, hb_max⟩
    have hlt := hdeg P hPS _ hb_mem
    by_contra hge
    push Not at hge
    have h1 : nsG q ≤ nsG b := nsG_strictMono.monotone hge
    have h2 : nsG q = q ^ 2 := by
      dsimp only [q]; rw [nsG_pow2, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    omega
  -- Prove by induction on `n` that any `T ⊆ S` closed under `+` whose nonzero elements all have `b < n`
  -- has `T.card ≤ 2 ^ n`.
  suffices hgen : ∀ n : ℕ, ∀ T : Finset (Polynomial (ZMod 2)),
      (∀ P ∈ T, ∀ Q ∈ T, P + Q ∈ T) →
      (∀ P ∈ T, P ≠ 0 → ∃ b < n,
        2 * (2 * nsG b) + 1 ∈ P.support ∧ ∀ k ∈ P.support, k ≤ 2 * (2 * nsG b) + 1) →
      T.card ≤ 2 ^ n by
    exact hgen q S hadd hmaxB
  intro n
  induction n with
  | zero =>
    intro T _ hT
    have hsub : T ⊆ {0} := by
      intro P hPT
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨b, hb, _⟩ := hT P hPT hne
      omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ n ih =>
    intro T hTadd hT
    set k0 := 2 * (2 * nsG n) + 1
    set T0 := T.filter fun P => P.coeff k0 = 0
    set T1 := T.filter fun P => P.coeff k0 ≠ 0
    have hT0_card : T0.card ≤ 2 ^ n := by
      apply ih T0
      · intro P hP Q hQ
        rw [Finset.mem_filter] at hP hQ ⊢
        exact ⟨hTadd P hP.1 Q hQ.1, by rw [Polynomial.coeff_add, hP.2, hQ.2, add_zero]⟩
      · intro P hP hPne
        rw [Finset.mem_filter] at hP
        obtain ⟨b, hb, hmem, hmax⟩ := hT P hP.1 hPne
        refine ⟨b, ?_, hmem, hmax⟩
        by_cases hbn : b = n
        · subst hbn
          exact absurd hP.2 (Polynomial.mem_support_iff.mp hmem)
        · omega
    have hT1_card : T1.card ≤ T0.card := by
      by_cases hT1_ne : T1.Nonempty
      · obtain ⟨P0, hP0⟩ := hT1_ne
        have hP0_T : P0 ∈ T := (Finset.mem_filter.mp hP0).1
        have hP0_c : P0.coeff k0 = 1 := by
          have hne := (Finset.mem_filter.mp hP0).2
          have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
          exact h2 _ hne
        have hsub : T1.image (fun P => P + P0) ⊆ T0 := by
          intro Q hQ
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
          rw [Finset.mem_filter] at hP ⊢
          have hP_c : P.coeff k0 = 1 := by
            have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
            exact h2 _ hP.2
          refine ⟨hTadd P hP.1 P0 hP0_T, ?_⟩
          rw [Polynomial.coeff_add, hP_c, hP0_c]; decide
        have hinj : Set.InjOn (fun P => P + P0) T1 := by
          intro P _ Q _ heq
          exact add_right_cancel heq
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT1_ne, Finset.card_empty]
        exact Nat.zero_le _
    have hsplit : T.card = T0.card + T1.card := by
      simpa [T0, T1] using
        (Finset.card_filter_add_card_filter_not (s := T) (p := fun P => P.coeff k0 = 0)).symm
    rw [hsplit, pow_succ]
    omega


/- ### Section 4: Level-5 modular equation and `Tp5_odd_mem_span_deg_lt` -/

lemma Vp_Vp (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (f : PowerSeries (ZMod 2)) :
    Vp p (Vp q f) = Vp (p * q) f := by
  ext n
  conv_lhs => rw [coeff_Vp]
  conv_rhs => rw [coeff_Vp]
  by_cases hpq : p * q ∣ n
  · obtain ⟨m, rfl⟩ := hpq
    have hp' : p ∣ p * q * m := ⟨q * m, by ring⟩
    rw [if_pos hp', if_pos (dvd_mul_right (p * q) m), coeff_Vp]
    have hdiv1 : p * q * m / p = q * m := by
      rw [show p * q * m = p * (q * m) by ring, Nat.mul_div_cancel_left _ hp]
    rw [hdiv1, if_pos (dvd_mul_right q m), Nat.mul_div_cancel_left _ hq,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hp hq)]
  · rw [if_neg hpq]
    by_cases hp' : p ∣ n
    · rw [if_pos hp', coeff_Vp]
      have hq' : ¬ q ∣ n / p := by
        intro h
        apply hpq
        obtain ⟨a, rfl⟩ := hp'
        rw [Nat.mul_div_cancel_left a hp] at h
        obtain ⟨b, rfl⟩ := h
        exact ⟨b, by ring⟩
      rw [if_neg hq']
    · rw [if_neg hp']

lemma Vp_X (p : ℕ) (hp : 0 < p) : Vp p (PowerSeries.X : PowerSeries (ZMod 2)) = PowerSeries.X ^ p := by
  ext n
  rw [coeff_Vp, PowerSeries.coeff_X_pow]
  by_cases h : n = p
  · rw [h, if_pos (dvd_refl p), if_pos rfl, Nat.div_self hp]
    simp
  · rw [if_neg h]
    split_ifs with hd
    · obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k hp, PowerSeries.coeff_X, if_neg]
      intro hk
      subst hk
      exact h (mul_one p)
    · rfl

lemma Vp_injective {p : ℕ} (hp : 0 < p) {f g : PowerSeries (ZMod 2)} (h : Vp p f = Vp p g) :
    f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (p * n)) h
  rw [coeff_Vp, coeff_Vp, if_pos (dvd_mul_right p n), if_pos (dvd_mul_right p n),
    Nat.mul_div_cancel_left n hp] at hn
  exact hn

lemma ps_mul_left_cancel_of_coeff_zero_eq_one {a b c : PowerSeries (ZMod 2)}
    (ha : PowerSeries.coeff 0 a = 1) (h : a * b = a * c) : b = c := by
  have hzero : a * (b + c) = 0 := by
    rw [mul_add, h, charTwo_add_self]
  have hbc : b + c = 0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn := congrArg (PowerSeries.coeff n) hzero
      rw [map_zero, PowerSeries.coeff_mul] at hn
      have hmem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
      rw [Finset.sum_eq_single (0, n)] at hn
      · rw [ha, one_mul] at hn; simpa using hn
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx2 : x.2 < n := by
          rcases x with ⟨x1, x2⟩
          dsimp only at hx hne ⊢
          have : x1 ≠ 0 := fun h0 => hne (by ext <;> omega)
          omega
        rw [ih x.2 hx2, map_zero, mul_zero]
      · intro hnot; exact absurd hmem hnot
  calc b = b + (c + c) := by rw [charTwo_add_self, add_zero]
    _ = (b + c) + c := by ring
    _ = c := by rw [hbc, zero_add]

lemma ps_mul_left_cancel_of_coeff_zero_zero_one {a b c : PowerSeries (ZMod 2)}
    (ha0 : PowerSeries.coeff 0 a = 0) (ha1 : PowerSeries.coeff 1 a = 1)
    (h : a * b = a * c) : b = c := by
  have hzero : a * (b + c) = 0 := by
    rw [mul_add, h, charTwo_add_self]
  have hbc : b + c = 0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn := congrArg (PowerSeries.coeff (n + 1)) hzero
      rw [map_zero, PowerSeries.coeff_mul] at hn
      have hmem : (1, n) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_comm 1 n)
      rw [Finset.sum_eq_single (1, n)] at hn
      · rw [ha1, one_mul] at hn; simpa using hn
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rcases x with ⟨x1, x2⟩
        dsimp only at hx hne ⊢
        by_cases hx1 : x1 = 0
        · rw [hx1, ha0, zero_mul]
        · have hx2 : x2 < n := by
            have : x1 ≠ 1 := fun h1 => hne (by ext <;> omega)
            omega
          rw [ih x2 hx2, map_zero, mul_zero]
      · intro hnot; exact absurd hmem hnot
  calc b = b + (c + c) := by rw [charTwo_add_self, add_zero]
    _ = (b + c) + c := by ring
    _ = c := by rw [hbc, zero_add]

/- #### Part 4a: Finite Jacobi triple product and `G_PS`, `H_PS`, `eulerPS`, `triPS` -/

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev zVar : ZPoly := Polynomial.X

private noncomputable def P_jtp (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def sigma_jtp : ZPoly →+* ZPoly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_jtp_C (a : QPoly) : sigma_jtp (Polynomial.C a) = Polynomial.C a := by
  simp [sigma_jtp]

private lemma sigma_jtp_zVar : sigma_jtp zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [sigma_jtp, zVar]

private lemma sigma_jtp_coeff (f : ZPoly) (r : ℕ) :
    (sigma_jtp f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_jtp_C, sigma_jtp_zVar, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_jtp_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma_jtp (P_jtp N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P_jtp N := by
  induction N with
  | zero => simp [P_jtp]; ring
  | succ N ih =>
    have hP : P_jtp (N + 1) = P_jtp N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P_jtp; rw [Finset.prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_jtp_C, sigma_jtp_zVar]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]; ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]; ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]; ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (sigma_jtp (P_jtp N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma_jtp (P_jtp N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P_jtp N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P_jtp N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by rw [hq4]; ring

private lemma P_jtp_coeff_of_gt (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P_jtp N).coeff r = 0 := by
  induction N with
  | zero => intro r hr; simp [P_jtp, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P_jtp (N + 1) = P_jtp N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P_jtp; rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]; ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P_jtp N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P_jtp N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, Polynomial.coeff_mul_X, ih (r - 1) (by omega), mul_zero]
    have h2 : (P_jtp N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr2 : r = (r - 2) + 2 := by omega
      rw [hr2, Polynomial.coeff_mul_X_pow, ih (r - 2) (by omega), mul_zero]
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_jtp_coeff_top (N : ℕ) : (P_jtp N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  induction N with
  | zero => simp [P_jtp]
  | succ N ih =>
    have hP : P_jtp (N + 1) = P_jtp N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P_jtp; rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]; ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P_jtp N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_jtp_coeff_of_gt N _ (by omega), zero_mul]
    have h1 : (P_jtp N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, P_jtp_coeff_of_gt N _ (by omega), mul_zero]
    have h2 : (P_jtp N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_jtp_coeff_symm (N : ℕ) : ∀ r : ℕ, r ≤ 2 * N → (P_jtp N).coeff (2 * N - r) = (P_jtp N).coeff r := by
  induction N with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ N ih =>
    intro r hr
    set a : QPoly := qVar ^ (2 * N + 1)
    set b : QPoly := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P_jtp (N + 1) = P_jtp N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P_jtp; rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]; rw [hsq, map_add, map_one, map_mul]; ring
    have hexpand : ∀ m : ℕ, (P_jtp (N + 1)).coeff m =
        a * (P_jtp N).coeff m + b * (if 1 ≤ m then (P_jtp N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P_jtp N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]; congr 1
          change (P_jtp N * Polynomial.X).coeff m = _
          rcases m with _ | m <;> simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]; congr 1
        change (P_jtp N * Polynomial.X ^ 2).coeff m = _
        rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P_jtp N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P_jtp N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · have heq : 2 * (N + 1) - r = 2 * N - (r - 2) := by omega
        rw [heq, ih (r - 2) (by omega)]
      · exact P_jtp_coeff_of_gt N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P_jtp N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P_jtp N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [P_jtp_coeff_of_gt N (r - 1) (by omega), P_jtp_coeff_of_gt N _ (by omega)]
      · exact P_jtp_coeff_of_gt N _ (by omega)
      · exact (P_jtp_coeff_of_gt N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P_jtp N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P_jtp N).coeff r := by
      split_ifs with h2
      · have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r (by omega)]
      · exact (P_jtp_coeff_of_gt N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]; ring

private lemma P_jtp_coeff_recurrence (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P_jtp N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P_jtp N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : ZPoly => f.coeff (N + m)) (P_jtp_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma_jtp (P_jtp N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P_jtp N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P_jtp N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      sigma_jtp_coeff (P_jtp N) (N + m),
      show (zVar * sigma_jtp (P_jtp N)).coeff (N + m) = (sigma_jtp (P_jtp N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      sigma_jtp_coeff (P_jtp N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P_jtp N).coeff (N + m) =
      qVar ^ (2 * N) * ((P_jtp N).coeff (N + m) + qVar ^ (2 * N + 1) * (P_jtp N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P_jtp N).coeff (N + m) = (P_jtp N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : 2 * (N + m) = 2 * N + 2 * m := by omega
  have he3 : qVar ^ (2 * N + 1) = qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  calc qVar ^ (2 * N) * ((P_jtp N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P_jtp N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P_jtp N).coeff (N + m)) := by rw [he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P_jtp N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P_jtp N).coeff (N + m - 1)) := by linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P_jtp N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P_jtp N).coeff (N + m - 1) := by rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P_jtp N).coeff (N + m - 1)) := by ring

private lemma P_jtp_coeff_product (N t : ℕ) (ht : t ≤ N) :
    (P_jtp N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero => simpa using P_jtp_coeff_top N
  | succ t ih =>
    have hrec := P_jtp_coeff_recurrence N (N - t) (by omega) (by omega)
    have hidx1 : N + (N - t) = 2 * N - t := by omega
    have hidx2 : 2 * N - t - 1 = 2 * N - (t + 1) := by omega
    have hexp1 : 2 * N + 2 * (N - t) = 4 * N - 2 * t := by omega
    have hexp2 : 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) := by omega
    rw [hidx1, hidx2, hexp1, hexp2] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    apply mul_left_cancel₀ (pow_ne_zero (2 * (N - t) - 1) Polynomial.X_ne_zero)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P_jtp N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P_jtp N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P_jtp N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P_jtp N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih (by omega)]
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by rw [hsq, pow_add]; ring

private lemma coeff_mul_prod_one_sub_q_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : QPoly) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    rw [ih (fun j hj => he j (Finset.mem_insert_of_mem hj)) (g * (1 - qVar ^ e i)),
      mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (he i (Finset.mem_insert_self i s)))]
    rw [hgt, sub_zero]

private lemma P_jtp_coeff_mul_even_prod_coeff (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P_jtp N).coeff (N + k) * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  rw [show N + k = 2 * N - (N - k) by omega, P_jtp_coeff_product N (N - k) (by omega),
    show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : QPoly, (qVar ^ (k ^ 2) * h).coeff m = 0 := fun h => by
      change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)]

private lemma P_jtp_coeff_mul_even_prod_coeff_any (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P_jtp N).coeff r * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  by_cases hle : N ≤ r
  · set k := r - N
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [show r = N + k by omega]
    exact P_jtp_coeff_mul_even_prod_coeff N k m (by omega) hcond
  · set k := N - r
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [show r = 2 * N - (N + k) by omega, P_jtp_coeff_symm N (N + k) (by omega)]
    exact P_jtp_coeff_mul_even_prod_coeff N k m (by omega) hcond

private lemma P_jtp_eq_sum (N : ℕ) :
    P_jtp N = ∑ r ∈ Finset.range (2 * N + 1), Polynomial.C ((P_jtp N).coeff r) * zVar ^ r := by
  apply Polynomial.ext; intro r; rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [Finset.sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P_jtp N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [P_jtp_coeff_of_gt N r (by omega)]; symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := Finset.mem_range.mp hb; omega
    change (Polynomial.C ((P_jtp N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]

noncomputable def eulerPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ) then (1 : ZMod 2) else 0

noncomputable def triPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ m : ℕ, m * (m + 1) / 2 = n then (1 : ZMod 2) else 0

noncomputable def G_PS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ k : ℤ, k * (5 * k + 1) = 2 * (n : ℤ) then (1 : ZMod 2) else 0

noncomputable def H_PS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ k : ℤ, k * (5 * k + 3) = 2 * (n : ℤ) then (1 : ZMod 2) else 0

lemma coeff_eulerPS (n : ℕ) :
    PowerSeries.coeff n eulerPS =
      if ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ) then (1 : ZMod 2) else 0 :=
  PowerSeries.coeff_mk _ _

lemma coeff_triPS (n : ℕ) :
    PowerSeries.coeff n triPS =
      if ∃ m : ℕ, m * (m + 1) / 2 = n then (1 : ZMod 2) else 0 :=
  PowerSeries.coeff_mk _ _

lemma coeff_G_PS (n : ℕ) :
    PowerSeries.coeff n G_PS =
      if ∃ k : ℤ, k * (5 * k + 1) = 2 * (n : ℤ) then (1 : ZMod 2) else 0 :=
  PowerSeries.coeff_mk _ _

lemma coeff_H_PS (n : ℕ) :
    PowerSeries.coeff n H_PS =
      if ∃ k : ℤ, k * (5 * k + 3) = 2 * (n : ℤ) then (1 : ZMod 2) else 0 :=
  PowerSeries.coeff_mk _ _

private lemma coeff_map_int_zmod2 (f : QPoly) (n : ℕ) :
    ((f.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)).coeff n) = (f.coeff n : ZMod 2) := by
  simp

private lemma coeff_coe_poly_ps {R : Type*} [Semiring R] (f : Polynomial R) (n : ℕ) :
    (f : PowerSeries R).coeff n = f.coeff n := by
  simp

private lemma coeff_mul_eq_of_le {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma euler_pentagonal_fin_int (d : ℕ) :
    let N := 4 * d + 3
    ((∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))).coeff d : ZMod 2) =
      if ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) then 1 else 0 := by
  intro N
  set φ : ZPoly →+* QPoly := Polynomial.eval₂RingHom (Polynomial.expand ℤ 3) (-qVar)
  have hφ_C (a : QPoly) : φ (Polynomial.C a) = Polynomial.expand ℤ 3 a := by simp [φ]
  have hφ_z : φ zVar = -qVar := by simp [φ, zVar]
  have hφ_P : φ (P_jtp N) = (-qVar) ^ N *
      ∏ k ∈ Finset.range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))) := by
    unfold P_jtp
    rw [map_prod, show (-qVar : QPoly) ^ N = ∏ _k ∈ Finset.range N, (-qVar) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 3 (qVar ^ (2 * k + 1)) = qVar ^ (6 * k + 3) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]; congr 1; ring
    rw [hexp, show qVar ^ (6 * k + 4) = qVar ^ (6 * k + 3) * qVar by rw [← pow_succ],
      show qVar ^ (6 * k + 3) = qVar * qVar ^ (6 * k + 2) by rw [← pow_succ']]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 3 evenProd =
      ∏ j ∈ Finset.range N, (1 - qVar ^ (6 * j + 6)) := by
    dsimp only [evenProd]; rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]; congr 2; ring
  have hLHS : Polynomial.expand ℤ 3 evenProd * φ (P_jtp N) =
      (-qVar) ^ N * Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))) := by
    rw [hexp_even, hφ_P]
    have hmerge : ∀ M : ℕ,
        (∏ j ∈ Finset.range M, (1 - qVar ^ (6 * j + 6))) *
        (∏ k ∈ Finset.range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
        ∏ m ∈ Finset.range (3 * M), (1 - qVar ^ (2 * (m + 1))) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, show 3 * (M + 1) = 3 * M + 3 by omega,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        calc _ = ((∏ j ∈ Finset.range M, (1 - qVar ^ (6 * j + 6))) *
                  (∏ k ∈ Finset.range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))))) *
                  ((1 - qVar ^ (6 * M + 2)) * (1 - qVar ^ (6 * M + 4)) *
                    (1 - qVar ^ (6 * M + 6))) := by ring
          _ = _ := by
              rw [ih]
              rw [show 2 * (3 * M + 1) = 6 * M + 2 by omega,
                show 2 * (3 * M + 1 + 1) = 6 * M + 4 by omega,
                show 2 * (3 * M + 2 + 1) = 6 * M + 6 by omega]; ring
    have hexp2 : Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))) =
        ∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, ← hmerge N]; ring
  have hRHS : Polynomial.expand ℤ 3 evenProd * φ (P_jtp N) =
      ∑ r ∈ Finset.range (2 * N + 1),
        Polynomial.expand ℤ 3 ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r := by
    conv_lhs => rw [P_jtp_eq_sum N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul]; ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-qVar) ^ N *
      Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1)))).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))).coeff d := by
    have hpow : (-qVar) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ N := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]; congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      Polynomial.expand ℤ 3 ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (-qVar) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, ← mul_assoc, mul_comm _ (Polynomial.C _), mul_assoc, Polynomial.coeff_C_mul]; congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle, Polynomial.coeff_expand (by omega : 0 < 3)]
      by_cases hdvd : 3 ∣ (N + 2 * d - r)
      · rw [if_pos hdvd]
        set m := (N + 2 * d - r) / 3
        have hm3 : 3 * m = N + 2 * d - r := Nat.mul_div_cancel' hdvd
        set k := ((r : ℤ) - N).natAbs
        have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
          by_cases hk : k ≤ 2 * d + 1
          · right; omega
          · left
            have hm_le : m ≤ 2 * d + 1 := by omega
            have hk_ge : 2 * d + 2 ≤ k := by omega
            nlinarith
        have hmatch := P_jtp_coeff_mul_even_prod_coeff_any N r m hrle hcond
        change ((P_jtp N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
        rw [hmatch, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · rfl
      · rw [if_neg hdvd, if_neg]
        intro heq; exact hdvd ⟨((r : ℤ) - N).natAbs ^ 2, by omega⟩
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]; simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]; split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ)
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := hex
    have hkbound : k.natAbs ≤ N := by
      have h2 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h0 : (0 : ℤ) ≤ (k.natAbs : ℤ) := Int.natCast_nonneg _
      have hle1 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hle2 : -k ≤ (k.natAbs : ℤ) := by
        have := Int.le_natAbs (a := -k); rwa [Int.natAbs_neg] at this
      have hN : (N : ℤ) = 4 * (d : ℤ) + 3 := by dsimp only [N]; push_cast; ring
      exact_mod_cast (by nlinarith only [hk, h2, h0, hle1, hle2, hN] : (k.natAbs : ℤ) ≤ (N : ℤ))
    set r₀ : ℕ := (N + k).toNat
    have hr₀_eq : (r₀ : ℤ) = (N : ℤ) + k := by omega
    have hr₀_mem : r₀ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₀_cond : 3 * ((r₀ : ℤ) - N).natAbs ^ 2 + r₀ = N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by rw [hr₀_eq]; simp
      rw [h1]; zify; rw [sq_abs, hr₀_eq]; linarith
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos hr₀_cond]
    · intro r hr hne; rw [if_neg]; intro hcond; apply hne
      set k' : ℤ := (r : ℤ) - N
      have hk'_eq : k' * (3 * k' + 1) = 2 * (d : ℤ) := by
        have hz : (3 * k'.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
        dsimp only [k'] at hz ⊢; nlinarith [Int.natAbs_sq ((r : ℤ) - N)]
      have hdiff : (k' - k) * (3 * (k' + k) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2 <;> omega
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; intro hcond; apply hex
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (3 * ((r : ℤ) - N).natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

private lemma jacobi_cube_fin_int (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      if ∃ m : ℕ, m * (m + 1) / 2 = d then 1 else 0 := by
  intro N
  set ψ : ZPoly →+* ZPoly := Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : QPoly) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : ZPoly :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ Finset.range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Finset.Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P_jtp N) = (1 - zVar) * R := by
    unfold P_jtp; rw [map_prod]
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    have hfac (k : ℕ) :
        ψ ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
          (zVar + Polynomial.C (qVar ^ (2 * k + 1)))) =
        Polynomial.C qVar * (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar) *
          (Polynomial.C (qVar ^ (2 * k)) - zVar) := by
      rw [map_mul, map_add, map_add, map_one, map_mul, hψ_C, hψ_z]
      rw [show qVar ^ (2 * k + 2) = qVar * qVar * qVar ^ (2 * k) by rw [pow_add, pow_two]; ring,
        show qVar ^ (2 * k + 1) = qVar * qVar ^ (2 * k) by rw [pow_succ']]
      simp only [Polynomial.C_mul, Polynomial.C_neg]; ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
    conv_lhs => arg 2; rw [hsplit, Finset.prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]; ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P_jtp N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]; simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : QPoly) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ Finset.range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Finset.Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : QPoly) ^ (N - 1) * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Finset.Ico 1 N = (Finset.range (N - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ Finset.range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : QPoly) * (1 - qVar ^ (2 * (j + 1))) := fun j _ => by simp [zVar]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P_jtp N))).eval 1 =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * (P_jtp N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [P_jtp_eq_sum N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]
    simp; ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : QPoly) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]
        rw [map_pow, map_neg, map_one, pow_succ']; ring
      calc evenProd * -((-1 : QPoly) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : QPoly) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]; congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]; conv_lhs => rw [← hN1]
        rw [Finset.prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = evenProd ^ 2 * ((∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
                (1 - qVar ^ (2 * N))) := by rw [hlast]
          _ = _ := by ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]; congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      (r : QPoly) * ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (r : QPoly) * ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P_jtp N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : QPoly) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
      rw [h1, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hpow, Polynomial.coeff_C_mul]; congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      set m := N + 2 * d - r
      set k := ((r : ℤ) - N).natAbs
      have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
        by_cases hk : k ≤ 2 * d + 1
        · right; omega
        · left
          have hm_le : m ≤ 2 * d + k := by omega
          have hk_ge : 2 * d + 2 ≤ k := by omega
          nlinarith
      have hmatch := P_jtp_coeff_mul_even_prod_coeff_any N r m hrle hcond
      change ((P_jtp N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
      rw [hmatch, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]; simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, Int.cast_mul, hneg1 r, mul_one, Int.cast_natCast]; split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hm2d : m * (m + 1) = 2 * d := by omega
    have hmle : m + 1 ≤ N := by dsimp only [N]; nlinarith only [hm2d]
    set r₁ : ℕ := N + m
    set r₂ : ℕ := N - (m + 1)
    have hr₁_mem : r₁ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₂_mem : r₂ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ Finset.range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) = 0 := by
      intro r _ h1 h2; rw [if_neg]; intro hcond
      set k : ℤ := (r : ℤ) - N
      have hkeq : k * (k + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hz : (k.natAbs : ℤ) ^ 2 + (r : ℤ) = (N : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hcond
        have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by exact_mod_cast hm2d
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hkdef : k = (r : ℤ) - (N : ℤ) := rfl
        nlinarith only [hz, hm', hsq, hkdef]
      have hfac : (k - m) * (k + m + 1) = 0 := by linarith only [hkeq]
      rcases mul_eq_zero.mp hfac with ha | hb
      · apply h1; omega
      · apply h2; omega
    have hpair : ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ Finset.range (2 * N + 1) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; intro hcond; apply hex
    set k : ℤ := (r : ℤ) - N
    have hkeq : k * (k + 1) = 2 * (d : ℤ) := by
      have hz : (k.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
      nlinarith [Int.natAbs_sq k]
    by_cases h0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hkm : k = (m : ℤ) := by omega
      rw [hkm] at hkeq; refine ⟨m, ?_⟩
      have hm' : m * (m + 1) = 2 * d := by exact_mod_cast hkeq
      omega
    · set m : ℕ := (-k).toNat - 1
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hkm] at hkeq; refine ⟨m, ?_⟩
      have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by push_cast at hkeq; linarith
      have hm'' : m * (m + 1) = 2 * d := by exact_mod_cast hm'
      omega

private lemma eulerPS_eq_prod_coeff (d M : ℕ) (hM : d ≤ M) :
    (∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      eulerPS.coeff d := by
  set N := 4 * d + 3
  set L := max M (3 * N)
  have hpoly : ∀ K : ℕ,
      (∏ m ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))) =
      ((∏ m ∈ Finset.range K, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]; simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ m ∈ Finset.range K₂, (1 - qVar ^ (m + 1))).coeff d) =
      ((∏ m ∈ Finset.range K₁, (1 - qVar ^ (m + 1))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : Finset.range K₂ = Finset.range K₁ ∪ Finset.Ico K₁ K₂ := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K₁) (Finset.Ico K₁ K₂) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj]
    exact coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun m => m + 1) d
      (fun m hm => by simp only [Finset.mem_Ico] at hm; omega) _
  rw [hpoly M, coeff_coe_poly_ps, coeff_map_int_zmod2]
  have h1 := htrim M L hM (le_max_left _ _)
  have h2 := htrim (3 * N) L (by omega) (le_max_right _ _)
  rw [← h1, h2]
  simpa [eulerPS] using euler_pentagonal_fin_int d

lemma eulerPS_cube_eq_triPS : eulerPS ^ 3 = triPS := by
  apply PowerSeries.ext; intro d
  set N := 6 * d + 5
  set P_N : PowerSeries (ZMod 2) :=
    ∏ m ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
  have hagree : ∀ m ≤ d, eulerPS.coeff m = P_N.coeff m := fun m hm =>
    (eulerPS_eq_prod_coeff m N (by omega)).symm
  have h2 : ∀ m ≤ d, (eulerPS * eulerPS).coeff m = (P_N * P_N).coeff m := fun m hm =>
    coeff_mul_eq_of_le (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : (eulerPS ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact coeff_mul_eq_of_le h2 hagree
  rw [h3]
  have hpoly : P_N ^ 3 =
      (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    have hbase : P_N =
        ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
      dsimp only [P_N]; induction N with
      | zero => simp
      | succ K ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
          Polynomial.coe_mul, ih]; simp [qVar]
    rw [hbase, Polynomial.map_pow, Polynomial.coe_pow]
  rw [hpoly, coeff_coe_poly_ps, coeff_map_int_zmod2]
  simpa [triPS] using jacobi_cube_fin_int d

lemma deltaPS_eq_X_mul_Vp4_eulerPS_pow6 :
    deltaPS = PowerSeries.X * (Vp 4 eulerPS) ^ 6 := by
  have h6 : eulerPS ^ 6 = Vp 2 triPS := by
    rw [show eulerPS ^ 6 = (eulerPS ^ 3) ^ 2 by ring, eulerPS_cube_eq_triPS]
    ext n
    rw [coeff_sq_zmod2, coeff_Vp]
    by_cases h : Even n
    · rw [if_pos h, if_pos (even_iff_two_dvd.mp h)]
    · rw [if_neg h, if_neg (fun hd => h (even_iff_two_dvd.mpr hd))]
  rw [← Vp_pow 4 (by omega), h6, Vp_Vp 4 2 (by omega) (by omega)]
  ext n
  rw [coeff_deltaPS]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, if_neg]
    rintro ⟨j, hj, h0⟩
    have hj0 : j = 0 := by nlinarith
    subst hj0
    exact Nat.not_odd_zero hj
  · rw [PowerSeries.coeff_succ_X_mul, coeff_Vp]
    have hiff : (∃ j : ℕ, Odd j ∧ n + 1 = j ^ 2) ↔
        (8 ∣ n ∧ ∃ m : ℕ, m * (m + 1) / 2 = n / 8) := by
      constructor
      · rintro ⟨j, ⟨m, rfl⟩, hjn⟩
        have hn : n = 4 * m * (m + 1) := by nlinarith
        have hev : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
        obtain ⟨t, ht⟩ := hev
        have h8 : 8 ∣ n := ⟨t, by linarith⟩
        refine ⟨h8, m, ?_⟩
        have hdiv1 : m * (m + 1) / 2 = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
        have hdiv2 : n / 8 = t := by
          rw [show n = 8 * t by linarith, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv1, hdiv2]
      · rintro ⟨⟨t, rfl⟩, m, hm⟩
        rw [Nat.mul_div_cancel_left t (by omega)] at hm
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        refine ⟨2 * m + 1, ⟨m, rfl⟩, by nlinarith⟩
    by_cases hA : ∃ j : ℕ, Odd j ∧ n + 1 = j ^ 2
    · obtain ⟨h8, hB⟩ := hiff.mp hA
      rw [if_pos hA, if_pos h8, coeff_triPS, if_pos hB]
    · rw [if_neg hA]
      by_cases h8 : 8 ∣ n
      · rw [if_pos h8, coeff_triPS, if_neg (fun hB => hA (hiff.mpr ⟨h8, hB⟩))]
      · rw [if_neg h8]

private lemma G_fin_int (d : ℕ) :
    let N := 6 * d + 5
    ((∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
        (1 - qVar ^ (5 * k + 2)))).coeff d : ZMod 2) =
      if ∃ k : ℤ, k * (5 * k + 1) = 2 * (d : ℤ) then 1 else 0 := by
  intro N
  set φ : ZPoly →+* QPoly := Polynomial.eval₂RingHom (Polynomial.expand ℤ 5) (-qVar)
  have hφ_C (a : QPoly) : φ (Polynomial.C a) = Polynomial.expand ℤ 5 a := by simp [φ]
  have hφ_z : φ zVar = -qVar := by simp [φ, zVar]
  have hφ_P : φ (P_jtp N) = (-qVar) ^ N *
      ∏ k ∈ Finset.range N, ((1 - qVar ^ (10 * k + 6)) * (1 - qVar ^ (10 * k + 4))) := by
    unfold P_jtp
    rw [map_prod, show (-qVar : QPoly) ^ N = ∏ _k ∈ Finset.range N, (-qVar) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 5 (qVar ^ (2 * k + 1)) = qVar ^ (10 * k + 5) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]; congr 1; ring
    rw [hexp, show qVar ^ (10 * k + 6) = qVar ^ (10 * k + 5) * qVar by rw [← pow_succ],
      show qVar ^ (10 * k + 5) = qVar * qVar ^ (10 * k + 4) by rw [← pow_succ']]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 5 evenProd =
      ∏ j ∈ Finset.range N, (1 - qVar ^ (10 * j + 10)) := by
    dsimp only [evenProd]; rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]; congr 2; ring
  have hLHS : Polynomial.expand ℤ 5 evenProd * φ (P_jtp N) =
      (-qVar) ^ N * Polynomial.expand ℤ 2
        (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
          (1 - qVar ^ (5 * k + 2)))) := by
    rw [hexp_even, hφ_P]
    have hexp2 : Polynomial.expand ℤ 2
        (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
          (1 - qVar ^ (5 * k + 2)))) =
        ∏ k ∈ Finset.range N, ((1 - qVar ^ (10 * k + 10)) *
          ((1 - qVar ^ (10 * k + 6)) * (1 - qVar ^ (10 * k + 4)))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [map_mul, map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
      rw [show 2 * (5 * k + 5) = 10 * k + 10 by ring,
        show 2 * (5 * k + 3) = 10 * k + 6 by ring,
        show 2 * (5 * k + 2) = 10 * k + 4 by ring, mul_assoc]
    rw [hexp2, mul_left_comm, ← Finset.prod_mul_distrib]
  have hRHS : Polynomial.expand ℤ 5 evenProd * φ (P_jtp N) =
      ∑ r ∈ Finset.range (2 * N + 1),
        Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r := by
    conv_lhs => rw [P_jtp_eq_sum N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul, mul_assoc, mul_comm (Polynomial.expand ℤ 5 evenProd),
      mul_assoc, mul_comm ((-qVar) ^ r)]
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-qVar) ^ N * Polynomial.expand ℤ 2
      (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
        (1 - qVar ^ (5 * k + 2))))).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
        (1 - qVar ^ (5 * k + 2)))).coeff d := by
    have hpow : (-qVar) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ N := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]
    refine congrArg ((-1 : ℤ) ^ N * ·) ?_
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 5 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (-qVar) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    have hrew : Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((-1 : ℤ) ^ r) *
          (Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * qVar ^ r) := by
      rw [hpow, mul_left_comm]
    rw [hrew, Polynomial.coeff_C_mul]
    refine congrArg ((-1 : ℤ) ^ r * ·) ?_
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle, Polynomial.coeff_expand (by omega : 0 < 5)]
      by_cases hdvd : 5 ∣ (N + 2 * d - r)
      · rw [if_pos hdvd]
        set m := (N + 2 * d - r) / 5
        have hm5 : 5 * m = N + 2 * d - r := Nat.mul_div_cancel' hdvd
        set k := ((r : ℤ) - N).natAbs
        have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
          by_cases hk : k ≤ 2 * d + 1
          · right; omega
          · left
            have hm_le : 5 * m ≤ 2 * d + k := by omega
            have hk_ge : 2 * d + 2 ≤ k := by omega
            nlinarith
        have hmatch := P_jtp_coeff_mul_even_prod_coeff_any N r m hrle hcond
        change ((P_jtp N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
        rw [hmatch, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · rfl
      · rw [if_neg hdvd, if_neg]
        intro heq; exact hdvd ⟨((r : ℤ) - N).natAbs ^ 2, by omega⟩
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]; simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 5 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if 5 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]; split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ k : ℤ, k * (5 * k + 1) = 2 * (d : ℤ)
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := hex
    have hkbound : k.natAbs ≤ N := by
      have h2 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h0 : (0 : ℤ) ≤ (k.natAbs : ℤ) := Int.natCast_nonneg _
      have hle1 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hle2 : -k ≤ (k.natAbs : ℤ) := by
        have := Int.le_natAbs (a := -k); rwa [Int.natAbs_neg] at this
      have hN : (N : ℤ) = 6 * (d : ℤ) + 5 := by dsimp only [N]; push_cast; ring
      exact_mod_cast (by nlinarith only [hk, h2, h0, hle1, hle2, hN] : (k.natAbs : ℤ) ≤ (N : ℤ))
    set r₀ : ℕ := (N + k).toNat
    have hr₀_eq : (r₀ : ℤ) = (N : ℤ) + k := by omega
    have hr₀_mem : r₀ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₀_cond : 5 * ((r₀ : ℤ) - N).natAbs ^ 2 + r₀ = N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by rw [hr₀_eq]; simp
      rw [h1]; zify; rw [sq_abs, hr₀_eq]; linarith
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos hr₀_cond]
    · intro r _ hne; rw [if_neg]; intro hcond; apply hne
      set k' : ℤ := (r : ℤ) - N
      have hk'_eq : k' * (5 * k' + 1) = 2 * (d : ℤ) := by
        have hz : (5 * k'.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
        dsimp only [k'] at hz ⊢; nlinarith [Int.natAbs_sq ((r : ℤ) - N)]
      have hdiff : (k' - k) * (5 * (k' + k) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2 <;> omega
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; intro hcond; apply hex
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (5 * ((r : ℤ) - N).natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

private lemma H_fin_int (d : ℕ) :
    let N := 6 * d + 5
    ((∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
        (1 - qVar ^ (5 * k + 1)))).coeff d : ZMod 2) =
      if ∃ k : ℤ, k * (5 * k + 3) = 2 * (d : ℤ) then 1 else 0 := by
  intro N
  set φ : ZPoly →+* QPoly := Polynomial.eval₂RingHom (Polynomial.expand ℤ 5) (-(qVar ^ 3))
  have hφ_C (a : QPoly) : φ (Polynomial.C a) = Polynomial.expand ℤ 5 a := by simp [φ]
  have hφ_z : φ zVar = -(qVar ^ 3) := by simp [φ, zVar]
  have hφ_P : φ (P_jtp N) = (-(qVar ^ 3)) ^ N *
      ∏ k ∈ Finset.range N, ((1 - qVar ^ (10 * k + 8)) * (1 - qVar ^ (10 * k + 2))) := by
    unfold P_jtp
    rw [map_prod, show (-(qVar ^ 3) : QPoly) ^ N = ∏ _k ∈ Finset.range N, (-(qVar ^ 3)) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 5 (qVar ^ (2 * k + 1)) = qVar ^ (10 * k + 5) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]; congr 1; ring
    rw [hexp, show qVar ^ (10 * k + 8) = qVar ^ (10 * k + 5) * qVar ^ 3 by rw [← pow_add],
      show qVar ^ (10 * k + 5) = qVar ^ 3 * qVar ^ (10 * k + 2) by
        rw [← pow_add]; congr 1; omega]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 5 evenProd =
      ∏ j ∈ Finset.range N, (1 - qVar ^ (10 * j + 10)) := by
    dsimp only [evenProd]; rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]; congr 2; ring
  have hLHS : Polynomial.expand ℤ 5 evenProd * φ (P_jtp N) =
      (-(qVar ^ 3)) ^ N * Polynomial.expand ℤ 2
        (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
          (1 - qVar ^ (5 * k + 1)))) := by
    rw [hexp_even, hφ_P]
    have hexp2 : Polynomial.expand ℤ 2
        (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
          (1 - qVar ^ (5 * k + 1)))) =
        ∏ k ∈ Finset.range N, ((1 - qVar ^ (10 * k + 10)) *
          ((1 - qVar ^ (10 * k + 8)) * (1 - qVar ^ (10 * k + 2)))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [map_mul, map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
      rw [show 2 * (5 * k + 5) = 10 * k + 10 by ring,
        show 2 * (5 * k + 4) = 10 * k + 8 by ring,
        show 2 * (5 * k + 1) = 10 * k + 2 by ring, mul_assoc]
    rw [hexp2, mul_left_comm, ← Finset.prod_mul_distrib]
  have hRHS : Polynomial.expand ℤ 5 evenProd * φ (P_jtp N) =
      ∑ r ∈ Finset.range (2 * N + 1),
        Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * (-(qVar ^ 3)) ^ r := by
    conv_lhs => rw [P_jtp_eq_sum N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul, mul_assoc, mul_comm (Polynomial.expand ℤ 5 evenProd),
      mul_assoc, mul_comm ((-(qVar ^ 3)) ^ r)]
  have hcoeff := congrArg (fun f : QPoly => f.coeff (3 * N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-(qVar ^ 3)) ^ N * Polynomial.expand ℤ 2
      (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
        (1 - qVar ^ (5 * k + 1))))).coeff (3 * N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ k ∈ Finset.range N, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
        (1 - qVar ^ (5 * k + 1)))).coeff d := by
    have hpow : (-(qVar ^ 3)) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ (3 * N) := by
      rw [show (-(qVar ^ 3) : QPoly) = Polynomial.C (-1 : ℤ) * qVar ^ 3 by simp, mul_pow,
        map_pow, ← pow_mul]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]
    refine congrArg ((-1 : ℤ) ^ N * ·) ?_
    change (Polynomial.X ^ (3 * N) * _).coeff (3 * N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show 3 * N + 2 * d - 3 * N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * (-(qVar ^ 3)) ^ r).coeff (3 * N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 5 * ((r : ℤ) - N).natAbs ^ 2 + 3 * r = 3 * N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (-(qVar ^ 3)) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ (3 * r) := by
      rw [show (-(qVar ^ 3) : QPoly) = Polynomial.C (-1 : ℤ) * qVar ^ 3 by simp, mul_pow,
        map_pow, ← pow_mul]
    have hrew : Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * (-(qVar ^ 3)) ^ r =
        Polynomial.C ((-1 : ℤ) ^ r) *
          (Polynomial.expand ℤ 5 ((P_jtp N).coeff r * evenProd) * qVar ^ (3 * r)) := by
      rw [hpow, mul_left_comm]
    rw [hrew, Polynomial.coeff_C_mul]
    refine congrArg ((-1 : ℤ) ^ r * ·) ?_
    change (_ * Polynomial.X ^ (3 * r)).coeff (3 * N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : 3 * r ≤ 3 * N + 2 * d
    · rw [if_pos hle, Polynomial.coeff_expand (by omega : 0 < 5)]
      by_cases hdvd : 5 ∣ (3 * N + 2 * d - 3 * r)
      · rw [if_pos hdvd]
        set m := (3 * N + 2 * d - 3 * r) / 5
        have hm5 : 5 * m = 3 * N + 2 * d - 3 * r := Nat.mul_div_cancel' hdvd
        set k := ((r : ℤ) - N).natAbs
        have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
          by_cases hk : k ≤ 2 * d + 1
          · right; omega
          · left
            have hm_le : 5 * m ≤ 2 * d + 3 * k := by omega
            have hk_ge : 2 * d + 2 ≤ k := by omega
            nlinarith
        have hmatch := P_jtp_coeff_mul_even_prod_coeff_any N r m hrle hcond
        change ((P_jtp N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
        rw [hmatch, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · rfl
      · rw [if_neg hdvd, if_neg]
        intro heq; exact hdvd ⟨((r : ℤ) - N).natAbs ^ 2, by omega⟩
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]; simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 5 * ((r : ℤ) - N).natAbs ^ 2 + 3 * r = 3 * N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if 5 * ((r : ℤ) - N).natAbs ^ 2 + 3 * r = 3 * N + 2 * d then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]; split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ k : ℤ, k * (5 * k + 3) = 2 * (d : ℤ)
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := hex
    have hkbound : k.natAbs ≤ N := by
      have h2 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h0 : (0 : ℤ) ≤ (k.natAbs : ℤ) := Int.natCast_nonneg _
      have hle1 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hle2 : -k ≤ (k.natAbs : ℤ) := by
        have := Int.le_natAbs (a := -k); rwa [Int.natAbs_neg] at this
      have hN : (N : ℤ) = 6 * (d : ℤ) + 5 := by dsimp only [N]; push_cast; ring
      exact_mod_cast (by nlinarith only [hk, h2, h0, hle1, hle2, hN] : (k.natAbs : ℤ) ≤ (N : ℤ))
    set r₀ : ℕ := (N + k).toNat
    have hr₀_eq : (r₀ : ℤ) = (N : ℤ) + k := by omega
    have hr₀_mem : r₀ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₀_cond : 5 * ((r₀ : ℤ) - N).natAbs ^ 2 + 3 * r₀ = 3 * N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by rw [hr₀_eq]; simp
      rw [h1]; zify; rw [sq_abs, hr₀_eq]; linarith
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos hr₀_cond]
    · intro r _ hne; rw [if_neg]; intro hcond; apply hne
      set k' : ℤ := (r : ℤ) - N
      have hk'_eq : k' * (5 * k' + 3) = 2 * (d : ℤ) := by
        have hz : (5 * k'.natAbs ^ 2 + 3 * r : ℤ) = (3 * N + 2 * d : ℤ) := by exact_mod_cast hcond
        dsimp only [k'] at hz ⊢; nlinarith [Int.natAbs_sq ((r : ℤ) - N)]
      have hdiff : (k' - k) * (5 * (k' + k) + 3) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2 <;> omega
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; intro hcond; apply hex
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (5 * ((r : ℤ) - N).natAbs ^ 2 + 3 * r : ℤ) = (3 * N + 2 * d : ℤ) := by exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

private lemma G_PS_eq_prod_coeff (d M : ℕ) (hM : d ≤ M) :
    (∏ k ∈ Finset.range M, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
      (1 - PowerSeries.X ^ (5 * k + 3)) * (1 - PowerSeries.X ^ (5 * k + 2)))).coeff d =
      G_PS.coeff d := by
  set N := 6 * d + 5
  set L := max M N
  have hpoly : ∀ K : ℕ,
      (∏ k ∈ Finset.range K, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
        (1 - PowerSeries.X ^ (5 * k + 3)) * (1 - PowerSeries.X ^ (5 * k + 2)))) =
      ((∏ k ∈ Finset.range K, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
        (1 - qVar ^ (5 * k + 2)))).map (Int.castRingHom (ZMod 2)) : PowerSeries (ZMod 2)) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]; simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ k ∈ Finset.range K₂, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
        (1 - qVar ^ (5 * k + 2)))).coeff d) =
      ((∏ k ∈ Finset.range K₁, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
        (1 - qVar ^ (5 * k + 2)))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : Finset.range K₂ = Finset.range K₁ ∪ Finset.Ico K₁ K₂ := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K₁) (Finset.Ico K₁ K₂) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hico : ∏ k ∈ Finset.Ico K₁ K₂, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 3)) *
          (1 - qVar ^ (5 * k + 2))) =
        (∏ k ∈ Finset.Ico K₁ K₂, (1 - qVar ^ (5 * k + 5))) *
        (∏ k ∈ Finset.Ico K₁ K₂, (1 - qVar ^ (5 * k + 3))) *
        (∏ k ∈ Finset.Ico K₁ K₂, (1 - qVar ^ (5 * k + 2))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hsplit, Finset.prod_union hdisj, hico, ← mul_assoc]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun k => 5 * k + 2) d
      (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)]
    rw [← mul_assoc]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun k => 5 * k + 3) d
      (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun k => 5 * k + 5) d
      (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)]
  rw [hpoly M, coeff_coe_poly_ps, coeff_map_int_zmod2]
  rw [← htrim M L hM (le_max_left _ _), htrim N L (by omega) (le_max_right _ _)]
  simpa [G_PS] using G_fin_int d

private lemma H_PS_eq_prod_coeff (d M : ℕ) (hM : d ≤ M) :
    (∏ k ∈ Finset.range M, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
      (1 - PowerSeries.X ^ (5 * k + 4)) * (1 - PowerSeries.X ^ (5 * k + 1)))).coeff d =
      H_PS.coeff d := by
  set N := 6 * d + 5
  set L := max M N
  have hpoly : ∀ K : ℕ,
      (∏ k ∈ Finset.range K, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
        (1 - PowerSeries.X ^ (5 * k + 4)) * (1 - PowerSeries.X ^ (5 * k + 1)))) =
      ((∏ k ∈ Finset.range K, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
        (1 - qVar ^ (5 * k + 1)))).map (Int.castRingHom (ZMod 2)) : PowerSeries (ZMod 2)) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]; simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ k ∈ Finset.range K₂, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
        (1 - qVar ^ (5 * k + 1)))).coeff d) =
      ((∏ k ∈ Finset.range K₁, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
        (1 - qVar ^ (5 * k + 1)))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : Finset.range K₂ = Finset.range K₁ ∪ Finset.Ico K₁ K₂ := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K₁) (Finset.Ico K₁ K₂) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hico : ∏ k ∈ Finset.Ico K₁ K₂, ((1 - qVar ^ (5 * k + 5)) * (1 - qVar ^ (5 * k + 4)) *
          (1 - qVar ^ (5 * k + 1))) =
        (∏ k ∈ Finset.Ico K₁ K₂, (1 - qVar ^ (5 * k + 5))) *
        (∏ k ∈ Finset.Ico K₁ K₂, (1 - qVar ^ (5 * k + 4))) *
        (∏ k ∈ Finset.Ico K₁ K₂, (1 - qVar ^ (5 * k + 1))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hsplit, Finset.prod_union hdisj, hico, ← mul_assoc]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun k => 5 * k + 1) d
      (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)]
    rw [← mul_assoc]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun k => 5 * k + 4) d
      (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun k => 5 * k + 5) d
      (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)]
  rw [hpoly M, coeff_coe_poly_ps, coeff_map_int_zmod2]
  rw [← htrim M L hM (le_max_left _ _), htrim N L (by omega) (le_max_right _ _)]
  simpa [H_PS] using H_fin_int d

lemma Vp5_eulerPS_eq_prod_coeff (d M : ℕ) (hM : d ≤ M) :
    (∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * (k + 1)))).coeff d =
      (Vp 5 eulerPS).coeff d := by
  have hVp : ∀ K : ℕ, (∏ k ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * (k + 1)))) =
      Vp 5 (∏ k ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (k + 1))) := by
    intro K
    induction K with
    | zero => simp [Vp_one 5 (by omega)]
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Vp_mul 5 (by omega), ih]
      congr 1
      have hneg : ∀ x : PowerSeries (ZMod 2), -x = x := fun x =>
        neg_eq_iff_add_eq_zero.mpr (charTwo_add_self x)
      have hsub : (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (K + 1)) =
          1 + PowerSeries.X ^ (K + 1) := by rw [sub_eq_add_neg, hneg]
      have hsub5 : (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * (K + 1))) =
          1 + PowerSeries.X ^ (5 * (K + 1)) := by rw [sub_eq_add_neg, hneg]
      rw [hsub, hsub5, Vp_add, Vp_one 5 (by omega), Vp_pow 5 (by omega), Vp_X 5 (by omega), pow_mul]
  rw [hVp M, coeff_Vp, coeff_Vp]
  split_ifs with h5
  · exact eulerPS_eq_prod_coeff (d / 5) M (by omega)
  · rfl

lemma G_mul_H_eq : G_PS * H_PS = eulerPS * Vp 5 eulerPS := by
  apply PowerSeries.ext; intro d
  set G_d : PowerSeries (ZMod 2) :=
    ∏ k ∈ Finset.range d, ((1 - PowerSeries.X ^ (5 * k + 5)) *
      (1 - PowerSeries.X ^ (5 * k + 3)) * (1 - PowerSeries.X ^ (5 * k + 2)))
  set H_d : PowerSeries (ZMod 2) :=
    ∏ k ∈ Finset.range d, ((1 - PowerSeries.X ^ (5 * k + 5)) *
      (1 - PowerSeries.X ^ (5 * k + 4)) * (1 - PowerSeries.X ^ (5 * k + 1)))
  set E_d : PowerSeries (ZMod 2) :=
    ∏ m ∈ Finset.range (5 * d), (1 - PowerSeries.X ^ (m + 1))
  set V_d : PowerSeries (ZMod 2) :=
    ∏ k ∈ Finset.range d, (1 - PowerSeries.X ^ (5 * (k + 1)))
  have h1 : (G_PS * H_PS).coeff d = (G_d * H_d).coeff d :=
    coeff_mul_eq_of_le (fun m hm => (G_PS_eq_prod_coeff m d hm).symm)
      (fun m hm => (H_PS_eq_prod_coeff m d hm).symm)
  have h2 : (eulerPS * Vp 5 eulerPS).coeff d = (E_d * V_d).coeff d :=
    coeff_mul_eq_of_le (fun m hm => (eulerPS_eq_prod_coeff m (5 * d) (by omega)).symm)
      (fun m hm => (Vp5_eulerPS_eq_prod_coeff m d hm).symm)
  rw [h1, h2]
  have hprod : ∀ K : ℕ,
      (∏ k ∈ Finset.range K, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
        (1 - PowerSeries.X ^ (5 * k + 3)) * (1 - PowerSeries.X ^ (5 * k + 2)))) *
      (∏ k ∈ Finset.range K, ((1 - PowerSeries.X ^ (5 * k + 5)) *
        (1 - PowerSeries.X ^ (5 * k + 4)) * (1 - PowerSeries.X ^ (5 * k + 1)))) =
      (∏ m ∈ Finset.range (5 * K), (1 - PowerSeries.X ^ (m + 1))) *
      (∏ k ∈ Finset.range K, (1 - PowerSeries.X ^ (5 * (k + 1)))) := by
    intro K
    induction K with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      conv_rhs =>
        arg 1
        rw [show 5 * (M + 1) = 5 * M + 5 by omega,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_succ]
      conv_rhs =>
        arg 2
        rw [Finset.prod_range_succ]
      rw [show 5 * M + 1 + 1 = 5 * M + 2 by omega,
        show 5 * M + 2 + 1 = 5 * M + 3 by omega,
        show 5 * M + 3 + 1 = 5 * M + 4 by omega,
        show 5 * M + 4 + 1 = 5 * M + 5 by omega,
        show 5 * (M + 1) = 5 * M + 5 by omega]
      set pG := ∏ k ∈ Finset.range M, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
        (1 - PowerSeries.X ^ (5 * k + 3)) * (1 - PowerSeries.X ^ (5 * k + 2)))
      set pH := ∏ k ∈ Finset.range M, ((1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * k + 5)) *
        (1 - PowerSeries.X ^ (5 * k + 4)) * (1 - PowerSeries.X ^ (5 * k + 1)))
      set pE := ∏ m ∈ Finset.range (5 * M), (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
      set pV := ∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (5 * (k + 1)))
      set f1 : PowerSeries (ZMod 2) := 1 - PowerSeries.X ^ (5 * M + 1)
      set f2 : PowerSeries (ZMod 2) := 1 - PowerSeries.X ^ (5 * M + 2)
      set f3 : PowerSeries (ZMod 2) := 1 - PowerSeries.X ^ (5 * M + 3)
      set f4 : PowerSeries (ZMod 2) := 1 - PowerSeries.X ^ (5 * M + 4)
      set f5 : PowerSeries (ZMod 2) := 1 - PowerSeries.X ^ (5 * M + 5)
      calc pG * (f5 * f3 * f2) * (pH * (f5 * f4 * f1))
          = (pG * pH) * (f1 * f2 * f3 * f4 * f5 * f5) := by ring
        _ = (pE * pV) * (f1 * f2 * f3 * f4 * f5 * f5) := by rw [ih]
        _ = pE * f1 * f2 * f3 * f4 * f5 * (pV * f5) := by ring
  rw [hprod d]

/- #### Part 4b: 5-dissection of `eulerPS` and `phi3` involution (`A0 * A2 = (Vp 5 eulerPS) ^ 2`) -/

noncomputable def A0 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => eulerPS.coeff (5 * n)

noncomputable def A2 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => eulerPS.coeff (5 * n + 2)

lemma coeff_A0 (n : ℕ) : PowerSeries.coeff n A0 = eulerPS.coeff (5 * n) :=
  PowerSeries.coeff_mk _ _

lemma coeff_A2 (n : ℕ) : PowerSeries.coeff n A2 = eulerPS.coeff (5 * n + 2) :=
  PowerSeries.coeff_mk _ _

lemma eulerPS_coeff_iff_sq (m : ℕ) :
    (∃ k : ℤ, k * (3 * k + 1) = 2 * (m : ℤ)) ↔ ∃ x : ℕ, x ^ 2 = 24 * m + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(6 * k + 1).natAbs, ?_⟩
    zify
    rw [sq_abs]
    linarith
  · rintro ⟨x, hx⟩
    have hmod : x % 6 = 1 ∨ x % 6 = 5 := by
      have hsq : x ^ 2 % 6 = 1 := by omega
      have hlt : x % 6 < 6 := Nat.mod_lt x (by omega)
      have hsq' : (x % 6) * (x % 6) % 6 = 1 := by
        rw [← Nat.mul_mod, ← sq]; exact hsq
      interval_cases (x % 6) <;> norm_num at hsq' <;> omega
    rcases hmod with h1 | h5
    · refine ⟨(x / 6 : ℤ), ?_⟩
      have hx6 : (x : ℤ) = 6 * (x / 6 : ℤ) + 1 := by omega
      have hxz : (x : ℤ) ^ 2 = 24 * (m : ℤ) + 1 := by exact_mod_cast hx
      nlinarith
    · refine ⟨-((x / 6 + 1 : ℕ) : ℤ), ?_⟩
      have hx6 : (x : ℤ) = 6 * (x / 6 : ℤ) + 5 := by omega
      have hxz : (x : ℤ) ^ 2 = 24 * (m : ℤ) + 1 := by exact_mod_cast hx
      push_cast; nlinarith

lemma eulerPS_five_dissect :
    eulerPS = Vp 5 A0 + PowerSeries.X * Vp 25 eulerPS + PowerSeries.X ^ 2 * Vp 5 A2 := by
  ext n
  simp only [map_add]
  have hmod : n % 5 < 5 := Nat.mod_lt n (by omega)
  set q := n / 5
  have hnq : n = 5 * q + n % 5 := by omega
  have h1 : ∀ f : PowerSeries (ZMod 2), PowerSeries.coeff n (PowerSeries.X * f) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0 := fun f => by
    rcases n with _ | m
    · simp
    · simp [PowerSeries.coeff_succ_X_mul]
  have h2 : ∀ f : PowerSeries (ZMod 2), PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      if 2 ≤ n then PowerSeries.coeff (n - 2) f else 0 := fun f => by
    rcases n with _ | _ | m
    · simp [pow_two, mul_assoc]
    · simp [pow_two, mul_assoc]
    · simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
  rw [h1, h2]
  have hr := hmod
  interval_cases hrem : n % 5
  · -- n = 5 * q
    have h5n : 5 ∣ n := ⟨q, by omega⟩
    rw [coeff_Vp, if_pos h5n, show n / 5 = q by omega, coeff_A0, show 5 * q = n by omega]
    have ht1 : (if 1 ≤ n then PowerSeries.coeff (n - 1) (Vp 25 eulerPS) else 0) = 0 := by
      split_ifs with h
      · rw [coeff_Vp, if_neg (by omega)]
      · rfl
    have ht2 : (if 2 ≤ n then PowerSeries.coeff (n - 2) (Vp 5 A2) else 0) = 0 := by
      split_ifs with h
      · rw [coeff_Vp, if_neg (by omega)]
      · rfl
    rw [ht1, ht2, add_zero, add_zero]
  · -- n = 5 * q + 1
    have hndiv0 : ¬ 5 ∣ n := by omega
    rw [coeff_Vp, if_neg hndiv0, if_pos (by omega), coeff_Vp]
    have ht2 : (if 2 ≤ n then PowerSeries.coeff (n - 2) (Vp 5 A2) else 0) = 0 := by
      split_ifs with h
      · rw [coeff_Vp, if_neg (by omega)]
      · rfl
    rw [ht2, zero_add, add_zero, show n - 1 = 5 * q by omega]
    rw [coeff_eulerPS, eulerPS_coeff_iff_sq]
    by_cases h25 : 25 ∣ 5 * q
    · rw [if_pos h25, coeff_eulerPS, eulerPS_coeff_iff_sq]
      obtain ⟨c, hc⟩ := h25
      have hqc : q = 5 * c := by omega
      rw [show 5 * q / 25 = c by omega]
      have hiff : (∃ x : ℕ, x ^ 2 = 24 * n + 1) ↔ (∃ x : ℕ, x ^ 2 = 24 * c + 1) := by
        constructor
        · rintro ⟨x, hx⟩
          have hx5 : 5 ∣ x := Nat.prime_five.dvd_of_dvd_pow ⟨120 * c + 5, by rw [hx]; omega⟩
          obtain ⟨z, rfl⟩ := hx5
          exact ⟨z, by nlinarith⟩
        · rintro ⟨z, hz⟩
          exact ⟨5 * z, by nlinarith⟩
      simp only [hiff]; split_ifs <;> rfl
    · rw [if_neg h25, if_neg]
      rintro ⟨x, hx⟩
      have hx5 : 5 ∣ x := Nat.prime_five.dvd_of_dvd_pow ⟨24 * q + 5, by rw [hx]; omega⟩
      obtain ⟨z, rfl⟩ := hx5
      apply h25
      have hz2 : 25 * z ^ 2 = 120 * q + 25 := by nlinarith
      have h5q : 5 ∣ q := by omega
      obtain ⟨c, hc⟩ := h5q
      exact ⟨c, by omega⟩
  · -- n = 5 * q + 2
    have hndiv0 : ¬ 5 ∣ n := by omega
    have hndiv1 : ¬ 25 ∣ n - 1 := by omega
    rw [coeff_Vp, if_neg hndiv0, if_pos (by omega), coeff_Vp, if_neg hndiv1,
      if_pos (by omega), coeff_Vp, if_pos ⟨q, by omega⟩, show (n - 2) / 5 = q by omega,
      coeff_A2, show 5 * q + 2 = n by omega, zero_add, zero_add]
  · -- n = 5 * q + 3
    have hndiv0 : ¬ 5 ∣ n := by omega
    have hndiv1 : ¬ 25 ∣ n - 1 := by omega
    have hndiv2 : ¬ 5 ∣ n - 2 := by omega
    rw [coeff_Vp, if_neg hndiv0, if_pos (by omega), coeff_Vp, if_neg hndiv1,
      if_pos (by omega), coeff_Vp, if_neg hndiv2, add_zero, add_zero]
    rw [coeff_eulerPS, eulerPS_coeff_iff_sq, if_neg]
    rintro ⟨x, hx⟩
    have hsq5 : (x % 5) * (x % 5) % 5 = 3 := by
      rw [← Nat.mul_mod, ← sq]; omega
    have hlt5 : x % 5 < 5 := Nat.mod_lt x (by omega)
    interval_cases (x % 5) <;> norm_num at hsq5
  · -- n = 5 * q + 4
    have hndiv0 : ¬ 5 ∣ n := by omega
    have hndiv1 : ¬ 25 ∣ n - 1 := by omega
    have hndiv2 : ¬ 5 ∣ n - 2 := by omega
    rw [coeff_Vp, if_neg hndiv0, if_pos (by omega), coeff_Vp, if_neg hndiv1,
      if_pos (by omega), coeff_Vp, if_neg hndiv2, add_zero, add_zero]
    rw [coeff_eulerPS, eulerPS_coeff_iff_sq, if_neg]
    rintro ⟨x, hx⟩
    have hsq5 : (x % 5) * (x % 5) % 5 = 2 := by
      rw [← Nat.mul_mod, ← sq]; omega
    have hlt5 : x % 5 < 5 := Nat.mod_lt x (by omega)
    interval_cases (x % 5) <;> norm_num at hsq5

lemma A0_coeff_sq (a : ℕ) :
    A0.coeff a = if ∃ x : ℕ, x ^ 2 = 120 * a + 1 then (1 : ZMod 2) else 0 := by
  rw [coeff_A0, coeff_eulerPS, eulerPS_coeff_iff_sq]
  simp only [show 24 * (5 * a) + 1 = 120 * a + 1 by ring]
  split_ifs <;> rfl

lemma A2_coeff_sq (a : ℕ) :
    A2.coeff a = if ∃ x : ℕ, x ^ 2 = 120 * a + 49 then (1 : ZMod 2) else 0 := by
  rw [coeff_A2, coeff_eulerPS, eulerPS_coeff_iff_sq]
  simp only [show 24 * (5 * a + 2) + 1 = 120 * a + 49 by ring]
  split_ifs <;> rfl

lemma Vp5_eulerPS_coeff_sq (a : ℕ) :
    (Vp 5 eulerPS).coeff a = if ∃ x : ℕ, x ^ 2 = 120 * a + 25 then (1 : ZMod 2) else 0 := by
  rw [coeff_Vp]
  by_cases h5 : 5 ∣ a
  · obtain ⟨c, rfl⟩ := h5
    rw [if_pos (dvd_mul_right 5 c), Nat.mul_div_cancel_left c (by omega), coeff_eulerPS,
      eulerPS_coeff_iff_sq]
    have hiff : (∃ x : ℕ, x ^ 2 = 24 * c + 1) ↔ (∃ x : ℕ, x ^ 2 = 120 * (5 * c) + 25) := by
      constructor
      · rintro ⟨x, hx⟩; exact ⟨5 * x, by nlinarith⟩
      · rintro ⟨x, hx⟩
        obtain ⟨z, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow ⟨120 * c + 5, by rw [hx]; omega⟩
        exact ⟨z, by nlinarith⟩
    simp only [hiff]; split_ifs <;> rfl
  · rw [if_neg h5, if_neg]
    rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow ⟨24 * a + 5, by rw [hx]; omega⟩
    apply h5
    have hz2 : 25 * z ^ 2 = 120 * a + 25 := by nlinarith
    omega

lemma G_PS_coeff_sq (b : ℕ) :
    G_PS.coeff b = if ∃ y : ℕ, 3 * y ^ 2 = 120 * b + 3 then (1 : ZMod 2) else 0 := by
  rw [coeff_G_PS]
  have hiff : (∃ k : ℤ, k * (5 * k + 1) = 2 * (b : ℤ)) ↔ (∃ y : ℕ, 3 * y ^ 2 = 120 * b + 3) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(10 * k + 1).natAbs, ?_⟩
      zify; rw [sq_abs]; linarith
    · rintro ⟨y, hy⟩
      have hy1 : y ^ 2 = 40 * b + 1 := by omega
      have hmod : y % 10 = 1 ∨ y % 10 = 9 := by
        have hlt : y % 10 < 10 := Nat.mod_lt y (by omega)
        have hsq : (y % 10) * (y % 10) % 10 = 1 := by rw [← Nat.mul_mod, ← sq]; omega
        interval_cases (y % 10) <;> norm_num at hsq <;> omega
      rcases hmod with h1 | h9
      · refine ⟨(y / 10 : ℤ), ?_⟩
        have hy10 : (y : ℤ) = 10 * (y / 10 : ℤ) + 1 := by omega
        have hyz : (y : ℤ) ^ 2 = 40 * (b : ℤ) + 1 := by exact_mod_cast hy1
        nlinarith
      · refine ⟨-((y / 10 + 1 : ℕ) : ℤ), ?_⟩
        have hy10 : (y : ℤ) = 10 * (y / 10 : ℤ) + 9 := by omega
        have hyz : (y : ℤ) ^ 2 = 40 * (b : ℤ) + 1 := by exact_mod_cast hy1
        push_cast; nlinarith
  simp only [hiff]

lemma H_PS_coeff_sq (b : ℕ) :
    H_PS.coeff b = if ∃ y : ℕ, 3 * y ^ 2 = 120 * b + 27 then (1 : ZMod 2) else 0 := by
  rw [coeff_H_PS]
  have hiff : (∃ k : ℤ, k * (5 * k + 3) = 2 * (b : ℤ)) ↔ (∃ y : ℕ, 3 * y ^ 2 = 120 * b + 27) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(10 * k + 3).natAbs, ?_⟩
      zify; rw [sq_abs]; linarith
    · rintro ⟨y, hy⟩
      have hy9 : y ^ 2 = 40 * b + 9 := by omega
      have hmod : y % 10 = 3 ∨ y % 10 = 7 := by
        have hlt : y % 10 < 10 := Nat.mod_lt y (by omega)
        have hsq : (y % 10) * (y % 10) % 10 = 9 := by rw [← Nat.mul_mod, ← sq]; omega
        interval_cases (y % 10) <;> norm_num at hsq <;> omega
      rcases hmod with h3 | h7
      · refine ⟨(y / 10 : ℤ), ?_⟩
        have hy10 : (y : ℤ) = 10 * (y / 10 : ℤ) + 3 := by omega
        have hyz : (y : ℤ) ^ 2 = 40 * (b : ℤ) + 9 := by exact_mod_cast hy9
        nlinarith
      · refine ⟨-((y / 10 + 1 : ℕ) : ℤ), ?_⟩
        have hy10 : (y : ℤ) = 10 * (y / 10 : ℤ) + 7 := by omega
        have hyz : (y : ℤ) ^ 2 = 40 * (b : ℤ) + 9 := by exact_mod_cast hy9
        push_cast; nlinarith
  simp only [hiff]

private lemma phi3_mod120_card_zero (n C : ℕ) (hC : C = 28 ∨ C = 52) :
    let N := 120 * n + C
    ((((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
      fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = N).card : ZMod 2) = 0 := by
  intro N
  set S := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = N
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_involution (fun p _ => phi3 p) ?_ ?_ ?_ ?_
  · intro _ _; exact CharTwo.add_self_eq_zero 1
  · intro p hp _ hfix
    have hmem := (Finset.mem_filter.mp hp).2
    rcases (phi3_fixed_iff p hmem.1 hmem.2.1).mp hfix with h1 | h3
    · have h4 : 4 * p.2 ^ 2 = N := by rw [← hmem.2.2, h1]; ring
      have hlt5 : p.2 % 5 < 5 := Nat.mod_lt p.2 (by omega)
      have hsq5 : (p.2 % 5) * (p.2 % 5) % 5 = (N / 4) % 5 := by
        rw [← Nat.mul_mod, ← sq]
        have : p.2 ^ 2 = N / 4 := by omega
        rw [this]
      rcases hC with rfl | rfl
      · have : (N / 4) % 5 = 2 := by dsimp only [N]; omega
        rw [this] at hsq5; interval_cases (p.2 % 5) <;> norm_num at hsq5
      · have : (N / 4) % 5 = 3 := by dsimp only [N]; omega
        rw [this] at hsq5; interval_cases (p.2 % 5) <;> norm_num at hsq5
    · have h12 : 12 * p.2 ^ 2 = N := by rw [← hmem.2.2, h3]; ring
      rcases hC with rfl | rfl <;> omega
  · intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    have hodd := phi3_odd p hmem.1 hmem.2.1
    have hsq := phi3_sq p hmem.1 hmem.2.1
    rw [hmem.2.2] at hsq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by nlinarith, by nlinarith⟩, hodd.1, hodd.2, hsq⟩
  · intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    exact phi3_invol p hmem.1 hmem.2.1

private lemma odd_of_sq_mod2 {x : ℕ} (h : x ^ 2 % 2 = 1) : Odd x := by
  rw [Nat.odd_iff]
  have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
  have hsq : (x % 2) * (x % 2) % 2 = 1 := by rw [← Nat.mul_mod, ← sq]; exact h
  interval_cases (x % 2)
  · norm_num at hsq
  · rfl

private lemma sq_mod8_of_odd {x : ℕ} (h : Odd x) : x ^ 2 % 8 = 1 := by
  rw [Nat.odd_iff] at h
  have hlt : x % 8 < 8 := Nat.mod_lt x (by omega)
  have h1 : x ^ 2 % 8 = (x % 8) * (x % 8) % 8 := by rw [sq, Nat.mul_mod]
  rw [h1]
  interval_cases h8 : x % 8
  · omega
  · norm_num
  · omega
  · norm_num
  · omega
  · norm_num
  · omega
  · norm_num

private lemma sq_mod3_of_sum_mod3 {x y : ℕ} (h : (x ^ 2 + 3 * y ^ 2) % 3 = 1) : x ^ 2 % 3 = 1 := by
  have hlt : x % 3 < 3 := Nat.mod_lt x (by omega)
  have h1 : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Nat.mul_mod]
  have h2 : x ^ 2 % 3 = 1 := by omega
  exact h2

private lemma mul_coeff_eq_mod120_card (f g : PowerSeries (ZMod 2)) (c1 c2 n : ℕ)
    (hc1_odd : c1 % 2 = 1) (hc2_odd : c2 % 2 = 1) (hc2_div3 : 3 ∣ c2)
    (hf : ∀ a, f.coeff a = if ∃ x : ℕ, x ^ 2 = 120 * a + c1 then 1 else 0)
    (hg : ∀ b, g.coeff b = if ∃ y : ℕ, 3 * y ^ 2 = 120 * b + c2 then 1 else 0)
    (P : ℕ × ℕ → Prop)
    (hP_fwd : ∀ x y a b, x ^ 2 = 120 * a + c1 → 3 * y ^ 2 = 120 * b + c2 → P (x, y))
    (hP_bwd : ∀ x y, Odd x → Odd y → x ^ 2 + 3 * y ^ 2 = 120 * n + (c1 + c2) → P (x, y) →
      c1 ≤ x ^ 2 ∧ x ^ 2 % 120 = c1 ∧ c2 ≤ 3 * y ^ 2 ∧ (3 * y ^ 2) % 120 = c2) :
    let N := 120 * n + (c1 + c2)
    let S := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
      fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = N
    (f * g).coeff n = ((S.filter P).card : ZMod 2) := by
  intro N S
  rw [PowerSeries.coeff_mul, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  rw [← Finset.sum_filter_of_ne (p := fun ab : ℕ × ℕ =>
    (∃ x : ℕ, x ^ 2 = 120 * ab.1 + c1) ∧ (∃ y : ℕ, 3 * y ^ 2 = 120 * ab.2 + c2))]
  · refine Finset.sum_nbij'
      (fun ab => (Nat.sqrt (120 * ab.1 + c1), Nat.sqrt ((120 * ab.2 + c2) / 3)))
      (fun p => ((p.1 ^ 2 - c1) / 120, (3 * p.2 ^ 2 - c2) / 120)) ?_ ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab
      obtain ⟨hsum, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hab
      have hsx : Nat.sqrt (120 * ab.1 + c1) = x := by rw [← hx, sq, Nat.sqrt_eq]
      have hsy : Nat.sqrt ((120 * ab.2 + c2) / 3) = y := by
        rw [← hy, Nat.mul_div_cancel_left _ (by omega), sq, Nat.sqrt_eq]
      have hxyN : x ^ 2 + 3 * y ^ 2 = N := by dsimp only [N]; omega
      rw [hsx, hsy]
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨by nlinarith, by nlinarith⟩,
        odd_of_sq_mod2 (by rw [hx]; omega), odd_of_sq_mod2 (by omega), hxyN⟩,
        hP_fwd x y ab.1 ab.2 hx hy⟩
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨_, hox, hoy, hsq⟩, hP⟩ := hp
      obtain ⟨hxge, hx120, hyge, hy120⟩ := hP_bwd p.1 p.2 hox hoy hsq hP
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨by omega, ⟨p.1, by omega⟩, ⟨p.2, by omega⟩⟩
    · intro ab hab
      simp only [Finset.mem_filter] at hab
      obtain ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hab
      have hsx : Nat.sqrt (120 * ab.1 + c1) = x := by rw [← hx, sq, Nat.sqrt_eq]
      have hsy : Nat.sqrt ((120 * ab.2 + c2) / 3) = y := by
        rw [← hy, Nat.mul_div_cancel_left _ (by omega), sq, Nat.sqrt_eq]
      rw [hsx, hsy]
      ext
      · dsimp only; rw [hx]; omega
      · dsimp only; rw [hy]; omega
    · intro p hp
      simp only [S, Finset.mem_filter] at hp
      obtain ⟨⟨_, hox, hoy, hsq⟩, hP⟩ := hp
      obtain ⟨hxge, hx120, hyge, hy120⟩ := hP_bwd p.1 p.2 hox hoy hsq hP
      ext
      · dsimp only; rw [show 120 * ((p.1 ^ 2 - c1) / 120) + c1 = p.1 ^ 2 by omega, sq, Nat.sqrt_eq]
      · dsimp only
        rw [show (120 * ((3 * p.2 ^ 2 - c2) / 120) + c2) / 3 = p.2 ^ 2 by omega, sq, Nat.sqrt_eq]
    · intro ab hab
      simp only [Finset.mem_filter] at hab
      rw [hf, hg, if_pos hab.2.1, if_pos hab.2.2, mul_one]
  · intro ab _ hne
    rw [hf, hg] at hne
    by_contra hnot
    by_cases h1 : ∃ x : ℕ, x ^ 2 = 120 * ab.1 + c1
    · have h2 : ¬ ∃ y : ℕ, 3 * y ^ 2 = 120 * ab.2 + c2 := fun h2 => hnot ⟨h1, h2⟩
      rw [if_neg h2, mul_zero] at hne; exact hne rfl
    · rw [if_neg h1, zero_mul] at hne; exact hne rfl

private lemma mod5_sq_add_3_eq_3 {x y : ℕ} (hnd5 : ¬ 5 ∣ x) (hsum : (x ^ 2 + 3 * y ^ 2) % 5 = 3) :
    x ^ 2 % 5 = 1 ∧ y ^ 2 % 5 = 4 := by
  have hxlt := Nat.mod_lt x (by omega : 0 < 5)
  have hylt := Nat.mod_lt y (by omega : 0 < 5)
  have hx' : x ^ 2 % 5 = (x % 5) * (x % 5) % 5 := by rw [sq, Nat.mul_mod]
  have hy' : y ^ 2 % 5 = (y % 5) * (y % 5) % 5 := by rw [sq, Nat.mul_mod]
  have h5ne : x % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
  have hsum5 : (x ^ 2 % 5 + 3 * (y ^ 2 % 5)) % 5 = 3 := by omega
  rw [hx', hy'] at hsum5 ⊢
  interval_cases hx5 : x % 5
  · exact absurd rfl h5ne
  all_goals (interval_cases hy5 : y % 5 <;> (try norm_num at hsum5) <;> norm_num)

private lemma mod5_sq_add_3_eq_2 {x y : ℕ} (hnd5 : ¬ 5 ∣ x) (hsum : (x ^ 2 + 3 * y ^ 2) % 5 = 2) :
    x ^ 2 % 5 = 4 ∧ y ^ 2 % 5 = 1 := by
  have hxlt := Nat.mod_lt x (by omega : 0 < 5)
  have hylt := Nat.mod_lt y (by omega : 0 < 5)
  have hx' : x ^ 2 % 5 = (x % 5) * (x % 5) % 5 := by rw [sq, Nat.mul_mod]
  have hy' : y ^ 2 % 5 = (y % 5) * (y % 5) % 5 := by rw [sq, Nat.mul_mod]
  have h5ne : x % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
  have hsum5 : (x ^ 2 % 5 + 3 * (y ^ 2 % 5)) % 5 = 2 := by omega
  rw [hx', hy'] at hsum5 ⊢
  interval_cases hx5 : x % 5
  · exact absurd rfl h5ne
  all_goals (interval_cases hy5 : y % 5 <;> (try norm_num at hsum5) <;> norm_num)

lemma A0_mul_H_eq : A0 * H_PS = Vp 5 eulerPS * G_PS := by
  apply PowerSeries.ext; intro n
  set N := 120 * n + 28
  set S := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = N
  have hS0 : (S.card : ZMod 2) = 0 := phi3_mod120_card_zero n 28 (Or.inl rfl)
  have hSsplit : S.card = (S.filter fun p => 5 ∣ p.1).card + (S.filter fun p => ¬ 5 ∣ p.1).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => 5 ∣ p.1)).symm
  have hLHS : (A0 * H_PS).coeff n = ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2) := by
    have hm := mul_coeff_eq_mod120_card A0 H_PS 1 27 n rfl rfl ⟨9, rfl⟩
      A0_coeff_sq H_PS_coeff_sq (fun p => ¬ 5 ∣ p.1)
      (fun x y a b hx _ ⟨k, hk⟩ => by
        dsimp only at hk
        have h5 : 5 ∣ x ^ 2 := ⟨5 * k ^ 2, by rw [hk]; ring⟩
        rw [hx] at h5; omega)
      (fun x y hox hoy hsq hnd5 => by
        have hx8 := sq_mod8_of_odd hox
        have hy8 := sq_mod8_of_odd hoy
        have hx3 := sq_mod3_of_sum_mod3 (y := y) (by rw [hsq]; omega)
        have hx5 := mod5_sq_add_3_eq_3 hnd5 (by rw [hsq]; omega)
        rw [Nat.odd_iff] at hox hoy
        have hx1 : 1 ≤ x := by omega
        have hyge : 27 ≤ 3 * y ^ 2 := by
          have hyne1 : y ≠ 1 := by intro h; have := hx5.2; rw [h] at this; norm_num at this
          have hy3 : 3 ≤ y := by omega
          nlinarith
        exact ⟨by nlinarith, by omega, hyge, by omega⟩)
    rw [hm]; congr 2; ext p; simp [S, N]
  have hRHS : (Vp 5 eulerPS * G_PS).coeff n = ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) := by
    have hm := mul_coeff_eq_mod120_card (Vp 5 eulerPS) G_PS 25 3 n rfl rfl ⟨1, rfl⟩
      Vp5_eulerPS_coeff_sq G_PS_coeff_sq (fun p => 5 ∣ p.1)
      (fun x y a b hx _ => Nat.prime_five.dvd_of_dvd_pow ⟨24 * a + 5, by rw [hx]; omega⟩)
      (fun x y hox hoy hsq hd5 => by
        have hx8 := sq_mod8_of_odd hox
        have hy8 := sq_mod8_of_odd hoy
        have hx3 := sq_mod3_of_sum_mod3 (y := y) (by rw [hsq]; omega)
        obtain ⟨k, hk⟩ := hd5
        dsimp only at hk
        have hx5 : x ^ 2 % 5 = 0 := by
          rw [hk]
          have h5k : (5 * k) ^ 2 = 5 * (5 * k ^ 2) := by ring
          rw [h5k]; omega
        have hy5 : y ^ 2 % 5 = 1 := by
          have hylt := Nat.mod_lt y (by omega : 0 < 5)
          have hy' : y ^ 2 % 5 = (y % 5) * (y % 5) % 5 := by rw [sq, Nat.mul_mod]
          have hsum5 : (3 * (y ^ 2 % 5)) % 5 = 3 := by
            have h0 : (x ^ 2 + 3 * y ^ 2) % 5 = 3 := by rw [hsq]; omega
            omega
          rw [hy'] at hsum5 ⊢
          interval_cases hy5 : y % 5 <;> (try norm_num at hsum5) <;> norm_num
        rw [Nat.odd_iff] at hox hoy
        have hk1 : 1 ≤ k := by omega
        have hy1 : 1 ≤ y := by omega
        exact ⟨by rw [hk]; nlinarith, by omega, by nlinarith, by omega⟩)
    rw [hm]; congr 2; ext p; simp [S, N]
  rw [hLHS, hRHS]
  have hsum : ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) +
      ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2) = 0 := by
    rw [← Nat.cast_add, ← hSsplit]; exact hS0
  calc ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2)
      = ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) +
          (((S.filter fun p => 5 ∣ p.1).card : ZMod 2) +
            ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2)) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    _ = ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) := by rw [hsum, add_zero]

lemma A2_mul_G_eq : A2 * G_PS = Vp 5 eulerPS * H_PS := by
  apply PowerSeries.ext; intro n
  set N := 120 * n + 52
  set S := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = N
  have hS0 : (S.card : ZMod 2) = 0 := phi3_mod120_card_zero n 52 (Or.inr rfl)
  have hSsplit : S.card = (S.filter fun p => 5 ∣ p.1).card + (S.filter fun p => ¬ 5 ∣ p.1).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => 5 ∣ p.1)).symm
  have hLHS : (A2 * G_PS).coeff n = ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2) := by
    have hm := mul_coeff_eq_mod120_card A2 G_PS 49 3 n rfl rfl ⟨1, rfl⟩
      A2_coeff_sq G_PS_coeff_sq (fun p => ¬ 5 ∣ p.1)
      (fun x y a b hx _ ⟨k, hk⟩ => by
        dsimp only at hk
        have h5 : 5 ∣ x ^ 2 := ⟨5 * k ^ 2, by rw [hk]; ring⟩
        rw [hx] at h5; omega)
      (fun x y hox hoy hsq hnd5 => by
        have hx8 := sq_mod8_of_odd hox
        have hy8 := sq_mod8_of_odd hoy
        have hx3 := sq_mod3_of_sum_mod3 (y := y) (by rw [hsq]; omega)
        have hx5 := mod5_sq_add_3_eq_2 hnd5 (by rw [hsq]; omega)
        rw [Nat.odd_iff] at hox hoy
        have hy1 : 1 ≤ y := by omega
        have hxge : 49 ≤ x ^ 2 := by
          have hne1 : x ≠ 1 := by intro h; have := hx5.1; rw [h] at this; norm_num at this
          have hne3 : x ≠ 3 := by intro h; rw [h] at hx3; norm_num at hx3
          have hne5 : x ≠ 5 := by intro h; have := hx5.1; rw [h] at this; norm_num at this
          have hx7 : 7 ≤ x := by omega
          nlinarith
        exact ⟨hxge, by omega, by nlinarith, by omega⟩)
    rw [hm]; congr 2; ext p; simp [S, N]
  have hRHS : (Vp 5 eulerPS * H_PS).coeff n = ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) := by
    have hm := mul_coeff_eq_mod120_card (Vp 5 eulerPS) H_PS 25 27 n rfl rfl ⟨9, rfl⟩
      Vp5_eulerPS_coeff_sq H_PS_coeff_sq (fun p => 5 ∣ p.1)
      (fun x y a b hx _ => Nat.prime_five.dvd_of_dvd_pow ⟨24 * a + 5, by rw [hx]; omega⟩)
      (fun x y hox hoy hsq hd5 => by
        have hx8 := sq_mod8_of_odd hox
        have hy8 := sq_mod8_of_odd hoy
        have hx3 := sq_mod3_of_sum_mod3 (y := y) (by rw [hsq]; omega)
        obtain ⟨k, hk⟩ := hd5
        dsimp only at hk
        have hx5 : x ^ 2 % 5 = 0 := by
          rw [hk]
          have h5k : (5 * k) ^ 2 = 5 * (5 * k ^ 2) := by ring
          rw [h5k]; omega
        have hy5 : y ^ 2 % 5 = 4 := by
          have hylt := Nat.mod_lt y (by omega : 0 < 5)
          have hy' : y ^ 2 % 5 = (y % 5) * (y % 5) % 5 := by rw [sq, Nat.mul_mod]
          have hsum5 : (3 * (y ^ 2 % 5)) % 5 = 2 := by
            have h0 : (x ^ 2 + 3 * y ^ 2) % 5 = 2 := by rw [hsq]; omega
            omega
          rw [hy'] at hsum5 ⊢
          interval_cases hy5 : y % 5 <;> (try norm_num at hsum5) <;> norm_num
        rw [Nat.odd_iff] at hox hoy
        have hk1 : 1 ≤ k := by omega
        have hyge : 27 ≤ 3 * y ^ 2 := by
          have hyne1 : y ≠ 1 := by intro h; rw [h] at hy5; norm_num at hy5
          have hy3 : 3 ≤ y := by omega
          nlinarith
        exact ⟨by rw [hk]; nlinarith, by omega, hyge, by omega⟩)
    rw [hm]; congr 2; ext p; simp [S, N]
  rw [hLHS, hRHS]
  have hsum : ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) +
      ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2) = 0 := by
    rw [← Nat.cast_add, ← hSsplit]; exact hS0
  calc ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2)
      = ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) +
          (((S.filter fun p => 5 ∣ p.1).card : ZMod 2) +
            ((S.filter fun p => ¬ 5 ∣ p.1).card : ZMod 2)) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    _ = ((S.filter fun p => 5 ∣ p.1).card : ZMod 2) := by rw [hsum, add_zero]

lemma A0_mul_A2_eq : A0 * A2 = (Vp 5 eulerPS) ^ 2 := by
  have hGH0 : PowerSeries.coeff 0 (G_PS * H_PS) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [coeff_G_PS, coeff_H_PS, if_pos ⟨0, by norm_num⟩, if_pos ⟨0, by norm_num⟩, one_mul]
  apply ps_mul_left_cancel_of_coeff_zero_eq_one hGH0
  calc (G_PS * H_PS) * (A0 * A2) = (A0 * H_PS) * (A2 * G_PS) := by ring
    _ = (Vp 5 eulerPS * G_PS) * (Vp 5 eulerPS * H_PS) := by rw [A0_mul_H_eq, A2_mul_G_eq]
    _ = (G_PS * H_PS) * (Vp 5 eulerPS) ^ 2 := by ring

/- #### Part 4c: Cube of 5-dissection (`A0 ^ 5 + X ^ 2 * A2 ^ 5 = eulerPS`) -/

lemma triPS_coeff_5n (n : ℕ) : triPS.coeff (5 * n) = G_PS.coeff n := by
  rw [coeff_triPS, G_PS_coeff_sq]
  have hiff : (∃ m : ℕ, m * (m + 1) / 2 = 5 * n) ↔ (∃ y : ℕ, 3 * y ^ 2 = 120 * n + 3) := by
    constructor
    · rintro ⟨m, hm⟩
      have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      refine ⟨2 * m + 1, by nlinarith⟩
    · rintro ⟨y, hy⟩
      have hyodd : Odd y := odd_of_sq_mod2 (by omega)
      obtain ⟨m, rfl⟩ := hyodd
      refine ⟨m, ?_⟩
      have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      nlinarith
  simp only [hiff]

lemma triPS_coeff_5n_add_1 (n : ℕ) : triPS.coeff (5 * n + 1) = H_PS.coeff n := by
  rw [coeff_triPS, H_PS_coeff_sq]
  have hiff : (∃ m : ℕ, m * (m + 1) / 2 = 5 * n + 1) ↔ (∃ y : ℕ, 3 * y ^ 2 = 120 * n + 27) := by
    constructor
    · rintro ⟨m, hm⟩
      have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      refine ⟨2 * m + 1, by nlinarith⟩
    · rintro ⟨y, hy⟩
      have hyodd : Odd y := odd_of_sq_mod2 (by omega)
      obtain ⟨m, rfl⟩ := hyodd
      refine ⟨m, ?_⟩
      have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      nlinarith
  simp only [hiff]

lemma G_H_from_cube :
    G_PS = A0 ^ 3 + PowerSeries.X * Vp 5 eulerPS * A2 ^ 2 ∧
    H_PS = A0 ^ 2 * Vp 5 eulerPS + PowerSeries.X * A2 ^ 3 := by
  have hcube3 : ∀ u v w : PowerSeries (ZMod 2),
      (u + v + w) ^ 3 = (u ^ 3 + v * w ^ 2) + (u ^ 2 * v + w ^ 3) +
        (u * v ^ 2 + u ^ 2 * w) + v ^ 3 + (u * w ^ 2 + v ^ 2 * w) := by
    intro u v w
    have h2 : ∀ x : PowerSeries (ZMod 2), 2 * x = 0 := fun x => by
      rw [two_mul]; exact charTwo_add_self x
    have h6 : 6 * (u * v * w) = 0 := by
      rw [show (6 : PowerSeries (ZMod 2)) * (u * v * w) = 2 * (3 * (u * v * w)) by ring]
      exact h2 _
    have h3 : ∀ x : PowerSeries (ZMod 2), 3 * x = x := fun x => by
      calc 3 * x = 2 * x + x := by ring
        _ = x := by rw [h2, zero_add]
    calc (u + v + w) ^ 3
        = u ^ 3 + v ^ 3 + w ^ 3 + 3 * (u ^ 2 * v) + 3 * (u * v ^ 2) +
          3 * (u ^ 2 * w) + 3 * (u * w ^ 2) + 3 * (v ^ 2 * w) + 3 * (v * w ^ 2) +
          6 * (u * v * w) := by ring
      _ = u ^ 3 + v ^ 3 + w ^ 3 + u ^ 2 * v + u * v ^ 2 + u ^ 2 * w +
          u * w ^ 2 + v ^ 2 * w + v * w ^ 2 + 0 := by simp only [h3, h6]
      _ = _ := by ring
  set u := Vp 5 A0
  set v := PowerSeries.X * Vp 5 (Vp 5 eulerPS)
  set w := PowerSeries.X ^ 2 * Vp 5 A2
  have hdis : eulerPS = u + v + w := by
    rw [eulerPS_five_dissect]; dsimp only [u, v, w]
    rw [Vp_Vp 5 5 (by omega) (by omega)]
  have htri : triPS =
      Vp 5 (A0 ^ 3 + PowerSeries.X * Vp 5 eulerPS * A2 ^ 2) +
      PowerSeries.X * Vp 5 (A0 ^ 2 * Vp 5 eulerPS + PowerSeries.X * A2 ^ 3) +
      PowerSeries.X ^ 2 * Vp 5 (A0 * (Vp 5 eulerPS) ^ 2 + A0 ^ 2 * A2) +
      PowerSeries.X ^ 3 * Vp 5 ((Vp 5 eulerPS) ^ 3) +
      PowerSeries.X ^ 4 * Vp 5 (A0 * A2 ^ 2 + (Vp 5 eulerPS) ^ 2 * A2) := by
    conv_lhs => rw [← eulerPS_cube_eq_triPS, hdis, hcube3 u v w]
    dsimp only [u, v, w]
    simp only [Vp_add, Vp_mul 5 (by omega), Vp_pow 5 (by omega), Vp_X 5 (by omega)]
    ring
  have hcoeff_Xpow_Vp : ∀ (k m : ℕ) (f : PowerSeries (ZMod 2)),
      (PowerSeries.X ^ k * Vp 5 f).coeff m =
        if k ≤ m ∧ 5 ∣ (m - k) then f.coeff ((m - k) / 5) else 0 := by
    intro k m f
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · rw [coeff_Vp, if_pos h2.2]
    · rw [coeff_Vp, if_neg (fun hd => h2 ⟨h1, hd⟩)]
    · exfalso; exact h1 h2.1
    · rfl
  constructor
  · apply PowerSeries.ext; intro n
    rw [← triPS_coeff_5n n, htri]
    simp only [map_add]
    have h0 : (Vp 5 (A0 ^ 3 + PowerSeries.X * Vp 5 eulerPS * A2 ^ 2)).coeff (5 * n) =
        (A0 ^ 3 + PowerSeries.X * Vp 5 eulerPS * A2 ^ 2).coeff n := by
      rw [coeff_Vp, if_pos (dvd_mul_right 5 n), Nat.mul_div_cancel_left n (by omega)]
    have h1 : (PowerSeries.X * Vp 5 (A0 ^ 2 * Vp 5 eulerPS + PowerSeries.X * A2 ^ 3)).coeff (5 * n) = 0 := by
      rw [← pow_one (PowerSeries.X : PowerSeries (ZMod 2)), hcoeff_Xpow_Vp, if_neg]; omega
    have h2 : (PowerSeries.X ^ 2 * Vp 5 (A0 * (Vp 5 eulerPS) ^ 2 + A0 ^ 2 * A2)).coeff (5 * n) = 0 := by
      rw [hcoeff_Xpow_Vp, if_neg]; omega
    have h3 : (PowerSeries.X ^ 3 * Vp 5 ((Vp 5 eulerPS) ^ 3)).coeff (5 * n) = 0 := by
      rw [hcoeff_Xpow_Vp, if_neg]; omega
    have h4 : (PowerSeries.X ^ 4 * Vp 5 (A0 * A2 ^ 2 + (Vp 5 eulerPS) ^ 2 * A2)).coeff (5 * n) = 0 := by
      rw [hcoeff_Xpow_Vp, if_neg]; omega
    rw [h0, h1, h2, h3, h4]; simp
  · apply PowerSeries.ext; intro n
    rw [← triPS_coeff_5n_add_1 n, htri]
    simp only [map_add]
    have h0 : (Vp 5 (A0 ^ 3 + PowerSeries.X * Vp 5 eulerPS * A2 ^ 2)).coeff (5 * n + 1) = 0 := by
      rw [coeff_Vp, if_neg]; omega
    have h1 : (PowerSeries.X * Vp 5 (A0 ^ 2 * Vp 5 eulerPS + PowerSeries.X * A2 ^ 3)).coeff (5 * n + 1) =
        (A0 ^ 2 * Vp 5 eulerPS + PowerSeries.X * A2 ^ 3).coeff n := by
      rw [PowerSeries.coeff_succ_X_mul, coeff_Vp, if_pos (dvd_mul_right 5 n),
        Nat.mul_div_cancel_left n (by omega)]
    have h2 : (PowerSeries.X ^ 2 * Vp 5 (A0 * (Vp 5 eulerPS) ^ 2 + A0 ^ 2 * A2)).coeff (5 * n + 1) = 0 := by
      rw [hcoeff_Xpow_Vp, if_neg]; omega
    have h3 : (PowerSeries.X ^ 3 * Vp 5 ((Vp 5 eulerPS) ^ 3)).coeff (5 * n + 1) = 0 := by
      rw [hcoeff_Xpow_Vp, if_neg]; omega
    have h4 : (PowerSeries.X ^ 4 * Vp 5 (A0 * A2 ^ 2 + (Vp 5 eulerPS) ^ 2 * A2)).coeff (5 * n + 1) = 0 := by
      rw [hcoeff_Xpow_Vp, if_neg]; omega
    rw [h0, h1, h2, h3, h4]; simp

lemma A0_pow5_add_X2_A2_pow5 : A0 ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5 = eulerPS := by
  have hVp0 : PowerSeries.coeff 0 (Vp 5 eulerPS) = 1 := by
    rw [coeff_Vp, if_pos (dvd_zero 5), Nat.zero_div, coeff_eulerPS, if_pos ⟨0, by norm_num⟩]
  apply ps_mul_left_cancel_of_coeff_zero_eq_one hVp0
  obtain ⟨hG, hH⟩ := G_H_from_cube
  have hcancel : PowerSeries.X * A0 ^ 3 * A2 ^ 3 +
      PowerSeries.X * (Vp 5 eulerPS) ^ 2 * A0 ^ 2 * A2 ^ 2 = 0 := by
    have heq : PowerSeries.X * A0 ^ 3 * A2 ^ 3 =
        PowerSeries.X * (Vp 5 eulerPS) ^ 2 * A0 ^ 2 * A2 ^ 2 := by
      calc PowerSeries.X * A0 ^ 3 * A2 ^ 3
          = PowerSeries.X * (A0 * A2) * A0 ^ 2 * A2 ^ 2 := by ring
        _ = PowerSeries.X * (Vp 5 eulerPS) ^ 2 * A0 ^ 2 * A2 ^ 2 := by rw [A0_mul_A2_eq]
    rw [heq]; exact charTwo_add_self _
  calc Vp 5 eulerPS * (A0 ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5)
      = Vp 5 eulerPS * (A0 ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5) +
          (PowerSeries.X * A0 ^ 3 * A2 ^ 3 + PowerSeries.X * (Vp 5 eulerPS) ^ 2 * A0 ^ 2 * A2 ^ 2) := by
        rw [hcancel, add_zero]
    _ = (A0 ^ 3 + PowerSeries.X * Vp 5 eulerPS * A2 ^ 2) *
        (A0 ^ 2 * Vp 5 eulerPS + PowerSeries.X * A2 ^ 3) := by ring
    _ = G_PS * H_PS := by rw [← hG, ← hH]
    _ = eulerPS * Vp 5 eulerPS := G_mul_H_eq
    _ = Vp 5 eulerPS * eulerPS := by ring

/- #### Part 4d: `F16` circulant identity and `eulerPS ^ 6 = eulerPS * Vp 5 eulerPS + X * (Vp 5 eulerPS) ^ 6` -/

private noncomputable def p5 : Polynomial (ZMod 2) :=
  1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4

private abbrev F16 := AdjoinRoot p5

private noncomputable def omega5 : F16 := AdjoinRoot.root p5

private lemma omega5_sum :
    1 + omega5 + omega5 ^ 2 + omega5 ^ 3 + omega5 ^ 4 = 0 := by
  have h := AdjoinRoot.eval₂_root p5
  unfold p5 at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X,
    Polynomial.eval₂_pow] at h
  exact h

private lemma omega5_pow5 : omega5 ^ 5 = 1 := by
  have h := omega5_sum
  have h0 : omega5 ^ 5 - 1 = (omega5 - 1) * (1 + omega5 + omega5 ^ 2 + omega5 ^ 3 + omega5 ^ 4) := by ring
  rw [h, mul_zero] at h0
  exact sub_eq_zero.mp h0

private lemma omega5_pow_mod5 (k : ℕ) : omega5 ^ k = omega5 ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5]
  rw [pow_add, pow_mul, omega5_pow5, one_pow, one_mul]

private lemma f16_two_eq_zero : (2 : F16) = 0 := by
  have h : AdjoinRoot.of p5 (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  rwa [map_ofNat] at h

private lemma embF16_injective : Function.Injective (AdjoinRoot.of p5) := by
  have hp5_deg : 4 ≤ p5.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    have h4 : p5.coeff 4 = 1 := by
      unfold p5
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      norm_num
    rw [h4]; exact one_ne_zero
  have h01 : (0 : F16) ≠ 1 := by
    intro h
    have h10 : AdjoinRoot.mk p5 (1 : Polynomial (ZMod 2)) = 0 := by
      rw [map_one]; exact h.symm
    have hdvd : p5 ∣ (1 : Polynomial (ZMod 2)) := (AdjoinRoot.mk_eq_zero).mp h10
    have hdeg0 : p5.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
    omega
  intro a b hab
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · left; rfl
    · right; rfl
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b
    · left; rfl
    · right; rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · rw [map_zero, map_one] at hab; exact absurd hab h01
  · rw [map_one, map_zero] at hab; exact absurd hab.symm h01
  · rfl

private lemma f16_prod_one_add_base (Y : Polynomial F16) :
    ∏ j : Fin 5, (1 + Polynomial.C (omega5 ^ j.val) * Y) = 1 + Y ^ 5 := by
  rw [Fin.prod_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, map_one, one_mul]
  set w : Polynomial F16 := Polynomial.C omega5
  have hw_pow : ∀ k : ℕ, Polynomial.C (omega5 ^ k) = w ^ k := fun k => map_pow Polynomial.C omega5 k
  simp only [hw_pow]
  have hw5 : w ^ 5 = 1 := by rw [← map_pow, omega5_pow5, map_one]
  have hwsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
    rw [show (1 : Polynomial F16) = Polynomial.C 1 by simp, ← map_pow, ← map_pow, ← map_pow,
      ← map_add, ← map_add, ← map_add, ← map_add, omega5_sum, map_zero]
  set u := w + w ^ 4
  set v := w ^ 2 + w ^ 3
  have huv_add : u + v = -1 := by
    dsimp only [u, v]; linear_combination hwsum
  have huv_mul : u * v = -1 := by
    dsimp only [u, v]
    have hw6 : w ^ 6 = w := by calc w ^ 6 = w ^ 5 * w := by ring
      _ = w := by rw [hw5, one_mul]
    have hw7 : w ^ 7 = w ^ 2 := by calc w ^ 7 = w ^ 5 * w ^ 2 := by ring
      _ = w ^ 2 := by rw [hw5, one_mul]
    calc (w + w ^ 4) * (w ^ 2 + w ^ 3) = w ^ 3 + w ^ 4 + w ^ 6 + w ^ 7 := by ring
      _ = w + w ^ 2 + w ^ 3 + w ^ 4 := by rw [hw6, hw7]; ring
      _ = -1 := by linear_combination hwsum
  have h14 : (1 + w * Y) * (1 + w ^ 4 * Y) = 1 + u * Y + Y ^ 2 := by
    calc (1 + w * Y) * (1 + w ^ 4 * Y) = 1 + (w + w ^ 4) * Y + w ^ 5 * Y ^ 2 := by ring
      _ = 1 + u * Y + Y ^ 2 := by rw [hw5, one_mul]
  have h23 : (1 + w ^ 2 * Y) * (1 + w ^ 3 * Y) = 1 + v * Y + Y ^ 2 := by
    calc (1 + w ^ 2 * Y) * (1 + w ^ 3 * Y) = 1 + (w ^ 2 + w ^ 3) * Y + w ^ 5 * Y ^ 2 := by ring
      _ = 1 + v * Y + Y ^ 2 := by rw [hw5, one_mul]
  calc (1 + Y) * (1 + w * Y) * (1 + w ^ 2 * Y) * (1 + w ^ 3 * Y) * (1 + w ^ 4 * Y)
      = (1 + Y) * ((1 + w * Y) * (1 + w ^ 4 * Y)) * ((1 + w ^ 2 * Y) * (1 + w ^ 3 * Y)) := by ring
    _ = (1 + Y) * (1 + u * Y + Y ^ 2) * (1 + v * Y + Y ^ 2) := by rw [h14, h23]
    _ = (1 + Y) * (1 + (u + v) * Y + (2 + u * v) * Y ^ 2 + (u + v) * Y ^ 3 + Y ^ 4) := by ring
    _ = (1 + Y) * (1 + (-1) * Y + (2 + (-1)) * Y ^ 2 + (-1) * Y ^ 3 + Y ^ 4) := by
        rw [huv_add, huv_mul]
    _ = 1 + Y ^ 5 := by ring

private lemma f16_prod_one_add (m : ℕ) (hm : ¬ 5 ∣ m) (Y : Polynomial F16) :
    ∏ j : Fin 5, (1 + Polynomial.C (omega5 ^ (j.val * m)) * Y) = 1 + Y ^ 5 := by
  have hbase := f16_prod_one_add_base Y
  rw [Fin.prod_univ_five] at hbase ⊢
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hbase ⊢
  have hlt : m % 5 < 5 := Nat.mod_lt m (by omega)
  have hne0 : m % 5 ≠ 0 := fun h0 => hm (Nat.dvd_of_mod_eq_zero h0)
  have hred : ∀ j : ℕ, omega5 ^ (j * m) = omega5 ^ ((j * (m % 5)) % 5) := fun j => by
    conv_lhs => rw [omega5_pow_mod5]
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod j (m % 5), Nat.mod_mod]
  simp_rw [hred]
  interval_cases hm5 : m % 5
  · exact absurd rfl hne0
  · rw [← hbase]; norm_num
  · rw [← hbase]; norm_num; ring
  · rw [← hbase]; norm_num; ring
  · rw [← hbase]; norm_num; ring

private lemma f16_circulant_prod (a b c : Polynomial F16) :
    ∏ j : Fin 5, (a + Polynomial.C (omega5 ^ j.val) * b +
      Polynomial.C (omega5 ^ (2 * j.val)) * c) =
      a ^ 5 + b ^ 5 + c ^ 5 + a * b ^ 3 * c + a ^ 2 * b * c ^ 2 := by
  rw [Fin.prod_univ_five]
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, hv3, hv4,
    mul_zero, mul_one, pow_zero, pow_one, map_one, one_mul]
  have h6 : omega5 ^ (2 * 3) = omega5 := by rw [omega5_pow_mod5]; norm_num
  have h8 : omega5 ^ (2 * 4) = omega5 ^ 3 := by rw [omega5_pow_mod5]
  rw [h6, h8, show 2 * 2 = 4 from rfl]
  set w : Polynomial F16 := Polynomial.C omega5
  have hw_pow : ∀ k : ℕ, Polynomial.C (omega5 ^ k) = w ^ k := fun k => map_pow Polynomial.C omega5 k
  simp only [hw_pow]
  have hw5 : w ^ 5 = 1 := by rw [← map_pow, omega5_pow5, map_one]
  have hw6 : w ^ 6 = w := by calc w ^ 6 = w ^ 5 * w := by ring
    _ = w := by rw [hw5, one_mul]
  have hw7 : w ^ 7 = w ^ 2 := by calc w ^ 7 = w ^ 5 * w ^ 2 := by ring
    _ = w ^ 2 := by rw [hw5, one_mul]
  have hwsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
    rw [show (1 : Polynomial F16) = Polynomial.C 1 by simp, ← map_pow, ← map_pow, ← map_pow,
      ← map_add, ← map_add, ← map_add, ← map_add, omega5_sum, map_zero]
  set u := w + w ^ 4
  set v := w ^ 2 + w ^ 3
  have huv_add : u + v = -1 := by dsimp only [u, v]; linear_combination hwsum
  have huv_mul : u * v = -1 := by
    dsimp only [u, v]
    calc (w + w ^ 4) * (w ^ 2 + w ^ 3) = w ^ 3 + w ^ 4 + w ^ 6 + w ^ 7 := by ring
      _ = w + w ^ 2 + w ^ 3 + w ^ 4 := by rw [hw6, hw7]; ring
      _ = -1 := by linear_combination hwsum
  have huv_sq : u ^ 2 + v ^ 2 = 3 := by
    calc u ^ 2 + v ^ 2 = (u + v) ^ 2 - 2 * (u * v) := by ring
      _ = (-1) ^ 2 - 2 * (-1) := by rw [huv_add, huv_mul]
      _ = 3 := by ring
  set A := a ^ 2 + b ^ 2 + c ^ 2
  set B := a * b + b * c
  set C := a * c
  have h14 : (a + w * b + w ^ 2 * c) * (a + w ^ 4 * b + w ^ 3 * c) = A + u * B + v * C := by
    calc (a + w * b + w ^ 2 * c) * (a + w ^ 4 * b + w ^ 3 * c)
        = a ^ 2 + w ^ 5 * b ^ 2 + w ^ 5 * c ^ 2 +
          (w + w ^ 4) * (a * b) + (w ^ 4 + w ^ 6) * (b * c) + (w ^ 2 + w ^ 3) * (a * c) := by ring
      _ = a ^ 2 + b ^ 2 + c ^ 2 + (w + w ^ 4) * (a * b + b * c) + (w ^ 2 + w ^ 3) * (a * c) := by
          rw [hw5, hw6]; ring
      _ = A + u * B + v * C := by rfl
  have h23 : (a + w ^ 2 * b + w ^ 4 * c) * (a + w ^ 3 * b + w * c) = A + v * B + u * C := by
    calc (a + w ^ 2 * b + w ^ 4 * c) * (a + w ^ 3 * b + w * c)
        = a ^ 2 + w ^ 5 * b ^ 2 + w ^ 5 * c ^ 2 +
          (w ^ 2 + w ^ 3) * (a * b) + (w ^ 3 + w ^ 7) * (b * c) + (w + w ^ 4) * (a * c) := by ring
      _ = a ^ 2 + b ^ 2 + c ^ 2 + (w ^ 2 + w ^ 3) * (a * b + b * c) + (w + w ^ 4) * (a * c) := by
          rw [hw5, hw7]; ring
      _ = A + v * B + u * C := by rfl
  have hprodZ : (a + b + c) * (a + w * b + w ^ 2 * c) * (a + w ^ 2 * b + w ^ 4 * c) *
      (a + w ^ 3 * b + w * c) * (a + w ^ 4 * b + w ^ 3 * c) =
      a ^ 5 + b ^ 5 + c ^ 5 - 5 * (a * b ^ 3 * c) + 5 * (a ^ 2 * b * c ^ 2) := by
    calc (a + b + c) * (a + w * b + w ^ 2 * c) * (a + w ^ 2 * b + w ^ 4 * c) *
          (a + w ^ 3 * b + w * c) * (a + w ^ 4 * b + w ^ 3 * c)
        = (a + b + c) * ((a + w * b + w ^ 2 * c) * (a + w ^ 4 * b + w ^ 3 * c)) *
          ((a + w ^ 2 * b + w ^ 4 * c) * (a + w ^ 3 * b + w * c)) := by ring
      _ = (a + b + c) * (A + u * B + v * C) * (A + v * B + u * C) := by rw [h14, h23]
      _ = (a + b + c) * (A ^ 2 + (u + v) * A * (B + C) + (u * v) * (B ^ 2 + C ^ 2) +
          (u ^ 2 + v ^ 2) * B * C) := by ring
      _ = (a + b + c) * (A ^ 2 + (-1) * A * (B + C) + (-1) * (B ^ 2 + C ^ 2) + 3 * B * C) := by
          rw [huv_add, huv_mul, huv_sq]
      _ = a ^ 5 + b ^ 5 + c ^ 5 - 5 * (a * b ^ 3 * c) + 5 * (a ^ 2 * b * c ^ 2) := by
          dsimp only [A, B, C]; ring
  have h2p : (2 : Polynomial F16) = 0 := by
    rw [← map_ofNat Polynomial.C 2, f16_two_eq_zero, map_zero]
  have h5p : (5 : Polynomial F16) = 1 := by
    calc (5 : Polynomial F16) = 2 * 2 + 1 := by ring
      _ = 1 := by rw [h2p]; ring
  have hneg1 : (-1 : Polynomial F16) = 1 := by
    calc (-1 : Polynomial F16) = -1 + 2 := by rw [h2p, add_zero]
      _ = 1 := by ring
  rw [hprodZ, h5p]
  calc a ^ 5 + b ^ 5 + c ^ 5 - 1 * (a * b ^ 3 * c) + 1 * (a ^ 2 * b * c ^ 2)
      = a ^ 5 + b ^ 5 + c ^ 5 + (-1) * (a * b ^ 3 * c) + a ^ 2 * b * c ^ 2 := by ring
    _ = a ^ 5 + b ^ 5 + c ^ 5 + a * b ^ 3 * c + a ^ 2 * b * c ^ 2 := by rw [hneg1]; ring

private noncomputable def Q_z2 (K : ℕ) : Polynomial (ZMod 2) :=
  ∏ m ∈ Finset.range K, (1 + Polynomial.X ^ (m + 1))

private lemma Q_z2_coeff (d K : ℕ) (hK : d ≤ K) :
    (Q_z2 K).coeff d = eulerPS.coeff d := by
  have hcoe : ∀ M : ℕ, ((Q_z2 M : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) =
      ∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1)) := by
    intro M
    unfold Q_z2
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.coe_mul, ih]
      congr 1
      have hsub : (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (M + 1)) =
          1 + PowerSeries.X ^ (M + 1) := by
        rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (charTwo_add_self _)]
      rw [hsub]; simp
  rw [← coeff_coe_poly_ps, hcoe K]
  exact eulerPS_eq_prod_coeff d K hK

private noncomputable def truncPS (f : PowerSeries (ZMod 2)) (K : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range K, Polynomial.C (f.coeff k) * Polynomial.X ^ k

private lemma truncPS_coeff (f : PowerSeries (ZMod 2)) (K m : ℕ) :
    (truncPS f K).coeff m = if m < K then f.coeff m else 0 := by
  unfold truncPS
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < K
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro b _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have := Finset.mem_range.mp hb; omega

private lemma poly_coeff_mul_eq_of_le {R : Type*} [Semiring R] {f f' g g' : Polynomial R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma poly_coeff_prod_eq_of_le {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f g : ι → Polynomial R) (d : ℕ)
    (h : ∀ i ∈ s, ∀ m ≤ d, (f i).coeff m = (g i).coeff m) :
    ∀ m ≤ d, (∏ i ∈ s, f i).coeff m = (∏ i ∈ s, g i).coeff m := by
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact poly_coeff_mul_eq_of_le
      (fun k hk => h a (Finset.mem_insert_self a s) k (by omega))
      (fun k hk => ih (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j hj) k (by omega))

private noncomputable def embPoly : Polynomial (ZMod 2) →+* Polynomial F16 :=
  Polynomial.mapRingHom (AdjoinRoot.of p5)

private lemma embPoly_coeff (f : Polynomial (ZMod 2)) (m : ℕ) :
    (embPoly f).coeff m = AdjoinRoot.of p5 (f.coeff m) := by
  simp [embPoly]

private lemma embPoly_X : embPoly Polynomial.X = Polynomial.X := by
  simp [embPoly]

private noncomputable def substW (j : Fin 5) : Polynomial F16 →+* Polynomial F16 :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (omega5 ^ j.val) * Polynomial.X)

private lemma substW_coeff (j : Fin 5) (f : Polynomial F16) (m : ℕ) :
    (substW j f).coeff m = omega5 ^ (j.val * m) * f.coeff m := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n := by
      simp [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow]
    simp only [substW, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma substW_expand5 (j : Fin 5) (g : Polynomial (ZMod 2)) :
    substW j (embPoly (Polynomial.expand (ZMod 2) 5 g)) =
      embPoly (Polynomial.expand (ZMod 2) 5 g) := by
  apply Polynomial.ext; intro m
  rw [substW_coeff, embPoly_coeff, Polynomial.coeff_expand (by omega : 0 < 5)]
  split_ifs with h5
  · obtain ⟨k, rfl⟩ := h5
    have h1 : omega5 ^ (j.val * (5 * k)) = 1 := by
      rw [show j.val * (5 * k) = 5 * (j.val * k) by ring, pow_mul, omega5_pow5, one_pow]
    rw [h1, one_mul]
  · simp

lemma eulerPS_pow6_eq :
    eulerPS ^ 6 = eulerPS * Vp 5 eulerPS + PowerSeries.X * (Vp 5 eulerPS) ^ 6 := by
  have hraw : eulerPS ^ 6 = Vp 5 eulerPS *
      (A0 ^ 5 + PowerSeries.X * (Vp 5 eulerPS) ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5 +
        PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2 +
        PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2) := by
    apply PowerSeries.ext; intro d
    set N := d + 1
    set A0t := truncPS A0 N
    set Et := truncPS (Vp 5 eulerPS) N
    set A2t := truncPS A2 N
    set R_poly : Polynomial (ZMod 2) :=
      Polynomial.expand (ZMod 2) 5 A0t +
      Polynomial.X * Polynomial.expand (ZMod 2) 5 Et +
      Polynomial.X ^ 2 * Polynomial.expand (ZMod 2) 5 A2t
    -- 1. Q_z2 (5*N) and R_poly agree on all m ≤ 5 * d
    have hQR : ∀ m ≤ 5 * d, (Q_z2 (5 * N)).coeff m = R_poly.coeff m := by
      intro m hm
      rw [Q_z2_coeff m (5 * N) (by omega), eulerPS_five_dissect]
      simp only [R_poly, map_add, Polynomial.coeff_add]
      have h0 : (Vp 5 A0).coeff m = (Polynomial.expand (ZMod 2) 5 A0t).coeff m := by
        rw [coeff_Vp, Polynomial.coeff_expand (by omega : 0 < 5)]
        split_ifs with h5
        · rw [truncPS_coeff, if_pos (by omega)]
        · rfl
      have h1 : (PowerSeries.X * Vp 25 eulerPS).coeff m =
          (Polynomial.X * Polynomial.expand (ZMod 2) 5 Et).coeff m := by
        rcases m with _ | m
        · simp
        · rw [PowerSeries.coeff_succ_X_mul, Polynomial.coeff_X_mul,
            ← Vp_Vp 5 5 (by omega) (by omega), coeff_Vp,
            Polynomial.coeff_expand (by omega : 0 < 5)]
          split_ifs with h5
          · rw [truncPS_coeff, if_pos (by omega)]
          · rfl
      have h2 : (PowerSeries.X ^ 2 * Vp 5 A2).coeff m =
          (Polynomial.X ^ 2 * Polynomial.expand (ZMod 2) 5 A2t).coeff m := by
        rcases m with _ | _ | m
        · simp [pow_two, mul_assoc]
        · simp [pow_two, mul_assoc]
        · rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
            pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
            coeff_Vp, Polynomial.coeff_expand (by omega : 0 < 5)]
          split_ifs with h5
          · rw [truncPS_coeff, if_pos (by omega)]
          · rfl
      rw [h0, h1, h2]
    -- 2. expand 5 (expand 5 (Q_z2 N)) and expand 5 Et agree on all m ≤ 5 * d
    have hVE : ∀ m ≤ 5 * d,
        (Polynomial.expand (ZMod 2) 5 (Polynomial.expand (ZMod 2) 5 (Q_z2 N))).coeff m =
        (Polynomial.expand (ZMod 2) 5 Et).coeff m := by
      intro m hm
      conv_lhs => rw [Polynomial.coeff_expand (by omega : 0 < 5)]
      conv_rhs => rw [Polynomial.coeff_expand (by omega : 0 < 5)]
      split_ifs with h5
      · rw [Polynomial.coeff_expand (by omega : 0 < 5), truncPS_coeff]
        rw [if_pos (by omega : m / 5 < N), coeff_Vp]
        split_ifs with h5'
        · exact Q_z2_coeff (m / 5 / 5) N (by omega)
        · rfl
      · rfl
    -- 3. Left product in Polynomial F16
    have hProdL : embPoly (Polynomial.expand (ZMod 2) 5 (Polynomial.expand (ZMod 2) 5 (Q_z2 N))) *
        ∏ j : Fin 5, substW j (embPoly (Q_z2 (5 * N))) =
        embPoly (Polynomial.expand (ZMod 2) 5 (Q_z2 (5 * N) * (Q_z2 N) ^ 5)) := by
      have hswap : ∏ j : Fin 5, substW j (embPoly (Q_z2 (5 * N))) =
          ∏ m ∈ Finset.range (5 * N),
            ∏ j : Fin 5, (1 + Polynomial.C (omega5 ^ (j.val * (m + 1))) *
              Polynomial.X ^ (m + 1)) := by
        unfold Q_z2
        simp only [map_prod]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun j _ => ?_
        have hX : substW j (embPoly Polynomial.X) =
            Polynomial.C (omega5 ^ j.val) * Polynomial.X := by
          simp [embPoly, substW]
        simp only [map_add, map_one, map_pow, hX]
        rw [mul_pow, ← pow_mul]
      rw [hswap]
      have hsplit_inner : ∀ m ∈ Finset.range (5 * N),
          (∏ j : Fin 5, (1 + Polynomial.C (omega5 ^ (j.val * (m + 1))) * Polynomial.X ^ (m + 1))) =
          if 5 ∣ (m + 1) then (1 + Polynomial.X ^ (m + 1)) ^ 5 else (1 + Polynomial.X ^ (5 * (m + 1))) := by
        intro m _
        by_cases h5 : 5 ∣ (m + 1)
        · rw [if_pos h5]
          have h1 : ∀ j : Fin 5, omega5 ^ (j.val * (m + 1)) = 1 := fun j => by
            obtain ⟨r, hr⟩ := h5
            rw [hr, show j.val * (5 * r) = 5 * (j.val * r) by ring, pow_mul, omega5_pow5, one_pow]
          simp only [h1, map_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · rw [if_neg h5, f16_prod_one_add (m + 1) h5 (Polynomial.X ^ (m + 1)), ← pow_mul, mul_comm]
      rw [Finset.prod_congr rfl hsplit_inner]
      -- Combine with expand 5 (expand 5 (Q_z2 N)) = ∏ r < N, (1 + X^(25*(r+1)))
      have hmerge : ∀ K : ℕ,
          (∏ r ∈ Finset.range K, (1 + (Polynomial.X : Polynomial F16) ^ (25 * (r + 1)))) *
          (∏ m ∈ Finset.range (5 * K),
            (if 5 ∣ (m + 1) then (1 + (Polynomial.X : Polynomial F16) ^ (m + 1)) ^ 5
             else (1 + Polynomial.X ^ (5 * (m + 1))))) =
          (∏ m ∈ Finset.range (5 * K), (1 + (Polynomial.X : Polynomial F16) ^ (5 * (m + 1)))) *
          (∏ r ∈ Finset.range K, (1 + (Polynomial.X : Polynomial F16) ^ (5 * (r + 1)))) ^ 5 := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_pow,
            show 5 * (K + 1) = 5 * K + 5 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_succ]
          have hd1 : ¬ 5 ∣ (5 * K + 1) := by omega
          have hd2 : ¬ 5 ∣ (5 * K + 1 + 1) := by omega
          have hd3 : ¬ 5 ∣ (5 * K + 2 + 1) := by omega
          have hd4 : ¬ 5 ∣ (5 * K + 3 + 1) := by omega
          have hd5 : 5 ∣ (5 * K + 4 + 1) := ⟨K + 1, by omega⟩
          rw [if_neg hd1, if_neg hd2, if_neg hd3, if_neg hd4, if_pos hd5]
          have h25 : 25 * (K + 1) = 5 * (5 * K + 4 + 1) := by ring
          have h5k : 5 * K + 4 + 1 = 5 * (K + 1) := by ring
          rw [h25, h5k]
          calc _ = ((∏ r ∈ Finset.range K, (1 + Polynomial.X ^ (25 * (r + 1)))) *
                    ∏ m ∈ Finset.range (5 * K),
                      (if 5 ∣ m + 1 then (1 + Polynomial.X ^ (m + 1)) ^ 5
                       else 1 + Polynomial.X ^ (5 * (m + 1)))) *
                    ((1 + Polynomial.X ^ (5 * (5 * K + 1))) *
                     (1 + Polynomial.X ^ (5 * (5 * K + 1 + 1))) *
                     (1 + Polynomial.X ^ (5 * (5 * K + 2 + 1))) *
                     (1 + Polynomial.X ^ (5 * (5 * K + 3 + 1))) *
                     (1 + Polynomial.X ^ (5 * (5 * (K + 1)))) *
                     (1 + Polynomial.X ^ (5 * (K + 1))) ^ 5) := by ring
            _ = _ := by rw [ih]; ring
      have hE1 : embPoly (Polynomial.expand (ZMod 2) 5 (Polynomial.expand (ZMod 2) 5 (Q_z2 N))) =
          ∏ r ∈ Finset.range N, (1 + (Polynomial.X : Polynomial F16) ^ (25 * (r + 1))) := by
        unfold Q_z2
        simp only [map_prod, map_add, map_one, map_pow, Polynomial.expand_X, embPoly_X, ← pow_mul]
        refine Finset.prod_congr rfl fun r _ => ?_
        congr 2; ring
      have hE2 : embPoly (Polynomial.expand (ZMod 2) 5 (Q_z2 (5 * N) * (Q_z2 N) ^ 5)) =
          (∏ m ∈ Finset.range (5 * N), (1 + (Polynomial.X : Polynomial F16) ^ (5 * (m + 1)))) *
          (∏ r ∈ Finset.range N, (1 + (Polynomial.X : Polynomial F16) ^ (5 * (r + 1)))) ^ 5 := by
        unfold Q_z2
        rw [map_mul, map_mul, map_pow, map_pow]
        congr 1
        · simp only [map_prod, map_add, map_one, map_pow, Polynomial.expand_X, embPoly_X, ← pow_mul]
        · congr 1
          simp only [map_prod, map_add, map_one, map_pow, Polynomial.expand_X, embPoly_X, ← pow_mul]
      rw [hE1, hE2]
      exact hmerge N
    -- 4. Right product in Polynomial F16 via circulant identity
    have hProdR : embPoly (Polynomial.expand (ZMod 2) 5 Et) *
        ∏ j : Fin 5, substW j (embPoly R_poly) =
        embPoly (Polynomial.expand (ZMod 2) 5 (Et *
          (A0t ^ 5 + Polynomial.X * Et ^ 5 + Polynomial.X ^ 2 * A2t ^ 5 +
            Polynomial.X * A0t * Et ^ 3 * A2t + Polynomial.X * A0t ^ 2 * Et * A2t ^ 2))) := by
      set a := embPoly (Polynomial.expand (ZMod 2) 5 A0t)
      set b := (Polynomial.X : Polynomial F16) * embPoly (Polynomial.expand (ZMod 2) 5 Et)
      set c := (Polynomial.X : Polynomial F16) ^ 2 * embPoly (Polynomial.expand (ZMod 2) 5 A2t)
      have hstep : ∀ j : Fin 5, substW j (embPoly R_poly) =
          a + Polynomial.C (omega5 ^ j.val) * b + Polynomial.C (omega5 ^ (2 * j.val)) * c := by
        intro j
        conv_lhs => simp only [R_poly, map_add, map_mul, map_pow, substW_expand5]
        have hX : substW j (embPoly Polynomial.X) =
            Polynomial.C (omega5 ^ j.val) * Polynomial.X := by
          simp [embPoly, substW]
        rw [hX, mul_pow, ← Polynomial.C_pow, ← pow_mul, show j.val * 2 = 2 * j.val by ring]
        dsimp only [a, b, c]; ring
      rw [Finset.prod_congr rfl (fun j _ => hstep j), f16_circulant_prod]
      dsimp only [a, b, c]
      simp only [map_mul, map_add, map_pow, Polynomial.expand_X, embPoly_X]
      ring
    -- 5. Compare LHS and RHS products at coeff (5 * d)
    have hcoeff_eq :
        (embPoly (Polynomial.expand (ZMod 2) 5 (Q_z2 (5 * N) * (Q_z2 N) ^ 5))).coeff (5 * d) =
        (embPoly (Polynomial.expand (ZMod 2) 5 (Et *
          (A0t ^ 5 + Polynomial.X * Et ^ 5 + Polynomial.X ^ 2 * A2t ^ 5 +
            Polynomial.X * A0t * Et ^ 3 * A2t + Polynomial.X * A0t ^ 2 * Et * A2t ^ 2)))).coeff (5 * d) := by
      rw [← hProdL, ← hProdR]
      refine poly_coeff_mul_eq_of_le (fun m hm => ?_) ?_
      · rw [embPoly_coeff, embPoly_coeff, hVE m hm]
      · refine poly_coeff_prod_eq_of_le Finset.univ _ _ (5 * d) (fun j _ m hm => ?_)
        rw [substW_coeff, substW_coeff, embPoly_coeff, embPoly_coeff, hQR m hm]
    rw [embPoly_coeff, embPoly_coeff,
      Polynomial.coeff_expand_mul' (by omega : 0 < 5),
      Polynomial.coeff_expand_mul' (by omega : 0 < 5)] at hcoeff_eq
    have hz2 := embF16_injective hcoeff_eq
    -- 6. Match polynomial coeffs at d back to PowerSeries (ZMod 2)
    have hpow_agree : ∀ (f : PowerSeries (ZMod 2)) (p : Polynomial (ZMod 2)) (k : ℕ),
        (∀ m ≤ d, p.coeff m = f.coeff m) → ∀ m ≤ d, (p ^ k).coeff m = (f ^ k).coeff m := by
      intro f p k hp
      induction k with
      | zero => intro m _; rw [pow_zero, pow_zero, Polynomial.coeff_one, PowerSeries.coeff_one]
      | succ k ih =>
        intro m hm
        rw [pow_succ, pow_succ, ← coeff_coe_poly_ps, Polynomial.coe_mul]
        exact coeff_mul_eq_of_le (fun j hj => by rw [coeff_coe_poly_ps]; exact ih j (by omega))
          (fun j hj => by rw [coeff_coe_poly_ps]; exact hp j (by omega))
    have hL : (Q_z2 (5 * N) * (Q_z2 N) ^ 5).coeff d = (eulerPS ^ 6).coeff d := by
      rw [show eulerPS ^ 6 = eulerPS * eulerPS ^ 5 by ring, ← coeff_coe_poly_ps, Polynomial.coe_mul]
      exact coeff_mul_eq_of_le
        (fun m hm => by rw [coeff_coe_poly_ps]; exact Q_z2_coeff m (5 * N) (by omega))
        (fun m hm => by
          rw [coeff_coe_poly_ps]
          exact hpow_agree eulerPS (Q_z2 N) 5 (fun j hj => Q_z2_coeff j N (by omega)) m hm)
    have htrunc : ∀ (f : PowerSeries (ZMod 2)), ∀ m ≤ d, (truncPS f N).coeff m = f.coeff m :=
      fun f m hm => by rw [truncPS_coeff, if_pos (by omega)]
    have hcoe_X : ((Polynomial.X : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) = PowerSeries.X := by simp
    have hmul_ps : ∀ {p q : Polynomial (ZMod 2)} {f g : PowerSeries (ZMod 2)},
        (∀ m ≤ d, p.coeff m = f.coeff m) → (∀ m ≤ d, q.coeff m = g.coeff m) →
        ∀ m ≤ d, (p * q).coeff m = (f * g).coeff m := fun hp hq m hm => by
      rw [← coeff_coe_poly_ps, Polynomial.coe_mul]
      exact coeff_mul_eq_of_le (fun j hj => by rw [coeff_coe_poly_ps]; exact hp j (by omega))
        (fun j hj => by rw [coeff_coe_poly_ps]; exact hq j (by omega))
    have hadd_ps : ∀ {p q : Polynomial (ZMod 2)} {f g : PowerSeries (ZMod 2)},
        (∀ m ≤ d, p.coeff m = f.coeff m) → (∀ m ≤ d, q.coeff m = g.coeff m) →
        ∀ m ≤ d, (p + q).coeff m = (f + g).coeff m := fun hp hq m hm => by
      rw [Polynomial.coeff_add, map_add, hp m hm, hq m hm]
    have hX_ag : ∀ m ≤ d, (Polynomial.X : Polynomial (ZMod 2)).coeff m =
        (PowerSeries.X : PowerSeries (ZMod 2)).coeff m := fun m _ => by
      rw [← coeff_coe_poly_ps, hcoe_X]
    have hR : (Et * (A0t ^ 5 + Polynomial.X * Et ^ 5 + Polynomial.X ^ 2 * A2t ^ 5 +
        Polynomial.X * A0t * Et ^ 3 * A2t + Polynomial.X * A0t ^ 2 * Et * A2t ^ 2)).coeff d =
        (Vp 5 eulerPS * (A0 ^ 5 + PowerSeries.X * (Vp 5 eulerPS) ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5 +
          PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2 +
          PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2)).coeff d := by
      have hA0 := htrunc A0
      have hE := htrunc (Vp 5 eulerPS)
      have hA2 := htrunc A2
      refine hmul_ps hE ?_ d (le_refl d)
      refine hadd_ps (hadd_ps (hadd_ps (hadd_ps ?_ ?_) ?_) ?_) ?_
      · exact hpow_agree A0 A0t 5 hA0
      · exact hmul_ps hX_ag (hpow_agree (Vp 5 eulerPS) Et 5 hE)
      · exact hmul_ps (hpow_agree PowerSeries.X Polynomial.X 2 hX_ag) (hpow_agree A2 A2t 5 hA2)
      · exact hmul_ps (hmul_ps (hmul_ps hX_ag hA0) (hpow_agree (Vp 5 eulerPS) Et 3 hE)) hA2
      · exact hmul_ps (hmul_ps (hmul_ps hX_ag (hpow_agree A0 A0t 2 hA0)) hE) (hpow_agree A2 A2t 2 hA2)
    rw [← hL, ← hR]; exact hz2
  have hcancel : PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2 +
      PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2 = 0 := by
    have heq : PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2 =
        PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2 := by
      calc PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2
          = PowerSeries.X * (A0 * A2) * (Vp 5 eulerPS) ^ 3 := by ring
        _ = PowerSeries.X * (Vp 5 eulerPS) ^ 2 * (Vp 5 eulerPS) ^ 3 := by rw [A0_mul_A2_eq]
        _ = PowerSeries.X * ((Vp 5 eulerPS) ^ 2) ^ 2 * Vp 5 eulerPS := by ring
        _ = PowerSeries.X * (A0 * A2) ^ 2 * Vp 5 eulerPS := by rw [← A0_mul_A2_eq]
        _ = PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2 := by ring
    rw [heq]; exact charTwo_add_self _
  rw [hraw]
  calc Vp 5 eulerPS * (A0 ^ 5 + PowerSeries.X * (Vp 5 eulerPS) ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5 +
          PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2 +
          PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2)
      = Vp 5 eulerPS * ((A0 ^ 5 + PowerSeries.X ^ 2 * A2 ^ 5) +
          PowerSeries.X * (Vp 5 eulerPS) ^ 5 +
          (PowerSeries.X * A0 * (Vp 5 eulerPS) ^ 3 * A2 +
            PowerSeries.X * A0 ^ 2 * Vp 5 eulerPS * A2 ^ 2)) := by ring
    _ = Vp 5 eulerPS * (eulerPS + PowerSeries.X * (Vp 5 eulerPS) ^ 5 + 0) := by
        rw [A0_pow5_add_X2_A2_pow5, hcancel]
    _ = eulerPS * Vp 5 eulerPS + PowerSeries.X * (Vp 5 eulerPS) ^ 6 := by ring

/- #### Part 4e: Level-5 modular equation, base cases, recurrence, and `Tp5_odd_mem_span_deg_lt` -/

lemma level5_mod_eq :
    (deltaPS + Vp 5 deltaPS) ^ 6 = deltaPS * Vp 5 deltaPS := by
  have h1 := congrArg (Vp 4) eulerPS_pow6_eq
  rw [Vp_pow 4 (by omega), Vp_add, Vp_mul 4 (by omega), Vp_mul 4 (by omega),
    Vp_X 4 (by omega), Vp_pow 4 (by omega)] at h1
  have hcomm : Vp 4 (Vp 5 eulerPS) = Vp 5 (Vp 4 eulerPS) := by
    rw [Vp_Vp 4 5 (by omega) (by omega), Vp_Vp 5 4 (by omega) (by omega)]
  rw [hcomm] at h1
  set u := Vp 4 eulerPS
  set v := Vp 5 u
  have hdelta : deltaPS = PowerSeries.X * u ^ 6 := deltaPS_eq_X_mul_Vp4_eulerPS_pow6
  have hVdelta : Vp 5 deltaPS = PowerSeries.X ^ 5 * v ^ 6 := by
    rw [hdelta, Vp_mul 5 (by omega), Vp_X 5 (by omega), Vp_pow 5 (by omega)]
  have hsum : deltaPS + Vp 5 deltaPS = PowerSeries.X * u * v := by
    rw [hVdelta, hdelta]
    have hmul := congrArg (fun f => PowerSeries.X * f) h1
    dsimp only [u, v] at hmul ⊢
    calc PowerSeries.X * u ^ 6 + PowerSeries.X ^ 5 * v ^ 6
        = PowerSeries.X * (u * v + PowerSeries.X ^ 4 * v ^ 6) + PowerSeries.X ^ 5 * v ^ 6 := by
          rw [← h1]
      _ = PowerSeries.X * u * v + (PowerSeries.X ^ 5 * v ^ 6 + PowerSeries.X ^ 5 * v ^ 6) := by ring
      _ = PowerSeries.X * u * v := by rw [charTwo_add_self, add_zero]
  rw [hsum, hVdelta, hdelta]; ring

lemma level5_mod_eq_expanded :
    deltaPS ^ 6 + deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2 +
      deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4 + (Vp 5 deltaPS) ^ 6 =
      deltaPS * Vp 5 deltaPS := by
  have h6 : ∀ a b : PowerSeries (ZMod 2),
      (a + b) ^ 6 = a ^ 6 + a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 + b ^ 6 := fun a b => by
    calc (a + b) ^ 6 = ((a + b) ^ 2) ^ 2 * (a + b) ^ 2 := by ring
      _ = (a ^ 2 + b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) := by rw [charTwo_sq_add]
      _ = (a ^ 4 + b ^ 4) * (a ^ 2 + b ^ 2) := by rw [charTwo_sq_add]; ring
      _ = a ^ 6 + a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 + b ^ 6 := by ring
  rw [← h6]; exact level5_mod_eq

lemma Up5_delta_pow3 : Up 5 (deltaPS ^ 3) = (Vp 5 deltaPS) ^ 3 := by
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  have hUp1 : Up 5 deltaPS = Vp 5 deltaPS := Up_deltaPS_prime Nat.prime_five hodd5
  have hUp2 : Up 5 (deltaPS ^ 2) = (Vp 5 deltaPS) ^ 2 := by rw [Up_sq_odd hodd5, hUp1]
  have hUp4 : Up 5 (deltaPS ^ 4) = (Vp 5 deltaPS) ^ 4 := by
    rw [show deltaPS ^ 4 = (deltaPS ^ 2) ^ 2 by ring, Up_sq_odd hodd5, hUp2]; ring
  have h := congrArg (Up 5) level5_mod_eq_expanded
  simp only [Up_add] at h
  have t1 : Up 5 (deltaPS ^ 6) = (Up 5 (deltaPS ^ 3)) ^ 2 := by
    rw [show deltaPS ^ 6 = (deltaPS ^ 3) ^ 2 by ring, Up_sq_odd hodd5]
  have t2 : Up 5 (deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2) = deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4 := by
    rw [mul_comm, ← Vp_pow 5 (by omega), Up_Vp_mul 5 (by omega), hUp4]
  have t3 : Up 5 (deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4) = deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2 := by
    rw [mul_comm, ← Vp_pow 5 (by omega), Up_Vp_mul 5 (by omega), hUp2]
  have t4 : Up 5 ((Vp 5 deltaPS) ^ 6) = deltaPS ^ 6 := by
    rw [← mul_one ((Vp 5 deltaPS) ^ 6), ← Vp_pow 5 (by omega), Up_Vp_mul 5 (by omega),
      Up_one 5 (by omega), mul_one]
  have t5 : Up 5 (deltaPS * Vp 5 deltaPS) = deltaPS * Vp 5 deltaPS := by
    conv_lhs => rw [mul_comm]
    rw [Up_Vp_mul 5 (by omega), hUp1]
  rw [t1, t2, t3, t4, t5] at h
  have hsq : (Up 5 (deltaPS ^ 3)) ^ 2 = ((Vp 5 deltaPS) ^ 3) ^ 2 := by
    have hsum := congrArg₂ (· + ·) h level5_mod_eq_expanded
    have hL : ((Up 5 (deltaPS ^ 3)) ^ 2 + deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4 +
        deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2 + deltaPS ^ 6) +
        (deltaPS ^ 6 + deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2 +
        deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4 + (Vp 5 deltaPS) ^ 6) =
        (Up 5 (deltaPS ^ 3)) ^ 2 + (Vp 5 deltaPS) ^ 6 := by
      have h2 : ∀ a : PowerSeries (ZMod 2), a + a = 0 := charTwo_add_self
      calc _ = (Up 5 (deltaPS ^ 3)) ^ 2 + (Vp 5 deltaPS) ^ 6 +
            (deltaPS ^ 6 + deltaPS ^ 6) +
            (deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2 + deltaPS ^ 4 * (Vp 5 deltaPS) ^ 2) +
            (deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4 + deltaPS ^ 2 * (Vp 5 deltaPS) ^ 4) := by ring
        _ = (Up 5 (deltaPS ^ 3)) ^ 2 + (Vp 5 deltaPS) ^ 6 := by simp only [h2, add_zero]
    rw [hL, charTwo_add_self] at hsum
    calc (Up 5 (deltaPS ^ 3)) ^ 2
        = ((Up 5 (deltaPS ^ 3)) ^ 2 + (Vp 5 deltaPS) ^ 6) + (Vp 5 deltaPS) ^ 6 := by
          rw [add_assoc, charTwo_add_self, add_zero]
      _ = ((Vp 5 deltaPS) ^ 3) ^ 2 := by rw [hsum, zero_add]; ring
  exact sq_injective_zmod2 hsq

lemma Tp5_delta_pow3 : Tp 5 (deltaPS ^ 3) = 0 := by
  rw [Tp_eq_Up_add_Vp, Up5_delta_pow3, Vp_pow 5 (by omega), charTwo_add_self]

lemma Tp5_delta_pow5 : Tp 5 (deltaPS ^ 5) = deltaPS := by
  set x := deltaPS
  set y := Vp 5 deltaPS
  set z := Vp 5 (Vp 5 deltaPS)
  have h1 : x ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + y ^ 6 = x * y := level5_mod_eq_expanded
  have h2 : y ^ 6 + y ^ 4 * z ^ 2 + y ^ 2 * z ^ 4 + z ^ 6 = y * z := by
    have h := congrArg (Vp 5) level5_mod_eq_expanded
    simp only [Vp_add, Vp_mul 5 (by omega), Vp_pow 5 (by omega)] at h
    exact h
  have hfac : (x + z) *
      (x ^ 5 + z * x ^ 4 + (z ^ 2 + y ^ 2) * x ^ 3 + (z ^ 3 + y ^ 2 * z) * x ^ 2 +
        (z ^ 4 + y ^ 2 * z ^ 2 + y ^ 4) * x + (z ^ 5 + y ^ 2 * z ^ 3 + y ^ 4 * z + y)) = 0 := by
    have h2z : ∀ a : PowerSeries (ZMod 2), 2 * a = 0 := fun a => by
      rw [two_mul]; exact charTwo_add_self a
    have hadd := congrArg₂ (· + ·) h1 h2
    calc (x + z) * (x ^ 5 + z * x ^ 4 + (z ^ 2 + y ^ 2) * x ^ 3 + (z ^ 3 + y ^ 2 * z) * x ^ 2 +
            (z ^ 4 + y ^ 2 * z ^ 2 + y ^ 4) * x + (z ^ 5 + y ^ 2 * z ^ 3 + y ^ 4 * z + y))
        = (x ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + y ^ 6) +
          (y ^ 6 + y ^ 4 * z ^ 2 + y ^ 2 * z ^ 4 + z ^ 6) + (x * y + y * z) +
          2 * (x ^ 5 * z + x ^ 4 * z ^ 2 + x ^ 3 * z ^ 3 + x ^ 2 * z ^ 4 + x * z ^ 5 +
            x ^ 3 * y ^ 2 * z + x ^ 2 * y ^ 2 * z ^ 2 + x * y ^ 2 * z ^ 3 + x * y ^ 4 * z) -
          2 * y ^ 6 := by ring
      _ = (x * y + y * z) + (x * y + y * z) + 0 - 0 := by rw [hadd, h2z, h2z]
      _ = 0 := by rw [sub_zero, add_zero, charTwo_add_self]
  have hxz0 : PowerSeries.coeff 0 (x + z) = 0 := by
    dsimp only [x, z]
    rw [map_add, coeff_deltaPS_zero, zero_add, Vp_Vp 5 5 (by omega) (by omega), coeff_Vp,
      if_pos (dvd_zero 25), Nat.zero_div, coeff_deltaPS_zero]
  have hxz1 : PowerSeries.coeff 1 (x + z) = 1 := by
    dsimp only [x, z]
    rw [map_add, coeff_deltaPS_one, Vp_Vp 5 5 (by omega) (by omega), coeff_Vp,
      if_neg (by omega), add_zero]
  have hdeg5 : x ^ 5 + z * x ^ 4 + (z ^ 2 + y ^ 2) * x ^ 3 + (z ^ 3 + y ^ 2 * z) * x ^ 2 +
      (z ^ 4 + y ^ 2 * z ^ 2 + y ^ 4) * x + (z ^ 5 + y ^ 2 * z ^ 3 + y ^ 4 * z + y) = 0 := by
    apply ps_mul_left_cancel_of_coeff_zero_zero_one hxz0 hxz1
    rw [hfac, mul_zero]
  have hUp_eq := congrArg (Up 5) hdeg5
  rw [Up_zero] at hUp_eq
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  have hUp1 : Up 5 x = y := Up_deltaPS_prime Nat.prime_five hodd5
  have hUp2 : Up 5 (x ^ 2) = y ^ 2 := by rw [Up_sq_odd hodd5, hUp1]
  have hUp3 : Up 5 (x ^ 3) = y ^ 3 := Up5_delta_pow3
  have hUp4 : Up 5 (x ^ 4) = y ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Up_sq_odd hodd5, hUp2]; ring
  have hUp_term : ∀ (a b : PowerSeries (ZMod 2)), Up 5 (Vp 5 a * b) = a * Up 5 b :=
    Up_Vp_mul 5 (by omega)
  have h1' : Up 5 (z * x ^ 4) = y ^ 5 := by
    rw [show z = Vp 5 y from rfl, hUp_term, hUp4]; ring
  have h2' : Up 5 ((z ^ 2 + y ^ 2) * x ^ 3) = y ^ 5 + x ^ 2 * y ^ 3 := by
    have hV : z ^ 2 + y ^ 2 = Vp 5 (y ^ 2 + x ^ 2) := by
      rw [Vp_add, Vp_pow 5 (by omega), Vp_pow 5 (by omega)]
    rw [hV, hUp_term, hUp3]; ring
  have h3' : Up 5 ((z ^ 3 + y ^ 2 * z) * x ^ 2) = y ^ 5 + x ^ 2 * y ^ 3 := by
    have hV : z ^ 3 + y ^ 2 * z = Vp 5 (y ^ 3 + x ^ 2 * y) := by
      rw [Vp_add, Vp_pow 5 (by omega), Vp_mul 5 (by omega), Vp_pow 5 (by omega)]
    rw [hV, hUp_term, hUp2]; ring
  have h4' : Up 5 ((z ^ 4 + y ^ 2 * z ^ 2 + y ^ 4) * x) = y ^ 5 + x ^ 2 * y ^ 3 + x ^ 4 * y := by
    have hV : z ^ 4 + y ^ 2 * z ^ 2 + y ^ 4 = Vp 5 (y ^ 4 + x ^ 2 * y ^ 2 + x ^ 4) := by
      rw [Vp_add, Vp_add, Vp_pow 5 (by omega), Vp_mul 5 (by omega), Vp_pow 5 (by omega),
        Vp_pow 5 (by omega), Vp_pow 5 (by omega)]
    rw [hV, hUp_term, hUp1]; ring
  have h5' : Up 5 (z ^ 5 + y ^ 2 * z ^ 3 + y ^ 4 * z + y) = y ^ 5 + x ^ 2 * y ^ 3 + x ^ 4 * y + x := by
    have hV : z ^ 5 + y ^ 2 * z ^ 3 + y ^ 4 * z + y =
        Vp 5 (y ^ 5 + x ^ 2 * y ^ 3 + x ^ 4 * y + x) * 1 := by
      rw [mul_one, Vp_add, Vp_add, Vp_add, Vp_pow 5 (by omega), Vp_mul 5 (by omega),
        Vp_pow 5 (by omega), Vp_pow 5 (by omega), Vp_mul 5 (by omega), Vp_pow 5 (by omega)]
    rw [hV, hUp_term, Up_one 5 (by omega), mul_one]
  rw [Up_add, Up_add, Up_add, Up_add, Up_add] at hUp_eq
  rw [h1', h2', h3', h4', h5'] at hUp_eq
  have h2z : ∀ a : PowerSeries (ZMod 2), 2 * a = 0 := fun a => by
    rw [two_mul]; exact charTwo_add_self a
  have hsimp : Up 5 (x ^ 5) + y ^ 5 + x = 0 := by
    calc Up 5 (x ^ 5) + y ^ 5 + x
        = (Up 5 (x ^ 5) + y ^ 5 + (y ^ 5 + x ^ 2 * y ^ 3) + (y ^ 5 + x ^ 2 * y ^ 3) +
            (y ^ 5 + x ^ 2 * y ^ 3 + x ^ 4 * y) + (y ^ 5 + x ^ 2 * y ^ 3 + x ^ 4 * y + x)) -
            2 * (2 * y ^ 5 + 2 * (x ^ 2 * y ^ 3) + x ^ 4 * y) := by ring
      _ = 0 := by rw [hUp_eq, h2z, sub_zero]
  rw [Tp_eq_Up_add_Vp, Vp_pow 5 (by omega)]
  calc Up 5 (x ^ 5) + y ^ 5
      = (Up 5 (x ^ 5) + y ^ 5 + x) + x := by rw [add_assoc, charTwo_add_self, add_zero]
    _ = x := by rw [hsimp, zero_add]

lemma Tp5_rec (k : ℕ) :
    Tp 5 (deltaPS ^ (k + 6)) =
      deltaPS ^ 2 * Tp 5 (deltaPS ^ (k + 4)) +
      deltaPS ^ 4 * Tp 5 (deltaPS ^ (k + 2)) +
      deltaPS ^ 6 * Tp 5 (deltaPS ^ k) +
      deltaPS * Tp 5 (deltaPS ^ (k + 1)) := by
  set x := deltaPS
  set y := Vp 5 deltaPS
  have hmod : x ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + y ^ 6 = x * y := level5_mod_eq_expanded
  have hU : Up 5 (x ^ (k + 6)) + x ^ 2 * Up 5 (x ^ (k + 4)) +
      x ^ 4 * Up 5 (x ^ (k + 2)) + x ^ 6 * Up 5 (x ^ k) =
      x * Up 5 (x ^ (k + 1)) := by
    have h1 := congrArg (fun f => x ^ k * f) hmod
    have hmul : x ^ k * (x ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + y ^ 6) =
        x ^ (k + 6) + Vp 5 (x ^ 2) * x ^ (k + 4) + Vp 5 (x ^ 4) * x ^ (k + 2) +
          Vp 5 (x ^ 6) * x ^ k := by
      simp only [Vp_pow 5 (by omega), pow_add]; dsimp only [y]; ring
    have hmulR : x ^ k * (x * y) = Vp 5 x * x ^ (k + 1) := by
      rw [pow_add, pow_one]; dsimp only [y]; ring
    rw [hmul, hmulR] at h1
    have hUp := congrArg (Up 5) h1
    simp only [Up_add, Up_Vp_mul 5 (by omega)] at hUp
    exact hUp
  have hV : Vp 5 (x ^ (k + 6)) + x ^ 2 * Vp 5 (x ^ (k + 4)) +
      x ^ 4 * Vp 5 (x ^ (k + 2)) + x ^ 6 * Vp 5 (x ^ k) =
      x * Vp 5 (x ^ (k + 1)) := by
    simp only [Vp_pow 5 (by omega)]
    have h2 := congrArg (fun f => y ^ k * f) hmod
    calc y ^ (k + 6) + x ^ 2 * y ^ (k + 4) + x ^ 4 * y ^ (k + 2) + x ^ 6 * y ^ k
        = y ^ k * (x ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + y ^ 6) := by simp only [pow_add]; ring
      _ = y ^ k * (x * y) := h2
      _ = x * y ^ (k + 1) := by rw [pow_add, pow_one]; ring
  rw [Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp, Tp_eq_Up_add_Vp]
  have hadd := congrArg₂ (· + ·) hU hV
  have hL : (Up 5 (x ^ (k + 6)) + x ^ 2 * Up 5 (x ^ (k + 4)) +
      x ^ 4 * Up 5 (x ^ (k + 2)) + x ^ 6 * Up 5 (x ^ k)) +
      (Vp 5 (x ^ (k + 6)) + x ^ 2 * Vp 5 (x ^ (k + 4)) +
      x ^ 4 * Vp 5 (x ^ (k + 2)) + x ^ 6 * Vp 5 (x ^ k)) =
      (Up 5 (x ^ (k + 6)) + Vp 5 (x ^ (k + 6))) +
      (x ^ 2 * (Up 5 (x ^ (k + 4)) + Vp 5 (x ^ (k + 4))) +
       x ^ 4 * (Up 5 (x ^ (k + 2)) + Vp 5 (x ^ (k + 2))) +
       x ^ 6 * (Up 5 (x ^ k) + Vp 5 (x ^ k))) := by ring
  have hR : x * Up 5 (x ^ (k + 1)) + x * Vp 5 (x ^ (k + 1)) =
      x * (Up 5 (x ^ (k + 1)) + Vp 5 (x ^ (k + 1))) := by ring
  rw [hL, hR] at hadd
  set S := x ^ 2 * (Up 5 (x ^ (k + 4)) + Vp 5 (x ^ (k + 4))) +
      x ^ 4 * (Up 5 (x ^ (k + 2)) + Vp 5 (x ^ (k + 2))) +
      x ^ 6 * (Up 5 (x ^ k) + Vp 5 (x ^ k))
  calc Up 5 (x ^ (k + 6)) + Vp 5 (x ^ (k + 6))
      = ((Up 5 (x ^ (k + 6)) + Vp 5 (x ^ (k + 6))) + S) + S := by
        rw [add_assoc, charTwo_add_self, add_zero]
    _ = S + x * (Up 5 (x ^ (k + 1)) + Vp 5 (x ^ (k + 1))) := by rw [hadd]; ring

private lemma poly_sq_coeff_zmod2 (P : Polynomial (ZMod 2)) (i : ℕ) :
    (P ^ 2).coeff i = if Even i then P.coeff (i / 2) else 0 := by
  have hcoe : ((P ^ 2 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) =
      ((P : PowerSeries (ZMod 2)) ^ 2) := by rw [Polynomial.coe_pow]
  rw [← coeff_coe_poly_ps, hcoe, coeff_sq_zmod2, coeff_coe_poly_ps]

lemma Tp5_mem_span_deg_lt (n : ℕ) :
    ∃ Q : Polynomial (ZMod 2),
      (∀ i ∈ Q.support, (Odd n ↔ Odd i) ∧ i < n) ∧ evalDelta Q = Tp 5 (deltaPS ^ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hodd5 : Odd 5 := ⟨2, rfl⟩
    by_cases h0 : n = 0
    · subst h0; refine ⟨0, by simp, ?_⟩
      simp [Tp_one 5 (by omega)]
    · by_cases hev : Even n
      · obtain ⟨m, rfl⟩ := hev
        have hm_lt : m < m + m := by omega
        obtain ⟨Qm, hQm_supp, hQm_eval⟩ := ih m hm_lt
        refine ⟨Qm ^ 2, ?_, ?_⟩
        · intro i hi
          rw [Polynomial.mem_support_iff, poly_sq_coeff_zmod2] at hi
          by_cases hie : Even i
          · rw [if_pos hie] at hi
            have hmem : i / 2 ∈ Qm.support := Polynomial.mem_support_iff.mpr hi
            have hlt := (hQm_supp (i / 2) hmem).2
            refine ⟨?_, by obtain ⟨j, rfl⟩ := hie; omega⟩
            constructor
            · intro h; exact absurd ⟨m, rfl⟩ (Nat.not_even_iff_odd.mpr h)
            · intro h; exact absurd hie (Nat.not_even_iff_odd.mpr h)
          · rw [if_neg hie] at hi; exact absurd rfl hi
        · rw [map_pow, hQm_eval, ← Tp_sq_odd hodd5 (by omega), ← pow_mul, mul_two]
      · -- n is odd
        have hn_odd : Odd n := Nat.not_even_iff_odd.mp hev
        match n with
        | 1 =>
          refine ⟨0, by simp, ?_⟩
          simp [Tp_deltaPS_prime Nat.prime_five hodd5]
        | 3 =>
          refine ⟨0, by simp, ?_⟩
          simp [Tp5_delta_pow3]
        | 5 =>
          refine ⟨Polynomial.X, ?_, ?_⟩
          · intro i hi
            rw [Polynomial.support_X, Finset.mem_singleton] at hi
            subst hi
            exact ⟨by simp [show Odd 5 from ⟨2, rfl⟩, show Odd 1 from ⟨0, rfl⟩], by omega⟩
          · rw [evalDelta_X, Tp5_delta_pow5]
        | k + 6 =>
          obtain ⟨Q0, hQ0_s, hQ0_e⟩ := ih k (by omega)
          obtain ⟨Q1, hQ1_s, hQ1_e⟩ := ih (k + 1) (by omega)
          obtain ⟨Q2, hQ2_s, hQ2_e⟩ := ih (k + 2) (by omega)
          obtain ⟨Q4, hQ4_s, hQ4_e⟩ := ih (k + 4) (by omega)
          refine ⟨Polynomial.X ^ 2 * Q4 + Polynomial.X ^ 4 * Q2 +
              Polynomial.X ^ 6 * Q0 + Polynomial.X * Q1, ?_, ?_⟩
          · intro i hi
            rw [Polynomial.mem_support_iff] at hi
            simp only [Polynomial.coeff_add] at hi
            have hshift : ∀ (d m : ℕ) (Q : Polynomial (ZMod 2)),
                (∀ j ∈ Q.support, (Odd m ↔ Odd j) ∧ j < m) →
                (Polynomial.X ^ d * Q).coeff i ≠ 0 →
                (Odd (m + d) ↔ Odd i) ∧ i < m + d := by
              intro d m Q hQ hne
              rw [Polynomial.coeff_X_pow_mul'] at hne
              by_cases hdi : d ≤ i
              · rw [if_pos hdi] at hne
                obtain ⟨hpar, hlt⟩ := hQ (i - d) (Polynomial.mem_support_iff.mpr hne)
                refine ⟨?_, by omega⟩
                have : Odd (m + d) ↔ (Odd m ↔ Even d) := by
                  rw [Nat.odd_add]
                have : Odd i ↔ (Odd (i - d) ↔ Even d) := by
                  have hi_eq : i = (i - d) + d := by omega
                  conv_lhs => rw [hi_eq]
                  rw [Nat.odd_add]
                tauto
              · rw [if_neg hdi] at hne; exact absurd rfl hne
            by_contra hbad
            apply hi
            have z4 : (Polynomial.X ^ 2 * Q4).coeff i = 0 := by
              by_contra hne; exact hbad (by simpa [show k + 4 + 2 = k + 6 by omega] using hshift 2 (k + 4) Q4 hQ4_s hne)
            have z2 : (Polynomial.X ^ 4 * Q2).coeff i = 0 := by
              by_contra hne; exact hbad (by simpa [show k + 2 + 4 = k + 6 by omega] using hshift 4 (k + 2) Q2 hQ2_s hne)
            have z0 : (Polynomial.X ^ 6 * Q0).coeff i = 0 := by
              by_contra hne; exact hbad (hshift 6 k Q0 hQ0_s hne)
            have z1 : (Polynomial.X * Q1).coeff i = 0 := by
              by_contra hne
              have hne' : (Polynomial.X ^ 1 * Q1).coeff i ≠ 0 := by simpa using hne
              obtain ⟨hpar, hlt⟩ := hshift 1 (k + 1) Q1 hQ1_s hne'
              have hpar' : Odd (k + 6) ↔ Odd i := by
                have : Odd (k + 6) ↔ Odd (k + 1 + 1) := by
                  simp only [Nat.odd_iff]; omega
                exact this.trans hpar
              exact hbad ⟨hpar', by omega⟩
            rw [z4, z2, z0, z1]; simp
          · simp only [map_add, map_mul, evalDelta_X_pow, evalDelta_X, hQ0_e, hQ1_e, hQ2_e, hQ4_e]
            exact (Tp5_rec k).symm

theorem Tp5_odd_mem_span_deg_lt (k : ℕ) (hk : Odd k) :
    ∃ Q : Polynomial (ZMod 2),
      (∀ i ∈ Q.support, Odd i ∧ i < k) ∧ evalDelta Q = Tp 5 (deltaPS ^ k) := by
  obtain ⟨Q, hQ_s, hQ_e⟩ := Tp5_mem_span_deg_lt k
  exact ⟨Q, fun i hi => ⟨(hQ_s i hi).1.mp hk, (hQ_s i hi).2⟩, hQ_e⟩


/- ### Section 5: Monsky's `ZMod (2 * q)` Gauss group and `DI(q)` -/

lemma zmod_unit_of_odd {M : ℕ} (hM : ∃ k, M = 2 ^ k) {x : ZMod M}
    (hodd : ∃ a : ℤ, Odd a ∧ (a : ZMod M) = x) : IsUnit x := by
  obtain ⟨k, rfl⟩ := hM
  obtain ⟨a, ha, rfl⟩ := hodd
  have hcop : IsCoprime a ((2 ^ k : ℕ) : ℤ) := by
    have h2 : IsCoprime a 2 := by
      obtain ⟨m, rfl⟩ := ha
      exact ⟨1, -m, by ring⟩
    simpa using h2.pow_right (n := k)
  obtain ⟨u, v, huv⟩ := hcop
  refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod (2 ^ k)), ?_⟩
  have hz := congrArg (Int.cast : ℤ → ZMod (2 ^ k)) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero, Int.cast_one] at hz
  rwa [mul_comm]

lemma zmod_isUnit_one_sub_four_mul (s : ℕ) (u v : ZMod (2 * 2 ^ s)) :
    IsUnit (1 - 4 * u * v : ZMod (2 * 2 ^ s)) := by
  have hM : ∃ k, 2 * 2 ^ s = 2 ^ k := ⟨s + 1, by rw [pow_succ']⟩
  apply zmod_unit_of_odd hM
  refine ⟨1 - 4 * (u.val : ℤ) * (v.val : ℤ), ⟨-2 * (u.val : ℤ) * (v.val : ℤ), by ring⟩, ?_⟩
  push_cast
  have hu : ((u.val : ℕ) : ZMod (2 * 2 ^ s)) = u := ZMod.natCast_zmod_val u
  have hv : ((v.val : ℕ) : ZMod (2 * 2 ^ s)) = v := ZMod.natCast_zmod_val v
  simp [hu, hv]

lemma zmod_mul_inv_eq_one_of_isUnit {M : ℕ} {x : ZMod M} (hx : IsUnit x) :
    x * x⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  rw [ZMod.inv_coe_unit]
  exact Units.mul_inv u

lemma zmod_inv_mul_eq_one_of_isUnit {M : ℕ} {x : ZMod M} (hx : IsUnit x) :
    x⁻¹ * x = 1 := by
  rw [mul_comm]; exact zmod_mul_inv_eq_one_of_isUnit hx

/-- Group operation on `ZMod (2 * 2^s)` representing ideal multiplication in `ℤ[i]` mod `4 * 2^s`:
`u ⋆ v = (u + v) * (1 - 4 u v)⁻¹`. -/
noncomputable def gmul {s : ℕ} (u v : ZMod (2 * 2 ^ s)) : ZMod (2 * 2 ^ s) :=
  (u + v) * (1 - 4 * u * v)⁻¹

lemma gmul_comm {s : ℕ} (u v : ZMod (2 * 2 ^ s)) : gmul u v = gmul v u := by
  unfold gmul; ring_nf

lemma gmul_zero {s : ℕ} (u : ZMod (2 * 2 ^ s)) : gmul u 0 = u := by
  unfold gmul; simp

lemma zero_gmul {s : ℕ} (u : ZMod (2 * 2 ^ s)) : gmul 0 u = u := by
  rw [gmul_comm, gmul_zero]

lemma gmul_neg_self {s : ℕ} (u : ZMod (2 * 2 ^ s)) : gmul u (-u) = 0 := by
  unfold gmul; simp

lemma gmul_neg {s : ℕ} (u v : ZMod (2 * 2 ^ s)) : gmul (-u) (-v) = -gmul u v := by
  unfold gmul
  have h : (1 - 4 * (-u) * (-v) : ZMod (2 * 2 ^ s)) = 1 - 4 * u * v := by ring
  rw [h]; ring

lemma gmul_assoc {s : ℕ} (u v w : ZMod (2 * 2 ^ s)) :
    gmul (gmul u v) w = gmul u (gmul v w) := by
  set d1 := (1 - 4 * u * v : ZMod (2 * 2 ^ s))
  set d2 := (1 - 4 * v * w : ZMod (2 * 2 ^ s))
  set d3 := (1 - 4 * gmul u v * w : ZMod (2 * 2 ^ s))
  set d4 := (1 - 4 * u * gmul v w : ZMod (2 * 2 ^ s))
  have hd1 : IsUnit d1 := zmod_isUnit_one_sub_four_mul s u v
  have hd2 : IsUnit d2 := zmod_isUnit_one_sub_four_mul s v w
  have hd3 : IsUnit d3 := zmod_isUnit_one_sub_four_mul s (gmul u v) w
  have hd4 : IsUnit d4 := zmod_isUnit_one_sub_four_mul s u (gmul v w)
  have h1 : d1 * d1⁻¹ = 1 := zmod_mul_inv_eq_one_of_isUnit hd1
  have h2 : d2 * d2⁻¹ = 1 := zmod_mul_inv_eq_one_of_isUnit hd2
  have h3 : d3 * d3⁻¹ = 1 := zmod_mul_inv_eq_one_of_isUnit hd3
  have h4 : d4 * d4⁻¹ = 1 := zmod_mul_inv_eq_one_of_isUnit hd4
  have hmul : d1 * d3 = d2 * d4 := by
    have he1 : d1 * d3 = 1 - 4 * u * v - 4 * u * w - 4 * v * w := by
      dsimp only [d3, gmul]
      calc d1 * (1 - 4 * ((u + v) * d1⁻¹) * w)
          = d1 - 4 * (u + v) * w * (d1 * d1⁻¹) := by ring
        _ = (1 - 4 * u * v) - 4 * (u + v) * w * 1 := by rw [h1]
        _ = 1 - 4 * u * v - 4 * u * w - 4 * v * w := by ring
    have he2 : d2 * d4 = 1 - 4 * u * v - 4 * u * w - 4 * v * w := by
      dsimp only [d4, gmul]
      calc d2 * (1 - 4 * u * ((v + w) * d2⁻¹))
          = d2 - 4 * u * (v + w) * (d2 * d2⁻¹) := by ring
        _ = (1 - 4 * v * w) - 4 * u * (v + w) * 1 := by rw [h2]
        _ = 1 - 4 * u * v - 4 * u * w - 4 * v * w := by ring
    rw [he1, he2]
  have hL : (d1 * d3) * gmul (gmul u v) w = u + v + w - 4 * u * v * w := by
    dsimp only [gmul]
    calc (d1 * d3) * ((gmul u v + w) * d3⁻¹)
        = d1 * ((u + v) * d1⁻¹ + w) * (d3 * d3⁻¹) := by dsimp only [gmul]; ring
      _ = ((u + v) * (d1 * d1⁻¹) + d1 * w) * 1 := by rw [h3]; ring
      _ = (u + v) * 1 + (1 - 4 * u * v) * w := by rw [h1]; ring
      _ = u + v + w - 4 * u * v * w := by ring
  have hR : (d2 * d4) * gmul u (gmul v w) = u + v + w - 4 * u * v * w := by
    dsimp only [gmul]
    calc (d2 * d4) * ((u + gmul v w) * d4⁻¹)
        = d2 * (u + (v + w) * d2⁻¹) * (d4 * d4⁻¹) := by dsimp only [gmul]; ring
      _ = (d2 * u + (v + w) * (d2 * d2⁻¹)) * 1 := by rw [h4]; ring
      _ = (1 - 4 * v * w) * u + (v + w) * 1 := by rw [h2]; ring
      _ = u + v + w - 4 * u * v * w := by ring
  have hd13 : IsUnit (d1 * d3) := hd1.mul hd3
  exact hd13.mul_left_cancel (by rw [hL, hmul, hR])

noncomputable def gpow (s : ℕ) : ℕ → ZMod (2 * 2 ^ s)
  | 0 => 0
  | k + 1 => gmul (gpow s k) 1

lemma gpow_add (s a b : ℕ) : gpow s (a + b) = gmul (gpow s a) (gpow s b) := by
  induction b with
  | zero => simp [gpow, gmul_zero]
  | succ b ih =>
    rw [← add_assoc, gpow, gpow, ih, gmul_assoc]

lemma gpow_two_pow (s k : ℕ) :
    ∃ a : ℤ, Odd a ∧ gpow s (2 ^ k) = (2 ^ k : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s)) := by
  induction k with
  | zero =>
    refine ⟨1, ⟨0, rfl⟩, ?_⟩
    simp [gpow, zero_gmul]
  | succ k ih =>
    obtain ⟨a, ha, hih⟩ := ih
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ', two_mul], gpow_add, hih]
    set u := ((2 ^ k : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s)))
    have hinv_u : IsUnit (1 - 4 * u * u : ZMod (2 * 2 ^ s)) := zmod_isUnit_one_sub_four_mul s u u
    have hM : ∃ m, 2 * 2 ^ s = 2 ^ m := ⟨s + 1, by rw [pow_succ']⟩
    -- Inverse of an odd unit in ZMod (2^{s+1}) is odd
    set d := (1 - 4 * u * u : ZMod (2 * 2 ^ s))
    set b : ℤ := ((d⁻¹).val : ℤ)
    have hb_cast : (b : ZMod (2 * 2 ^ s)) = d⁻¹ := by
      dsimp only [b]; exact_mod_cast ZMod.natCast_zmod_val d⁻¹
    have hb_odd : Odd b := by
      have hmul := zmod_mul_inv_eq_one_of_isUnit hinv_u
      have heq : (((1 - 4 * (u.val : ℤ) * (u.val : ℤ)) * b - 1 : ℤ) : ZMod (2 * 2 ^ s)) = 0 := by
        push_cast
        simp only [ZMod.natCast_zmod_val, hb_cast]
        rw [show (1 - 4 * u * u : ZMod (2 * 2 ^ s)) = d from rfl, hmul, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
      have h2dvd : (2 : ℤ) ∣ (2 * 2 ^ s : ℕ) := by push_cast; exact dvd_mul_right 2 _
      have h2 : (2 : ℤ) ∣ (1 - 4 * (u.val : ℤ) * (u.val : ℤ)) * b - 1 := dvd_trans h2dvd heq
      obtain ⟨c, hc⟩ := h2
      refine ⟨c + 2 * (u.val : ℤ) * (u.val : ℤ) * b, ?_⟩
      linarith
    refine ⟨a * b, ha.mul hb_odd, ?_⟩
    unfold gmul
    rw [show (1 - 4 * u * u : ZMod (2 * 2 ^ s))⁻¹ = (b : ZMod (2 * 2 ^ s)) from hb_cast.symm]
    push_cast
    rw [pow_succ']
    ring

lemma gpow_q (s : ℕ) : gpow s (2 ^ s) = (2 ^ s : ZMod (2 * 2 ^ s)) := by
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := gpow_two_pow s s
  rw [ha]
  push_cast
  have hzero : (2 : ZMod (2 * 2 ^ s)) * (2 ^ s : ZMod (2 * 2 ^ s)) = 0 := by
    have h := ZMod.natCast_self (2 * 2 ^ s)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  calc (2 ^ s : ZMod (2 * 2 ^ s)) * (2 * (m : ZMod (2 * 2 ^ s)) + 1)
      = (2 * (2 ^ s : ZMod (2 * 2 ^ s))) * (m : ZMod (2 * 2 ^ s)) + (2 ^ s : ZMod (2 * 2 ^ s)) := by ring
    _ = 0 * (m : ZMod (2 * 2 ^ s)) + (2 ^ s : ZMod (2 * 2 ^ s)) := by rw [hzero]
    _ = (2 ^ s : ZMod (2 * 2 ^ s)) := by ring

lemma neg_q_eq_q (s : ℕ) : -(2 ^ s : ZMod (2 * 2 ^ s)) = (2 ^ s : ZMod (2 * 2 ^ s)) := by
  have hzero : (2 ^ s : ZMod (2 * 2 ^ s)) + (2 ^ s : ZMod (2 * 2 ^ s)) = 0 := by
    have h := ZMod.natCast_self (2 * 2 ^ s)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    calc (2 ^ s : ZMod (2 * 2 ^ s)) + (2 ^ s : ZMod (2 * 2 ^ s))
        = 2 * (2 ^ s : ZMod (2 * 2 ^ s)) := by ring
      _ = 0 := h
  exact (eq_neg_of_add_eq_zero_left hzero).symm

/-- Gauss class of `(a, b) ∈ ℤ × ℤ` (with `a` odd): `b * a⁻¹` in `ZMod (2 * 2^s)`. -/
noncomputable def gcls (s : ℕ) (a b : ℤ) : ZMod (2 * 2 ^ s) :=
  (b : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s))⁻¹

lemma gcls_neg (s : ℕ) {a : ℤ} (ha : Odd a) (b : ℤ) : gcls s (-a) (-b) = gcls s a b := by
  have hM : ∃ k, 2 * 2 ^ s = 2 ^ k := ⟨s + 1, by rw [pow_succ']⟩
  have hau : IsUnit (a : ZMod (2 * 2 ^ s)) := zmod_unit_of_odd hM ⟨a, ha, rfl⟩
  have hnau : IsUnit ((-a : ℤ) : ZMod (2 * 2 ^ s)) := zmod_unit_of_odd hM ⟨-a, ha.neg, rfl⟩
  have ha_inv : (a : ZMod (2 * 2 ^ s))⁻¹ * (a : ZMod (2 * 2 ^ s)) = 1 :=
    zmod_inv_mul_eq_one_of_isUnit hau
  have hna_inv : ((-a : ℤ) : ZMod (2 * 2 ^ s))⁻¹ * ((-a : ℤ) : ZMod (2 * 2 ^ s)) = 1 :=
    zmod_inv_mul_eq_one_of_isUnit hnau
  apply hnau.mul_right_cancel
  unfold gcls
  calc ((-b : ℤ) : ZMod (2 * 2 ^ s)) * ((-a : ℤ) : ZMod (2 * 2 ^ s))⁻¹ *
          ((-a : ℤ) : ZMod (2 * 2 ^ s))
      = ((-b : ℤ) : ZMod (2 * 2 ^ s)) * (((-a : ℤ) : ZMod (2 * 2 ^ s))⁻¹ *
          ((-a : ℤ) : ZMod (2 * 2 ^ s))) := by ring
    _ = -(b : ZMod (2 * 2 ^ s)) * 1 := by rw [hna_inv]; push_cast; rfl
    _ = -(b : ZMod (2 * 2 ^ s)) * ((a : ZMod (2 * 2 ^ s))⁻¹ * (a : ZMod (2 * 2 ^ s))) := by
        rw [ha_inv]
    _ = (b : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s))⁻¹ * ((-a : ℤ) : ZMod (2 * 2 ^ s)) := by
        push_cast; ring

lemma gcls_conj (s : ℕ) (a b : ℤ) : gcls s a (-b) = -gcls s a b := by
  unfold gcls; push_cast; ring

lemma gcls_mul_odd (s : ℕ) {c a b : ℤ} (hc : Odd c) (ha : Odd a) :
    gcls s (c * a) (c * b) = gcls s a b := by
  have hM : ∃ k, 2 * 2 ^ s = 2 ^ k := ⟨s + 1, by rw [pow_succ']⟩
  have hcu : IsUnit (c : ZMod (2 * 2 ^ s)) := zmod_unit_of_odd hM ⟨c, hc, rfl⟩
  have hau : IsUnit (a : ZMod (2 * 2 ^ s)) := zmod_unit_of_odd hM ⟨a, ha, rfl⟩
  have hcau : IsUnit ((c * a : ℤ) : ZMod (2 * 2 ^ s)) := by
    push_cast; exact hcu.mul hau
  apply hcau.mul_right_cancel
  unfold gcls
  have hca_inv : ((c * a : ℤ) : ZMod (2 * 2 ^ s))⁻¹ * ((c * a : ℤ) : ZMod (2 * 2 ^ s)) = 1 :=
    zmod_inv_mul_eq_one_of_isUnit hcau
  have ha_inv : (a : ZMod (2 * 2 ^ s))⁻¹ * (a : ZMod (2 * 2 ^ s)) = 1 :=
    zmod_inv_mul_eq_one_of_isUnit hau
  calc ((c * b : ℤ) : ZMod (2 * 2 ^ s)) * ((c * a : ℤ) : ZMod (2 * 2 ^ s))⁻¹ *
          ((c * a : ℤ) : ZMod (2 * 2 ^ s))
      = ((c * b : ℤ) : ZMod (2 * 2 ^ s)) * (((c * a : ℤ) : ZMod (2 * 2 ^ s))⁻¹ *
          ((c * a : ℤ) : ZMod (2 * 2 ^ s))) := by ring
    _ = (c : ZMod (2 * 2 ^ s)) * ((b : ZMod (2 * 2 ^ s)) * 1) := by rw [hca_inv]; push_cast; ring
    _ = (c : ZMod (2 * 2 ^ s)) * ((b : ZMod (2 * 2 ^ s)) *
          ((a : ZMod (2 * 2 ^ s))⁻¹ * (a : ZMod (2 * 2 ^ s)))) := by rw [ha_inv]
    _ = (b : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s))⁻¹ * ((c * a : ℤ) : ZMod (2 * 2 ^ s)) := by
        push_cast; ring

lemma gcls_mul_gauss (s : ℕ) {a b : ℤ} (ha : Odd a) (eps : ℤ) :
    gcls s (a - 4 * eps * b) (b + eps * a) = gmul (gcls s a b) (eps : ZMod (2 * 2 ^ s)) := by
  have hM : ∃ k, 2 * 2 ^ s = 2 ^ k := ⟨s + 1, by rw [pow_succ']⟩
  have hau : IsUnit (a : ZMod (2 * 2 ^ s)) := zmod_unit_of_odd hM ⟨a, ha, rfl⟩
  have ha_inv : (a : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s))⁻¹ = 1 :=
    zmod_mul_inv_eq_one_of_isUnit hau
  have ha'odd : Odd (a - 4 * eps * b) := by
    obtain ⟨m, rfl⟩ := ha; exact ⟨m - 2 * eps * b, by ring⟩
  have ha'u : IsUnit ((a - 4 * eps * b : ℤ) : ZMod (2 * 2 ^ s)) :=
    zmod_unit_of_odd hM ⟨_, ha'odd, rfl⟩
  have ha'_inv : ((a - 4 * eps * b : ℤ) : ZMod (2 * 2 ^ s))⁻¹ *
      ((a - 4 * eps * b : ℤ) : ZMod (2 * 2 ^ s)) = 1 :=
    zmod_inv_mul_eq_one_of_isUnit ha'u
  set u := gcls s a b
  set e := (eps : ZMod (2 * 2 ^ s))
  have hdu : IsUnit (1 - 4 * u * e : ZMod (2 * 2 ^ s)) := zmod_isUnit_one_sub_four_mul s u e
  have hd_eq : (a : ZMod (2 * 2 ^ s)) * (1 - 4 * u * e) =
      ((a - 4 * eps * b : ℤ) : ZMod (2 * 2 ^ s)) := by
    dsimp only [u, e, gcls]
    push_cast
    calc (a : ZMod (2 * 2 ^ s)) * (1 - 4 * ((b : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s))⁻¹) * eps)
        = (a : ZMod (2 * 2 ^ s)) - 4 * eps * b * ((a : ZMod (2 * 2 ^ s)) * (a : ZMod (2 * 2 ^ s))⁻¹) := by ring
      _ = (a : ZMod (2 * 2 ^ s)) - 4 * eps * b * 1 := by rw [ha_inv]
      _ = (a : ZMod (2 * 2 ^ s)) - 4 * eps * b := by ring
  apply ha'u.mul_right_cancel
  unfold gcls gmul
  have h1 : ((b + eps * a : ℤ) : ZMod (2 * 2 ^ s)) * ((a - 4 * eps * b : ℤ) : ZMod (2 * 2 ^ s))⁻¹ *
      ((a - 4 * eps * b : ℤ) : ZMod (2 * 2 ^ s)) = (b : ZMod (2 * 2 ^ s)) + e * a := by
    rw [mul_assoc, ha'_inv, mul_one]; push_cast; rfl
  rw [h1, ← hd_eq]
  have hd_inv : (1 - 4 * u * e)⁻¹ * (1 - 4 * u * e) = 1 := zmod_inv_mul_eq_one_of_isUnit hdu
  calc (b : ZMod (2 * 2 ^ s)) + e * (a : ZMod (2 * 2 ^ s))
      = ((b : ZMod (2 * 2 ^ s)) * ((a : ZMod (2 * 2 ^ s))⁻¹ * (a : ZMod (2 * 2 ^ s))) + e * a) * 1 := by
        rw [mul_comm (a : ZMod (2 * 2 ^ s))⁻¹, ha_inv]; ring
    _ = (u + e) * (a : ZMod (2 * 2 ^ s)) * ((1 - 4 * u * e)⁻¹ * (1 - 4 * u * e)) := by
        rw [hd_inv]; dsimp only [u, gcls]; ring
    _ = (u + e) * (1 - 4 * u * e)⁻¹ * ((a : ZMod (2 * 2 ^ s)) * (1 - 4 * u * e)) := by ring

/-- Finite set of pairs `(a, b) ∈ ℤ × ℤ` with `a > 0`, `a` odd, `a^2 + 4 b^2 = n`, and Gauss class `r`. -/
noncomputable def thetaSet (s : ℕ) (r : ZMod (2 * 2 ^ s)) (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1 : ℤ) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
    fun x => Odd x.1 ∧ x.1 ^ 2 + 4 * x.2 ^ 2 = (n : ℤ) ∧ gcls s x.1 x.2 = r

lemma mem_thetaSet {s : ℕ} {r : ZMod (2 * 2 ^ s)} {n : ℕ} {x : ℤ × ℤ} :
    x ∈ thetaSet s r n ↔
      0 < x.1 ∧ Odd x.1 ∧ x.1 ^ 2 + 4 * x.2 ^ 2 = (n : ℤ) ∧ gcls s x.1 x.2 = r := by
  simp only [thetaSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, _⟩, hodd, hsq, hcls⟩
    exact ⟨by omega, hodd, hsq, hcls⟩
  · rintro ⟨hpos, hodd, hsq, hcls⟩
    refine ⟨⟨⟨by omega, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hodd, hsq, hcls⟩

noncomputable def thetaCount (s : ℕ) (r : ZMod (2 * 2 ^ s)) (n : ℕ) : ℕ :=
  (thetaSet s r n).card

noncomputable def alphaPS (s : ℕ) (r : ZMod (2 * 2 ^ s)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (thetaCount s r n : ZMod 2)

lemma thetaCount_neg (s : ℕ) (r : ZMod (2 * 2 ^ s)) (n : ℕ) :
    thetaCount s (-r) n = thetaCount s r n := by
  unfold thetaCount
  refine Finset.card_bij (fun x _ => (x.1, -x.2)) ?_ ?_ ?_
  · intro x hx
    rw [mem_thetaSet] at hx ⊢
    exact ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], by rw [gcls_conj, hx.2.2.2, neg_neg]⟩
  · intro x1 _ x2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext
    · exact h1
    · omega
  · intro y hy
    rw [mem_thetaSet] at hy
    refine ⟨(y.1, -y.2), ?_, by ext <;> simp⟩
    rw [mem_thetaSet]
    exact ⟨hy.1, hy.2.1, by linarith [hy.2.2.1], by rw [gcls_conj, hy.2.2.2]⟩

lemma alphaPS_neg (s : ℕ) (r : ZMod (2 * 2 ^ s)) : alphaPS s (-r) = alphaPS s r := by
  ext n; simp [alphaPS, thetaCount_neg]

lemma alphaPS_zero (s : ℕ) : alphaPS s 0 = deltaPS := by
  ext n
  rw [alphaPS, PowerSeries.coeff_mk, coeff_deltaPS]
  unfold thetaCount
  set S := thetaSet s 0 n
  set F := S.filter fun x => x.2 = 0
  set M := S.filter fun x => x.2 ≠ 0
  have hM : (M.card : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_involution (fun x _ => (x.1, -x.2)) ?_ ?_ ?_ ?_
    · intro _ _; exact CharTwo.add_self_eq_zero 1
    · intro x hx _ hfix
      have h2 := congrArg Prod.snd hfix
      dsimp only at h2
      exact (Finset.mem_filter.mp hx).2 (by omega)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rw [mem_thetaSet] at hx ⊢
      refine ⟨⟨hx.1.1, hx.1.2.1, by linarith [hx.1.2.2.1], ?_⟩, by omega⟩
      rw [gcls_conj, hx.1.2.2.2, neg_zero]
    · intro x _; ext <;> simp
  have hsplit : S.card = F.card + M.card := by
    simpa [F, M] using (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x.2 = 0)).symm
  rw [hsplit, Nat.cast_add, hM, add_zero]
  by_cases hex : ∃ j : ℕ, Odd j ∧ n = j ^ 2
  · rw [if_pos hex]
    obtain ⟨j, hj, rfl⟩ := hex
    have hj_pos : 0 < j := by obtain ⟨k, rfl⟩ := hj; omega
    have hF : F = {((j : ℤ), 0)} := by
      ext x
      simp only [F, S, Finset.mem_filter, mem_thetaSet, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hpos, _, hsq, _⟩, hx2⟩
        rw [hx2] at hsq
        ext
        · dsimp only; push_cast at hsq; nlinarith
        · exact hx2
      · rintro rfl
        refine ⟨⟨by omega, by obtain ⟨k, rfl⟩ := hj; exact ⟨k, by push_cast; ring⟩,
          by push_cast; ring, by simp [gcls]⟩, rfl⟩
    rw [hF]; simp
  · rw [if_neg hex]
    have hF : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [F, S, Finset.mem_filter, mem_thetaSet] at hx
      obtain ⟨⟨hpos, hodd, hsq, _⟩, hx2⟩ := hx
      rw [hx2] at hsq
      have hx1_nat : x.1 = (x.1.toNat : ℤ) := by omega
      apply hex
      refine ⟨x.1.toNat, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hodd; refine ⟨k.toNat, ?_⟩; omega
      · zify; rw [← hx1_nat]; linarith
    rw [hF]; simp

lemma thetaCount_q_eq_two_mul (s n : ℕ) :
    ∃ k : ℕ, thetaCount s (2 ^ s : ZMod (2 * 2 ^ s)) n = 2 * k ∧
      (k : ZMod 2) = PowerSeries.coeff n (deltaPS ^ (4 * (2 ^ s) ^ 2 + 1)) := by
  set q := 2 ^ s
  set S := thetaSet s (q : ZMod (2 * q)) n
  set Spos := S.filter fun x => 0 < x.2
  have hS_no0 : ∀ x ∈ S, x.2 ≠ 0 := by
    intro x hx h0
    rw [mem_thetaSet] at hx
    have hc := hx.2.2.2
    rw [h0] at hc
    simp only [gcls, Int.cast_zero, zero_mul] at hc
    have hq_ne : (q : ZMod (2 * q)) ≠ 0 := by
      intro hq0
      rw [ZMod.natCast_eq_zero_iff] at hq0
      have hpos : 0 < q := by positivity
      have := Nat.le_of_dvd hpos hq0
      omega
    exact hq_ne hc.symm
  have hneg_q : -(q : ZMod (2 * q)) = (q : ZMod (2 * q)) := by
    dsimp only [q]; push_cast; exact neg_q_eq_q s
  have hSneg_card : (S.filter fun x => ¬ 0 < x.2).card = Spos.card := by
    refine Finset.card_bij (fun x _ => (x.1, -x.2)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hne := hS_no0 x hx.1
      rw [mem_thetaSet] at hx ⊢
      refine ⟨⟨hx.1.1, hx.1.2.1, by linarith [hx.1.2.2.1], ?_⟩, by omega⟩
      rw [gcls_conj, hx.1.2.2.2, hneg_q]
    · intro x1 _ x2 _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      ext
      · exact h1
      · omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨(y.1, -y.2), ?_, by ext <;> simp⟩
      rw [Finset.mem_filter]
      rw [mem_thetaSet] at hy ⊢
      refine ⟨⟨hy.1.1, hy.1.2.1, by linarith [hy.1.2.2.1], ?_⟩, by omega⟩
      rw [gcls_conj, hy.1.2.2.2, hneg_q]
  have hsplit : S.card = Spos.card + (S.filter fun x => ¬ 0 < x.2).card := by
    simpa [Spos] using (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => 0 < x.2)).symm
  refine ⟨Spos.card, ?_, ?_⟩
  · have hEq : thetaCount s (2 ^ s : ZMod (2 * 2 ^ s)) n = S.card := by
      dsimp only [S, thetaCount, q]; simp [Nat.cast_pow]
    omega
  -- Prove Spos.card mod 2 = coeff n (deltaPS * deltaPS^(4*q^2))
  have hpow : deltaPS ^ (4 * q ^ 2 + 1) = deltaPS * deltaPS ^ (4 * q ^ 2) := by ring
  rw [hpow, PowerSeries.coeff_mul]
  have hcoeff_pow : ∀ m : ℕ, PowerSeries.coeff m (deltaPS ^ (4 * q ^ 2)) =
      if ∃ b : ℕ, Odd b ∧ m = 4 * q ^ 2 * b ^ 2 then (1 : ZMod 2) else 0 := by
    -- 4 * q^2 = 2^(2*s + 2); use repeated char-2 squaring!
    have h4q : 4 * q ^ 2 = 2 ^ (2 * s + 2) := by
      dsimp only [q]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; ring
    have hpow2 : ∀ (t : ℕ) (f : PowerSeries (ZMod 2)) (m : ℕ),
        PowerSeries.coeff m (f ^ (2 ^ t)) =
          if 2 ^ t ∣ m then PowerSeries.coeff (m / 2 ^ t) f else 0 := by
      intro t
      induction t with
      | zero => intro f m; simp
      | succ t ih =>
        intro f m
        rw [pow_succ', pow_mul, ih (f ^ 2) m]
        -- Use coeff of f^2 = if Even then coeff (n/2) f else 0
        have hsq : ∀ (g : PowerSeries (ZMod 2)) (k : ℕ),
            PowerSeries.coeff k (g ^ 2) = if Even k then PowerSeries.coeff (k / 2) g else 0 := by
          intro g k
          rw [pow_two, PowerSeries.coeff_mul]
          by_cases he : Even k
          · obtain ⟨u, rfl⟩ := he
            rw [if_pos ⟨u, rfl⟩, show (u + u) / 2 = u by omega]
            have hmem : (u, u) ∈ Finset.HasAntidiagonal.antidiagonal (u + u) :=
              Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
            rw [← Finset.add_sum_erase _ _ hmem]
            have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (u + u)).erase (u, u),
                PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 g = 0 := by
              refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
              · intro a _; rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact CharTwo.add_self_eq_zero _
              · intro a ha _ hswap
                rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at ha
                have h12 : a.2 = a.1 := congrArg Prod.fst hswap
                apply ha.1; ext <;> omega
              · intro a ha
                rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
                refine ⟨?_, by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact ha.2⟩
                intro h; apply ha.1; ext
                · exact congrArg Prod.snd h
                · exact congrArg Prod.fst h
              · intro a _; exact Prod.swap_swap a
            rw [hrest, add_zero]
            have : ∀ c : ZMod 2, c * c = c := by decide
            exact this _
          · rw [if_neg he]
            refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
            · intro a _; rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact CharTwo.add_self_eq_zero _
            · intro a ha _ hswap
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
              have h12 : a.2 = a.1 := congrArg Prod.fst hswap
              exact he ⟨a.1, by omega⟩
            · intro a ha
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
              rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact ha
            · intro a _; exact Prod.swap_swap a
        by_cases hd : 2 ^ t ∣ m
        · rw [if_pos hd, hsq]
          obtain ⟨u, rfl⟩ := hd
          rw [Nat.mul_div_cancel_left u (by positivity)]
          by_cases hu : Even u
          · obtain ⟨v, rfl⟩ := hu
            rw [if_pos ⟨v, rfl⟩, if_pos ⟨v, by ring⟩, show (v + v) / 2 = v by omega,
              show 2 ^ t * (v + v) = (2 * 2 ^ t) * v by ring,
              Nat.mul_div_cancel_left v (by positivity)]
          · rw [if_neg hu, if_neg]
            rintro ⟨v, hv⟩
            apply hu
            have : u = 2 * v := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ t) (by linarith)
            exact ⟨v, by omega⟩
        · rw [if_neg hd, if_neg]
          intro h2; exact hd (dvd_trans (dvd_mul_left (2 ^ t) 2) h2)
    intro m
    rw [h4q, hpow2 (2 * s + 2) deltaPS m, ← h4q]
    by_cases hd : 4 * q ^ 2 ∣ m
    · rw [if_pos hd, coeff_deltaPS]
      obtain ⟨u, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left u (by positivity)]
      have hiff : (∃ j : ℕ, Odd j ∧ u = j ^ 2) ↔ (∃ b : ℕ, Odd b ∧ 4 * q ^ 2 * u = 4 * q ^ 2 * b ^ 2) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
        · rintro ⟨b, hb, h⟩; exact ⟨b, hb, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
      simp only [hiff]
    · rw [if_neg hd, if_neg]
      rintro ⟨b, _, rfl⟩; exact hd (dvd_mul_right _ _)
  -- Characterize Spos: gcls s a b = q ↔ ∃ b' odd, b = q * b'
  have hcls_q : ∀ (a b : ℤ), Odd a → 0 < b →
      (gcls s a b = (q : ZMod (2 * q)) ↔ ∃ b' : ℕ, Odd b' ∧ b = (q : ℤ) * (b' : ℤ)) := by
    intro a b ha hb
    have hM : ∃ k, 2 * q = 2 ^ k := ⟨s + 1, by dsimp only [q]; rw [pow_succ']⟩
    have hau : IsUnit (a : ZMod (2 * q)) := zmod_unit_of_odd hM ⟨a, ha, rfl⟩
    have ha_inv : (a : ZMod (2 * q))⁻¹ * (a : ZMod (2 * q)) = 1 :=
      zmod_inv_mul_eq_one_of_isUnit hau
    have hqa : (q : ZMod (2 * q)) * (a : ZMod (2 * q)) = (q : ZMod (2 * q)) := by
      obtain ⟨m, rfl⟩ := ha
      push_cast
      have hzero : (2 : ZMod (2 * q)) * (q : ZMod (2 * q)) = 0 := by
        have h := ZMod.natCast_self (2 * q)
        rw [Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      calc (q : ZMod (2 * q)) * (2 * (m : ZMod (2 * q)) + 1)
          = (2 * (q : ZMod (2 * q))) * m + q := by ring
        _ = 0 * m + q := by rw [hzero]
        _ = q := by ring
    constructor
    · intro h
      have hmul := congrArg (fun x => x * (a : ZMod (2 * q))) h
      dsimp only [gcls] at hmul
      rw [mul_assoc, ha_inv, mul_one, hqa] at hmul
      have hsub : ((b - (q : ℤ) : ℤ) : ZMod (2 * q)) = 0 := by
        push_cast; rw [hmul, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
      obtain ⟨k, hk⟩ := hsub
      have hbk : b = (q : ℤ) * (2 * k + 1) := by push_cast at hk; linarith
      have hk0 : 0 ≤ k := by nlinarith
      refine ⟨(2 * k + 1).toNat, ⟨k.toNat, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact hbk
    · rintro ⟨b', ⟨k, rfl⟩, rfl⟩
      apply hau.mul_right_cancel
      dsimp only [gcls]
      rw [mul_assoc, ha_inv, mul_one, hqa]
      push_cast
      have hzero : (2 : ZMod (2 * q)) * (q : ZMod (2 * q)) = 0 := by
        have h := ZMod.natCast_self (2 * q)
        rw [Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      calc (q : ZMod (2 * q)) * (2 * (k : ZMod (2 * q)) + 1)
          = (2 * (q : ZMod (2 * q))) * k + q := by ring
        _ = 0 * k + q := by rw [hzero]
        _ = q := by ring
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hRHS :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff x.1 deltaPS * PowerSeries.coeff x.2 (deltaPS ^ (4 * q ^ 2)) =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x =>
          (∃ a : ℕ, Odd a ∧ x.1 = a ^ 2) ∧ (∃ b : ℕ, Odd b ∧ x.2 = 4 * q ^ 2 * b ^ 2)), (1 : ZMod 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_deltaPS, hcoeff_pow]
    split_ifs <;> simp_all
  rw [hRHS]
  refine Finset.sum_nbij (fun p => (p.1.toNat ^ 2, 4 * p.2.toNat ^ 2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_thetaSet] at hp
    obtain ⟨⟨hpos, hodd, hsq, hcls⟩, hp2⟩ := hp
    obtain ⟨b', hb', hpb⟩ := (hcls_q p.1 p.2 hodd hp2).mp hcls
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    have ha_nat : (p.1.toNat : ℤ) = p.1 := by omega
    have hb_nat : (p.2.toNat : ℤ) = p.2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · zify; rw [ha_nat, hb_nat]; exact hsq
    · refine ⟨p.1.toNat, ?_, rfl⟩
      obtain ⟨k, hk⟩ := hodd; exact ⟨k.toNat, by omega⟩
    · refine ⟨b', hb', ?_⟩
      zify; rw [hb_nat, hpb]; ring
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_thetaSet] at hp1 hp2
    have e1 : p1.1.toNat ^ 2 = p2.1.toNat ^ 2 := congrArg Prod.fst heq
    have e2 : 4 * p1.2.toNat ^ 2 = 4 * p2.2.toNat ^ 2 := congrArg Prod.snd heq
    have n1 : p1.1.toNat = p2.1.toNat := by nlinarith
    have n2 : p1.2.toNat = p2.2.toNat := by nlinarith
    ext <;> omega
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨hsum, ⟨a, ha, hx1⟩, ⟨b', hb', hx2⟩⟩ := hx
    have ha_pos : 0 < a := by obtain ⟨k, rfl⟩ := ha; omega
    have hb'_pos : 0 < b' := by obtain ⟨k, rfl⟩ := hb'; omega
    refine ⟨((a : ℤ), (q : ℤ) * (b' : ℤ)), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, mem_thetaSet]
      have ha_int : Odd (a : ℤ) := by obtain ⟨k, rfl⟩ := ha; exact ⟨k, by push_cast; ring⟩
      have hqb_pos : (0 : ℤ) < (q : ℤ) * (b' : ℤ) := by positivity
      refine ⟨⟨by omega, ha_int, ?_, (hcls_q _ _ ha_int hqb_pos).mpr ⟨b', hb', rfl⟩⟩, hqb_pos⟩
      have : (a ^ 2 + 4 * q ^ 2 * b' ^ 2 : ℕ) = n := by omega
      have hz : ((a ^ 2 + 4 * q ^ 2 * b' ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast this
      push_cast at hz; linarith
    · ext
      · simp [hx1]
      · dsimp only
        rw [show ((q : ℤ) * (b' : ℤ)).toNat = q * b' by omega, hx2]
        ring
  · intro _ _; rfl

/-- `T_3` annihilates `alphaPS s r` for every Gauss class `r`. -/
lemma Tp3_alphaPS (s : ℕ) (r : ZMod (2 * 2 ^ s)) : Tp 3 (alphaPS s r) = 0 := by
  ext n
  rw [Tp, PowerSeries.coeff_mk, map_zero, alphaPS, PowerSeries.coeff_mk]
  have hbij : thetaCount s r (3 * n) = if 3 ∣ n then thetaCount s r (n / 3) else 0 := by
    have hdiv3 : ∀ x : ℤ × ℤ, x ∈ thetaSet s r (3 * n) → (3 : ℤ) ∣ x.1 ∧ (3 : ℤ) ∣ x.2 := by
      intro x hx
      rw [mem_thetaSet] at hx
      have hsq := hx.2.2.1
      set q1 := x.1 / 3; set r1 := x.1 % 3
      set q2 := x.2 / 3; set r2 := x.2 % 3
      have hx1 : x.1 = 3 * q1 + r1 := by omega
      have hx2 : x.2 = 3 * q2 + r2 := by omega
      have hr1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 := by omega
      have hr2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 := by omega
      have h3r : (3 : ℤ) ∣ r1 ^ 2 + 4 * r2 ^ 2 := by
        refine ⟨(n : ℤ) - (3 * q1 ^ 2 + 2 * q1 * r1 + 12 * q2 ^ 2 + 8 * q2 * r2), ?_⟩
        rw [hx1, hx2] at hsq; push_cast at hsq; linarith
      have h12 : r1 = 0 ∧ r2 = 0 := by
        rcases hr1 with h | h | h <;> rcases hr2 with g | g | g <;> rw [h, g] at h3r <;>
          try (exfalso; obtain ⟨k, hk⟩ := h3r; omega)
        exact ⟨h, g⟩
      exact ⟨⟨q1, by omega⟩, ⟨q2, by omega⟩⟩
    by_cases h3n : 3 ∣ n
    · rw [if_pos h3n]
      obtain ⟨m, rfl⟩ := h3n
      rw [Nat.mul_div_cancel_left m (by omega)]
      unfold thetaCount
      refine Finset.card_bij (fun x _ => (x.1 / 3, x.2 / 3)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hdiv3 x hx
        rw [mem_thetaSet] at hx ⊢
        rw [ha, hb, Int.mul_ediv_cancel_left a (by omega), Int.mul_ediv_cancel_left b (by omega)]
        have ha_odd : Odd a := by
          obtain ⟨k, hk⟩ := hx.2.1; refine ⟨(a - 1) / 2, ?_⟩; omega
        refine ⟨by omega, ha_odd, ?_, ?_⟩
        · have hsq := hx.2.2.1; rw [ha, hb] at hsq; push_cast at hsq; linarith
        · have hc := hx.2.2.2; rw [ha, hb] at hc
          rwa [gcls_mul_odd s (show Odd (3 : ℤ) from ⟨1, rfl⟩) ha_odd] at hc
      · intro x1 hx1 x2 hx2 h
        obtain ⟨h1a, h1b⟩ := hdiv3 x1 hx1
        obtain ⟨h2a, h2b⟩ := hdiv3 x2 hx2
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        dsimp only at e1 e2
        ext
        · rw [← Int.mul_ediv_cancel' h1a, ← Int.mul_ediv_cancel' h2a, e1]
        · rw [← Int.mul_ediv_cancel' h1b, ← Int.mul_ediv_cancel' h2b, e2]
      · intro y hy
        rw [mem_thetaSet] at hy
        refine ⟨(3 * y.1, 3 * y.2), ?_, by ext <;> simp⟩
        rw [mem_thetaSet]
        refine ⟨by omega, Odd.mul (show Odd (3 : ℤ) from ⟨1, rfl⟩) hy.2.1, ?_, ?_⟩
        · push_cast; linarith [hy.2.2.1]
        · rw [gcls_mul_odd s (show Odd (3 : ℤ) from ⟨1, rfl⟩) hy.2.1]; exact hy.2.2.2
    · rw [if_neg h3n]
      unfold thetaCount
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hdiv3 x hx
      rw [mem_thetaSet] at hx
      have hsq := hx.2.2.1; rw [ha, hb] at hsq; push_cast at hsq
      have : (n : ℤ) = 3 * (a ^ 2 + 4 * b ^ 2) := by linarith
      apply h3n
      refine ⟨(a ^ 2 + 4 * b ^ 2).toNat, ?_⟩
      zify; rw [Int.toNat_of_nonneg (by nlinarith)]; linarith
  rw [hbij]
  by_cases h3n : 3 ∣ n
  · rw [if_pos h3n, if_pos h3n, PowerSeries.coeff_mk]
    exact CharTwo.add_self_eq_zero _
  · rw [if_neg h3n, if_neg h3n, Nat.cast_zero, add_zero]

lemma int_five_dvd_mul {a b : ℤ} (h : (5 : ℤ) ∣ a * b) : (5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b := by
  have hnat : 5 ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp h
  rcases Nat.prime_five.dvd_mul.mp hnat with h1 | h2
  · left; exact Int.natCast_dvd.mpr h1
  · right; exact Int.natCast_dvd.mpr h2

/-- Exact `ℤ`-level Hecke `T_5` identity on Gauss-class theta counts (Monsky Theorem 3.6):
`thetaCount s r (5 * n) + (if 5 ∣ n then thetaCount s r (n / 5) else 0) =
  thetaCount s (gmul r 1) n + thetaCount s (gmul r (-1)) n`. -/
lemma T5_thetaCount (s : ℕ) (r : ZMod (2 * 2 ^ s)) (n : ℕ) :
    thetaCount s r (5 * n) + (if 5 ∣ n then thetaCount s r (n / 5) else 0) =
      thetaCount s (gmul r 1) n + thetaCount s (gmul r (-1)) n := by
  set S := thetaSet s r (5 * n)
  set Aplus := S.filter fun x => (5 : ℤ) ∣ (x.1 - x.2)
  set Aminus := S.filter fun x => (5 : ℤ) ∣ (x.1 + x.2)
  have hunion : Aplus ∪ Aminus = S := by
    ext x
    simp only [Aplus, Aminus, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hsq := (mem_thetaSet.mp hx).2.2.1
      have h5 : (5 : ℤ) ∣ (x.1 - x.2) * (x.1 + x.2) := by
        refine ⟨(n : ℤ) - x.2 ^ 2, ?_⟩
        push_cast at hsq; linarith
      rcases int_five_dvd_mul h5 with h | h
      · left; exact ⟨hx, h⟩
      · right; exact ⟨hx, h⟩
  have hcard_ie := Finset.card_union_add_card_inter Aplus Aminus
  rw [hunion] at hcard_ie
  -- Bijection 1: Aplus ↔ thetaSet s (gmul r (-1)) n via dividing by (1 + 2i)
  have hcard_plus : Aplus.card = thetaCount s (gmul r (-1)) n := by
    unfold thetaCount
    refine Finset.card_bij
      (fun x _ => if 0 < x.1 + 4 * x.2 then ((x.1 + 4 * x.2) / 5, (x.2 - x.1) / 5)
                  else (-(x.1 + 4 * x.2) / 5, -(x.2 - x.1) / 5)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_thetaSet] at hx
      obtain ⟨⟨hpos, hodd, hsq, hcls⟩, ⟨k, hk⟩⟩ := hx
      have hd1 : (5 : ℤ) ∣ x.1 + 4 * x.2 := ⟨k + x.2, by linarith⟩
      have hd2 : (5 : ℤ) ∣ x.2 - x.1 := ⟨-k, by linarith⟩
      set u := (x.1 + 4 * x.2) / 5
      set v := (x.2 - x.1) / 5
      have hu5 : 5 * u = x.1 + 4 * x.2 := Int.mul_ediv_cancel' hd1
      have hv5 : 5 * v = x.2 - x.1 := Int.mul_ediv_cancel' hd2
      have hsq' : u ^ 2 + 4 * v ^ 2 = (n : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat] at hsq
        have h25 : 25 * (u ^ 2 + 4 * v ^ 2) = 25 * (n : ℤ) := by
          calc 25 * (u ^ 2 + 4 * v ^ 2) = (5 * u) ^ 2 + 4 * (5 * v) ^ 2 := by ring
            _ = (x.1 + 4 * x.2) ^ 2 + 4 * (x.2 - x.1) ^ 2 := by rw [hu5, hv5]
            _ = 5 * (x.1 ^ 2 + 4 * x.2 ^ 2) := by ring
            _ = 5 * (5 * (n : ℤ)) := by rw [hsq]
            _ = 25 * (n : ℤ) := by ring
        linarith
      have hu_odd : Odd u := by obtain ⟨m, hm⟩ := hodd; refine ⟨(u - 1) / 2, ?_⟩; omega
      have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hu_odd; obtain ⟨m, hm⟩ := hu_odd; omega
      have hcls_uv : gcls s u v = gmul r (-1) := by
        have h1 : gcls s (5 * u) (5 * v) = gcls s u v :=
          gcls_mul_odd s (show Odd (5 : ℤ) from ⟨2, rfl⟩) hu_odd
        rw [← h1, hu5, hv5]
        have h2 := gcls_mul_gauss s (b := x.2) hodd (-1)
        rw [hcls] at h2
        convert h2 using 1 <;> ring_nf
      rw [mem_thetaSet]
      by_cases hsign : 0 < x.1 + 4 * x.2
      · rw [if_pos hsign]
        exact ⟨by omega, hu_odd, hsq', hcls_uv⟩
      · rw [if_neg hsign]
        have he1 : -(x.1 + 4 * x.2) / 5 = -u := by omega
        have he2 : -(x.2 - x.1) / 5 = -v := by omega
        rw [he1, he2]
        exact ⟨by omega, hu_odd.neg, by linarith, by rw [gcls_neg s hu_odd]; exact hcls_uv⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_filter, mem_thetaSet] at hx1 hx2
      obtain ⟨⟨hpos1, _, _, _⟩, ⟨k1, hk1⟩⟩ := hx1
      obtain ⟨⟨hpos2, _, _, _⟩, ⟨k2, hk2⟩⟩ := hx2
      have hd11 : 5 * ((x1.1 + 4 * x1.2) / 5) = x1.1 + 4 * x1.2 := Int.mul_ediv_cancel' ⟨k1 + x1.2, by linarith⟩
      have hd12 : 5 * ((x1.2 - x1.1) / 5) = x1.2 - x1.1 := Int.mul_ediv_cancel' ⟨-k1, by linarith⟩
      have hd21 : 5 * ((x2.1 + 4 * x2.2) / 5) = x2.1 + 4 * x2.2 := Int.mul_ediv_cancel' ⟨k2 + x2.2, by linarith⟩
      have hd22 : 5 * ((x2.2 - x2.1) / 5) = x2.2 - x2.1 := Int.mul_ediv_cancel' ⟨-k2, by linarith⟩
      split_ifs at heq with s1 s2 s2
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; ext <;> omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; ext <;> omega
    · intro y hy
      rw [mem_thetaSet] at hy
      obtain ⟨hypos, hyodd, hysq, hycls⟩ := hy
      set a0 := y.1 - 4 * y.2
      set b0 := y.2 + y.1
      have ha0_odd : Odd a0 := by obtain ⟨m, hm⟩ := hyodd; refine ⟨m - 2 * y.2, by omega⟩
      have ha0_ne : a0 ≠ 0 := by intro h0; rw [h0] at ha0_odd; obtain ⟨m, hm⟩ := ha0_odd; omega
      have hcls0 : gcls s a0 b0 = r := by
        have h := gcls_mul_gauss s (b := y.2) hyodd 1
        rw [Int.cast_one, hycls, gmul_assoc, show gmul (-1 : ZMod (2 * 2 ^ s)) 1 = 0 by
          rw [gmul_comm]; exact gmul_neg_self 1, gmul_zero] at h
        have ha : a0 = y.1 - 4 * 1 * y.2 := by dsimp only [a0]; ring
        have hb : b0 = y.2 + 1 * y.1 := by dsimp only [b0]; ring
        rw [ha, hb]; exact h
      by_cases hs : 0 < a0
      · refine ⟨(a0, b0), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_thetaSet]
          have hsq5 : a0 ^ 2 + 4 * b0 ^ 2 = ((5 * n : ℕ) : ℤ) := by
            push_cast; calc a0 ^ 2 + 4 * b0 ^ 2 = 5 * (y.1 ^ 2 + 4 * y.2 ^ 2) := by dsimp only [a0, b0]; ring
              _ = 5 * (n : ℤ) := by rw [hysq]
          refine ⟨⟨hs, ha0_odd, hsq5, hcls0⟩, ⟨-y.2, by omega⟩⟩
        · rw [if_pos (by omega)]; ext <;> omega
      · refine ⟨(-a0, -b0), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_thetaSet]
          have hsq5 : (-a0) ^ 2 + 4 * (-b0) ^ 2 = ((5 * n : ℕ) : ℤ) := by
            push_cast; calc (-a0) ^ 2 + 4 * (-b0) ^ 2 = 5 * (y.1 ^ 2 + 4 * y.2 ^ 2) := by dsimp only [a0, b0]; ring
              _ = 5 * (n : ℤ) := by rw [hysq]
          refine ⟨⟨by omega, ha0_odd.neg, hsq5, by rw [gcls_neg s ha0_odd]; exact hcls0⟩,
            ⟨y.2, by omega⟩⟩
        · rw [if_neg (by omega)]; ext <;> omega
  -- Bijection 2: Aminus ↔ thetaSet s (gmul r 1) n via dividing by (1 - 2i)
  have hcard_minus : Aminus.card = thetaCount s (gmul r 1) n := by
    unfold thetaCount
    refine Finset.card_bij
      (fun x _ => if 0 < x.1 - 4 * x.2 then ((x.1 - 4 * x.2) / 5, (x.2 + x.1) / 5)
                  else (-(x.1 - 4 * x.2) / 5, -(x.2 + x.1) / 5)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_thetaSet] at hx
      obtain ⟨⟨hpos, hodd, hsq, hcls⟩, ⟨k, hk⟩⟩ := hx
      have hd1 : (5 : ℤ) ∣ x.1 - 4 * x.2 := ⟨k - x.2, by linarith⟩
      have hd2 : (5 : ℤ) ∣ x.2 + x.1 := ⟨k, by linarith⟩
      set u := (x.1 - 4 * x.2) / 5
      set v := (x.2 + x.1) / 5
      have hu5 : 5 * u = x.1 - 4 * x.2 := Int.mul_ediv_cancel' hd1
      have hv5 : 5 * v = x.2 + x.1 := Int.mul_ediv_cancel' hd2
      have hsq' : u ^ 2 + 4 * v ^ 2 = (n : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat] at hsq
        have h25 : 25 * (u ^ 2 + 4 * v ^ 2) = 25 * (n : ℤ) := by
          calc 25 * (u ^ 2 + 4 * v ^ 2) = (5 * u) ^ 2 + 4 * (5 * v) ^ 2 := by ring
            _ = (x.1 - 4 * x.2) ^ 2 + 4 * (x.2 + x.1) ^ 2 := by rw [hu5, hv5]
            _ = 5 * (x.1 ^ 2 + 4 * x.2 ^ 2) := by ring
            _ = 5 * (5 * (n : ℤ)) := by rw [hsq]
            _ = 25 * (n : ℤ) := by ring
        linarith
      have hu_odd : Odd u := by obtain ⟨m, hm⟩ := hodd; refine ⟨(u - 1) / 2, ?_⟩; omega
      have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hu_odd; obtain ⟨m, hm⟩ := hu_odd; omega
      have hcls_uv : gcls s u v = gmul r 1 := by
        have h1 : gcls s (5 * u) (5 * v) = gcls s u v :=
          gcls_mul_odd s (show Odd (5 : ℤ) from ⟨2, rfl⟩) hu_odd
        rw [← h1, hu5, hv5]
        have h2 := gcls_mul_gauss s (b := x.2) hodd 1
        rw [hcls] at h2
        convert h2 using 1 <;> ring_nf
      rw [mem_thetaSet]
      by_cases hsign : 0 < x.1 - 4 * x.2
      · rw [if_pos hsign]
        exact ⟨by omega, hu_odd, hsq', hcls_uv⟩
      · rw [if_neg hsign]
        have he1 : -(x.1 - 4 * x.2) / 5 = -u := by omega
        have he2 : -(x.2 + x.1) / 5 = -v := by omega
        rw [he1, he2]
        exact ⟨by omega, hu_odd.neg, by linarith, by rw [gcls_neg s hu_odd]; exact hcls_uv⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_filter, mem_thetaSet] at hx1 hx2
      obtain ⟨⟨hpos1, _, _, _⟩, ⟨k1, hk1⟩⟩ := hx1
      obtain ⟨⟨hpos2, _, _, _⟩, ⟨k2, hk2⟩⟩ := hx2
      have hd11 : 5 * ((x1.1 - 4 * x1.2) / 5) = x1.1 - 4 * x1.2 := Int.mul_ediv_cancel' ⟨k1 - x1.2, by linarith⟩
      have hd12 : 5 * ((x1.2 + x1.1) / 5) = x1.2 + x1.1 := Int.mul_ediv_cancel' ⟨k1, by linarith⟩
      have hd21 : 5 * ((x2.1 - 4 * x2.2) / 5) = x2.1 - 4 * x2.2 := Int.mul_ediv_cancel' ⟨k2 - x2.2, by linarith⟩
      have hd22 : 5 * ((x2.2 + x2.1) / 5) = x2.2 + x2.1 := Int.mul_ediv_cancel' ⟨k2, by linarith⟩
      split_ifs at heq with s1 s2 s2
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; ext <;> omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; ext <;> omega
    · intro y hy
      rw [mem_thetaSet] at hy
      obtain ⟨hypos, hyodd, hysq, hycls⟩ := hy
      set a0 := y.1 + 4 * y.2
      set b0 := y.2 - y.1
      have ha0_odd : Odd a0 := by obtain ⟨m, hm⟩ := hyodd; refine ⟨m + 2 * y.2, by omega⟩
      have ha0_ne : a0 ≠ 0 := by intro h0; rw [h0] at ha0_odd; obtain ⟨m, hm⟩ := ha0_odd; omega
      have hcls0 : gcls s a0 b0 = r := by
        have h := gcls_mul_gauss s (b := y.2) hyodd (-1)
        rw [Int.cast_neg, Int.cast_one, hycls, gmul_assoc, gmul_neg_self 1, gmul_zero] at h
        have ha : a0 = y.1 - 4 * (-1) * y.2 := by dsimp only [a0]; ring
        have hb : b0 = y.2 + (-1) * y.1 := by dsimp only [b0]; ring
        rw [ha, hb]; exact h
      by_cases hs : 0 < a0
      · refine ⟨(a0, b0), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_thetaSet]
          have hsq5 : a0 ^ 2 + 4 * b0 ^ 2 = ((5 * n : ℕ) : ℤ) := by
            push_cast; calc a0 ^ 2 + 4 * b0 ^ 2 = 5 * (y.1 ^ 2 + 4 * y.2 ^ 2) := by dsimp only [a0, b0]; ring
              _ = 5 * (n : ℤ) := by rw [hysq]
          refine ⟨⟨hs, ha0_odd, hsq5, hcls0⟩, ⟨y.2, by omega⟩⟩
        · rw [if_pos (by omega)]; ext <;> omega
      · refine ⟨(-a0, -b0), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_thetaSet]
          have hsq5 : (-a0) ^ 2 + 4 * (-b0) ^ 2 = ((5 * n : ℕ) : ℤ) := by
            push_cast; calc (-a0) ^ 2 + 4 * (-b0) ^ 2 = 5 * (y.1 ^ 2 + 4 * y.2 ^ 2) := by dsimp only [a0, b0]; ring
              _ = 5 * (n : ℤ) := by rw [hysq]
          refine ⟨⟨by omega, ha0_odd.neg, hsq5, by rw [gcls_neg s ha0_odd]; exact hcls0⟩,
            ⟨-y.2, by omega⟩⟩
        · rw [if_neg (by omega)]; ext <;> omega
  -- Bijection 3: Aplus ∩ Aminus ↔ (if 5 ∣ n then thetaSet s r (n/5) else ∅)
  have hcard_inter : (Aplus ∩ Aminus).card = if 5 ∣ n then thetaCount s r (n / 5) else 0 := by
    have hdiv5 : ∀ x ∈ Aplus ∩ Aminus, (5 : ℤ) ∣ x.1 ∧ (5 : ℤ) ∣ x.2 := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨_, ⟨k1, hk1⟩⟩, ⟨_, ⟨k2, hk2⟩⟩⟩ := hx
      have h1 : (5 : ℤ) ∣ 2 * x.1 := ⟨k1 + k2, by linarith⟩
      have h2 : (5 : ℤ) ∣ 2 * x.2 := ⟨k2 - k1, by linarith⟩
      exact ⟨(int_five_dvd_mul h1).resolve_left (by omega),
             (int_five_dvd_mul h2).resolve_left (by omega)⟩
    by_cases h5n : 5 ∣ n
    · rw [if_pos h5n]
      obtain ⟨m, rfl⟩ := h5n
      rw [Nat.mul_div_cancel_left m (by omega)]
      unfold thetaCount
      refine Finset.card_bij (fun x _ => (x.1 / 5, x.2 / 5)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hdiv5 x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
        rw [mem_thetaSet] at hxS ⊢
        rw [ha, hb, Int.mul_ediv_cancel_left a (by omega), Int.mul_ediv_cancel_left b (by omega)]
        have ha_odd : Odd a := by obtain ⟨k, hk⟩ := hxS.2.1; refine ⟨(a - 1) / 2, ?_⟩; omega
        refine ⟨by omega, ha_odd, ?_, ?_⟩
        · have hsq := hxS.2.2.1; rw [ha, hb] at hsq; push_cast at hsq; linarith
        · have hc := hxS.2.2.2; rw [ha, hb] at hc
          rwa [gcls_mul_odd s (show Odd (5 : ℤ) from ⟨2, rfl⟩) ha_odd] at hc
      · intro x1 hx1 x2 hx2 h
        obtain ⟨h1a, h1b⟩ := hdiv5 x1 hx1
        obtain ⟨h2a, h2b⟩ := hdiv5 x2 hx2
        rcases Prod.mk.inj h with ⟨e1, e2⟩
        ext
        · rw [← Int.mul_ediv_cancel' h1a, ← Int.mul_ediv_cancel' h2a, e1]
        · rw [← Int.mul_ediv_cancel' h1b, ← Int.mul_ediv_cancel' h2b, e2]
      · intro y hy
        rw [mem_thetaSet] at hy
        refine ⟨(5 * y.1, 5 * y.2), ?_, by ext <;> simp⟩
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
        have hyS : (5 * y.1, 5 * y.2) ∈ S := by
          rw [mem_thetaSet]
          refine ⟨by omega, Odd.mul (show Odd (5 : ℤ) from ⟨2, rfl⟩) hy.2.1, ?_, ?_⟩
          · push_cast; linarith [hy.2.2.1]
          · rw [gcls_mul_odd s (show Odd (5 : ℤ) from ⟨2, rfl⟩) hy.2.1]; exact hy.2.2.2
        exact ⟨⟨hyS, ⟨y.1 - y.2, by ring⟩⟩, ⟨hyS, ⟨y.1 + y.2, by ring⟩⟩⟩
    · rw [if_neg h5n, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hdiv5 x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
      have hsq := (mem_thetaSet.mp hxS).2.2.1
      rw [ha, hb] at hsq; push_cast at hsq
      apply h5n
      refine ⟨(a ^ 2 + 4 * b ^ 2).toNat, ?_⟩
      zify; rw [Int.toNat_of_nonneg (by nlinarith)]; linarith
  rw [hcard_plus, hcard_minus, hcard_inter] at hcard_ie
  change S.card + (if 5 ∣ n then thetaCount s r (n / 5) else 0) = _
  omega

lemma Tp5_alphaPS (s : ℕ) (r : ZMod (2 * 2 ^ s)) :
    Tp 5 (alphaPS s r) = alphaPS s (gmul r 1) + alphaPS s (gmul r (-1)) := by
  ext n
  simp only [Tp, alphaPS, PowerSeries.coeff_mk, map_add]
  have h := congrArg (Nat.cast : ℕ → ZMod 2) (T5_thetaCount s r n)
  push_cast at h
  by_cases h5 : 5 ∣ n
  · rw [if_pos h5] at h ⊢; exact h
  · rw [if_neg h5] at h ⊢; simpa using h

lemma Tp5_delta_four_q_sq_add_one (s : ℕ) :
    Tp 5 (deltaPS ^ (4 * (2 ^ s) ^ 2 + 1)) = alphaPS s (gpow s (2 ^ s - 1)) := by
  ext n
  rw [Tp, PowerSeries.coeff_mk, alphaPS, PowerSeries.coeff_mk]
  obtain ⟨k1, hk1, hc1⟩ := thetaCount_q_eq_two_mul s (5 * n)
  obtain ⟨k2, hk2, hc2⟩ := thetaCount_q_eq_two_mul s (n / 5)
  have h5 := T5_thetaCount s (2 ^ s : ZMod (2 * 2 ^ s)) n
  have hg1 : gmul (2 ^ s : ZMod (2 * 2 ^ s)) (-1) = gpow s (2 ^ s - 1) := by
    have hq_pos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega)
    have hstep : gpow s (2 ^ s) = gmul (gpow s (2 ^ s - 1)) 1 := by
      have hq_eq : 2 ^ s = (2 ^ s - 1) + 1 := by omega
      exact (show gpow s ((2 ^ s - 1) + 1) = gmul (gpow s (2 ^ s - 1)) 1 from rfl).symm ▸
        congrArg (gpow s) hq_eq
    calc gmul (2 ^ s : ZMod (2 * 2 ^ s)) (-1)
        = gmul (gpow s (2 ^ s)) (-1) := by rw [gpow_q]
      _ = gmul (gmul (gpow s (2 ^ s - 1)) 1) (-1) := by rw [hstep]
      _ = gmul (gpow s (2 ^ s - 1)) (gmul 1 (-1)) := gmul_assoc _ _ _
      _ = gpow s (2 ^ s - 1) := by rw [gmul_neg_self, gmul_zero]
  have hg2 : gmul (2 ^ s : ZMod (2 * 2 ^ s)) 1 = -gpow s (2 ^ s - 1) := by
    rw [← hg1, ← gmul_neg, neg_neg, neg_q_eq_q]
  rw [hg1, hg2, thetaCount_neg] at h5
  rw [← hc1]
  by_cases hd : 5 ∣ n
  · rw [if_pos hd] at h5 ⊢
    rw [← hc2]
    have hdiv : k1 + k2 = thetaCount s (gpow s (2 ^ s - 1)) n := by omega
    rw [← hdiv, Nat.cast_add]
  · rw [if_neg hd] at h5 ⊢
    have hdiv : k1 = thetaCount s (gpow s (2 ^ s - 1)) n := by omega
    rw [hdiv, add_zero]

/-- Chebyshev mod-2 polynomials `U_n` with `U_0 = 0`, `U_1 = X`, `U_{n+2} = X U_{n+1} + U_n`. -/
noncomputable def chebU : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebU (n + 1) + chebU n

lemma chebU_two_mul (n : ℕ) : chebU (2 * n) = (chebU n) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebU]
    | 1 => simp [chebU, pow_two]
    | n + 2 =>
      have h1 : 2 * (n + 2) = (2 * n + 2) + 2 := by omega
      have h2 : 2 * n + 3 = (2 * n + 1) + 2 := by omega
      have h3 : 2 * n + 2 = (2 * n) + 2 := by omega
      have hc : chebU (2 * (n + 2)) =
          Polynomial.X ^ 2 * chebU (2 * n + 2) + chebU (2 * n) := by
        rw [h1, chebU, h2, chebU, h3, chebU]
        have hself : ∀ p : Polynomial (ZMod 2), p + p = 0 := fun p => by
          ext k; simp [CharTwo.add_self_eq_zero]
        set u1 := chebU (2 * n + 1)
        set u0 := chebU (2 * n)
        have hcalc : Polynomial.X * (Polynomial.X * (Polynomial.X * u1 + u0) + u1) +
            (Polynomial.X * u1 + u0) =
            Polynomial.X ^ 2 * (Polynomial.X * u1 + u0) + u0 +
            (Polynomial.X * u1 + Polynomial.X * u1) := by ring
        rw [hcalc, hself, add_zero]
      rw [hc, show 2 * n + 2 = 2 * (n + 1) by omega, ih (n + 1) (by omega), ih n (by omega), chebU]
      have hsq : ∀ p q : Polynomial (ZMod 2), (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q => by
        have hself : ∀ r : Polynomial (ZMod 2), r + r = 0 := fun r => by
          ext k; simp [CharTwo.add_self_eq_zero]
        have : (p + q) ^ 2 = p ^ 2 + q ^ 2 + (p * q + p * q) := by ring
        rw [this, hself, add_zero]
      rw [hsq, mul_pow]

lemma chebU_pow2 (s : ℕ) : chebU (2 ^ s) = Polynomial.X ^ (2 ^ s) := by
  induction s with
  | zero => simp [chebU]
  | succ s ih =>
    rw [pow_succ', chebU_two_mul, ih, ← pow_mul, mul_comm (2 ^ s) 2]

/-- Apply a polynomial `P ∈ (ZMod 2)[X]` to `Tp 5` on a power series `f`. -/
noncomputable def evalTp5 (P : Polynomial (ZMod 2)) (f : PowerSeries (ZMod 2)) :
    PowerSeries (ZMod 2) :=
  ∑ k ∈ P.support, PowerSeries.C (P.coeff k) * (Tp 5)^[k] f

lemma evalTp5_add (P Q : Polynomial (ZMod 2)) (f : PowerSeries (ZMod 2)) :
    evalTp5 (P + Q) f = evalTp5 P f + evalTp5 Q f := by
  have hsum : ∀ (S : Finset ℕ) (R : Polynomial (ZMod 2)), R.support ⊆ S →
      evalTp5 R f = ∑ k ∈ S, PowerSeries.C (R.coeff k) * (Tp 5)^[k] f := by
    intro S R hsub
    unfold evalTp5
    refine Finset.sum_subset hsub fun k _ hk => ?_
    rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul]
  set S := P.support ∪ Q.support
  rw [hsum S (P + Q) Polynomial.support_add, hsum S P Finset.subset_union_left,
    hsum S Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

lemma evalTp5_X_mul (P : Polynomial (ZMod 2)) (f : PowerSeries (ZMod 2)) :
    evalTp5 (Polynomial.X * P) f = Tp 5 (evalTp5 P f) := by
  have hTp_sum : ∀ (S : Finset ℕ) (g : ℕ → PowerSeries (ZMod 2)),
      Tp 5 (∑ k ∈ S, g k) = ∑ k ∈ S, Tp 5 (g k) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => ext n; simp [Tp]
    | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Tp_add, ih]
  unfold evalTp5
  rw [hTp_sum]
  have hC : ∀ (c : ZMod 2) (h : PowerSeries (ZMod 2)),
      Tp 5 (PowerSeries.C c * h) = PowerSeries.C c * Tp 5 h := by
    intro c h; ext n
    simp only [Tp, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    split_ifs <;> ring
  have hsupp : (Polynomial.X * P).support = P.support.image (· + 1) := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_image]
    rcases k with _ | k
    · simp
    · simp [Polynomial.coeff_X_mul]
  rw [hsupp, Finset.sum_image (fun _ _ _ _ h => by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_X_mul, hC, Function.iterate_succ_apply']

lemma evalTp5_X_pow (k : ℕ) (f : PowerSeries (ZMod 2)) :
    evalTp5 (Polynomial.X ^ k) f = (Tp 5)^[k] f := by
  unfold evalTp5
  have hsupp : (Polynomial.X ^ k : Polynomial (ZMod 2)).support = {k} := by
    ext j; simp
  rw [hsupp, Finset.sum_singleton, Polynomial.coeff_X_pow, if_pos rfl, map_one, one_mul]

/-- Monsky Theorem 3.15: for `1 ≤ i ≤ 2^s`, `alphaPS s (gpow s (2^s - i)) = evalTp5 (chebU i) (deltaPS^(4*(2^s)^2 + 1))`. -/
lemma alphaPS_eq_chebU (s : ℕ) : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ s →
    alphaPS s (gpow s (2 ^ s - i)) = evalTp5 (chebU i) (deltaPS ^ (4 * (2 ^ s) ^ 2 + 1)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi1 hiq
    match i with
    | 0 => omega
    | 1 =>
      rw [chebU, show Polynomial.X = Polynomial.X ^ 1 by simp, evalTp5_X_pow,
        Function.iterate_one, Tp5_delta_four_q_sq_add_one]
    | 2 =>
      have hq_ge : 2 ≤ 2 ^ s := hiq
      have h1 := ih 1 (by omega) (by omega) (by omega)
      have hT := congrArg (Tp 5) h1
      rw [Tp5_alphaPS] at hT
      have hg_plus : gmul (gpow s (2 ^ s - 1)) 1 = (2 ^ s : ZMod (2 * 2 ^ s)) := by
        calc gmul (gpow s (2 ^ s - 1)) 1 = gpow s ((2 ^ s - 1) + 1) := rfl
          _ = gpow s (2 ^ s) := congrArg (gpow s) (by omega)
          _ = (2 ^ s : ZMod (2 * 2 ^ s)) := gpow_q s
      have hg_minus : gmul (gpow s (2 ^ s - 1)) (-1) = gpow s (2 ^ s - 2) := by
        have hstep : gpow s (2 ^ s - 1) = gmul (gpow s (2 ^ s - 2)) 1 :=
          congrArg (gpow s) (by omega : 2 ^ s - 1 = (2 ^ s - 2) + 1)
        rw [hstep, gmul_assoc, gmul_neg_self, gmul_zero]
      have halpha_q : alphaPS s (2 ^ s : ZMod (2 * 2 ^ s)) = 0 := by
        ext n
        rw [alphaPS, PowerSeries.coeff_mk, map_zero]
        obtain ⟨k, hk, _⟩ := thetaCount_q_eq_two_mul s n
        rw [hk, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
      rw [hg_plus, hg_minus, halpha_q, zero_add] at hT
      rw [hT, ← evalTp5_X_mul]
      congr 1
      simp [chebU]
    | j + 3 =>
      have hj1 : 1 ≤ j + 1 := by omega
      have hj2 : 1 ≤ j + 2 := by omega
      have h1 := ih (j + 1) (by omega) hj1 (by omega)
      have h2 := ih (j + 2) (by omega) hj2 (by omega)
      have hT := congrArg (Tp 5) h2
      rw [Tp5_alphaPS] at hT
      have hg_plus : gmul (gpow s (2 ^ s - (j + 2))) 1 = gpow s (2 ^ s - (j + 1)) := by
        calc gmul (gpow s (2 ^ s - (j + 2))) 1 = gpow s ((2 ^ s - (j + 2)) + 1) := rfl
          _ = gpow s (2 ^ s - (j + 1)) := congrArg (gpow s) (by omega)
      have hg_minus : gmul (gpow s (2 ^ s - (j + 2))) (-1) = gpow s (2 ^ s - (j + 3)) := by
        have hstep : gpow s (2 ^ s - (j + 2)) = gmul (gpow s (2 ^ s - (j + 3))) 1 :=
          congrArg (gpow s) (by omega : 2 ^ s - (j + 2) = (2 ^ s - (j + 3)) + 1)
        rw [hstep, gmul_assoc, gmul_neg_self, gmul_zero]
      rw [hg_plus, hg_minus] at hT
      rw [chebU, evalTp5_add, evalTp5_X_mul, ← h1, ← h2]
      calc alphaPS s (gpow s (2 ^ s - (j + 3)))
          = (alphaPS s (gpow s (2 ^ s - (j + 1))) + alphaPS s (gpow s (2 ^ s - (j + 3)))) +
              alphaPS s (gpow s (2 ^ s - (j + 1))) := by
            have := charTwo_add_self (alphaPS s (gpow s (2 ^ s - (j + 1))))
            calc alphaPS s (gpow s (2 ^ s - (j + 3)))
                = (alphaPS s (gpow s (2 ^ s - (j + 1))) + alphaPS s (gpow s (2 ^ s - (j + 1)))) +
                    alphaPS s (gpow s (2 ^ s - (j + 3))) := by rw [this, zero_add]
              _ = _ := by ring
        _ = Tp 5 (alphaPS s (gpow s (2 ^ s - (j + 2)))) +
              alphaPS s (gpow s (2 ^ s - (j + 1))) := by rw [hT, ← h2]

/-- Key Monsky identity: `T_5^(2^s) (Δ^(4 * (2^s)^2 + 1)) = Δ`! -/
theorem Tp5_pow2_delta_four_q_sq_add_one (s : ℕ) :
    (Tp 5)^[2 ^ s] (deltaPS ^ (4 * (2 ^ s) ^ 2 + 1)) = deltaPS := by
  have h := alphaPS_eq_chebU s (2 ^ s) (Nat.one_le_pow _ _ (by omega)) (le_refl _)
  rw [Nat.sub_self, gpow, alphaPS_zero, chebU_pow2, evalTp5_X_pow] at h
  exact h.symm


/- ### Section 6: Assembly and proof of `H2` -/

private lemma poly_charTwo_add_self (Q : Polynomial (ZMod 2)) : Q + Q = 0 := by
  ext n; rw [Polynomial.coeff_add, Polynomial.coeff_zero]; exact CharTwo.add_self_eq_zero _

private lemma Tp_iter_zero (p i : ℕ) : (Tp p)^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, Tp_zero]

private lemma Tp_iter_add (p i : ℕ) (f g : PowerSeries (ZMod 2)) :
    (Tp p)^[i] (f + g) = (Tp p)^[i] f + (Tp p)^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Tp_add]

private lemma Tp_iter_smul (p i : ℕ) (c : ZMod 2) (f : PowerSeries (ZMod 2)) :
    (Tp p)^[i] (c • f) = c • (Tp p)^[i] f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Tp_smul]

private lemma Tp_iter_sum {ι : Type*} (p i : ℕ) (s : Finset ι) (f : ι → PowerSeries (ZMod 2)) :
    (Tp p)^[i] (∑ x ∈ s, f x) = ∑ x ∈ s, (Tp p)^[i] (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [Tp_iter_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Tp_iter_add, ih]

private lemma Tp3_iter_Tp5_alphaPS (s : ℕ) :
    ∀ (i : ℕ) (r : ZMod (2 * 2 ^ s)), Tp 3 ((Tp 5)^[i] (alphaPS s r)) = 0 := by
  intro i
  induction i with
  | zero => intro r; exact Tp3_alphaPS s r
  | succ i ih =>
    intro r
    rw [Function.iterate_succ_apply, Tp5_alphaPS, Tp_iter_add, Tp_add, ih, ih, add_zero]

noncomputable def T5Poly (k : ℕ) : Polynomial (ZMod 2) :=
  (Tp5_mem_span_deg_lt k).choose

lemma T5Poly_spec (k : ℕ) :
    (∀ i ∈ (T5Poly k).support, (Odd k ↔ Odd i) ∧ i < k) ∧
    evalDelta (T5Poly k) = Tp 5 (deltaPS ^ k) :=
  (Tp5_mem_span_deg_lt k).choose_spec

noncomputable def T5Map (P : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k) * T5Poly k

lemma evalDelta_T5Map (P : Polynomial (ZMod 2)) :
    evalDelta (T5Map P) = Tp 5 (evalDelta P) := by
  unfold T5Map
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum, map_sum]
  induction P.support using Finset.induction_on with
  | empty => simp [Tp_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Tp_add, ih]
    congr 1
    rw [map_mul, evalDelta_C, (T5Poly_spec k).2, map_mul, evalDelta_C, evalDelta_X_pow,
      ps_C_mul_eq_smul, ps_C_mul_eq_smul, Tp_smul]

lemma T5Map_support_bound {P : Polynomial (ZMod 2)} {B : ℕ}
    (hP : ∀ k ∈ P.support, Odd k ∧ k < B) :
    ∀ i ∈ (T5Map P).support, Odd i ∧ i < B := by
  intro i hi
  rw [Polynomial.mem_support_iff, T5Map, Polynomial.finsetSum_coeff] at hi
  by_contra hbad
  apply hi
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Polynomial.coeff_C_mul]
  by_cases h0 : (T5Poly k).coeff i = 0
  · rw [h0, mul_zero]
  · exfalso
    have hiT : i ∈ (T5Poly k).support := Polynomial.mem_support_iff.mpr h0
    obtain ⟨hpar, hlt⟩ := (T5Poly_spec k).1 i hiT
    obtain ⟨hk_odd, hk_lt⟩ := hP k hk
    exact hbad ⟨hpar.mp hk_odd, lt_trans hlt hk_lt⟩

lemma evalDelta_T5Map_iter (i : ℕ) (P : Polynomial (ZMod 2)) :
    evalDelta ((T5Map)^[i] P) = (Tp 5)^[i] (evalDelta P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalDelta_T5Map, ih]

lemma T5Map_iter_support_bound (i : ℕ) {P : Polynomial (ZMod 2)} {B : ℕ}
    (hP : ∀ k ∈ P.support, Odd k ∧ k < B) :
    ∀ k ∈ ((T5Map)^[i] P).support, Odd k ∧ k < B := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact T5Map_support_bound ih

lemma H2_main (f : PowerSeries (ZMod 2))
    (hf : f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => deltaPS ^ (2 * r + 1)))
    (hT3 : Tp 3 f = 0) (hT5 : Tp 5 f = 0) :
    f = 0 ∨ f = deltaPS := by
  obtain ⟨P, hP_odd, rfl⟩ := (mem_oddSpan_iff f).mp hf
  set s := P.natDegree + 1
  set q := 2 ^ s
  have hq_pos : 0 < q := Nat.pow_pos (by omega)
  have hP_supp : ∀ k ∈ P.support, Odd k ∧ k < 4 * q ^ 2 := by
    intro k hk
    have hkle : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    have hs_gt : P.natDegree < s := Nat.lt_succ_self P.natDegree
    have hltq : s < q := Nat.lt_two_pow_self
    refine ⟨hP_odd k hk, ?_⟩
    have hq1 : 1 ≤ q := hq_pos
    nlinarith
  set v₀ : Polynomial (ZMod 2) := T5Poly (4 * q ^ 2 + 1)
  have hv₀_supp : ∀ k ∈ v₀.support, Odd k ∧ k < 4 * q ^ 2 := by
    intro k hk
    obtain ⟨hpar, hlt⟩ := (T5Poly_spec (4 * q ^ 2 + 1)).1 k hk
    have hk_odd : Odd k := hpar.mp ⟨2 * q ^ 2, by ring⟩
    have hne : k ≠ 4 * q ^ 2 := by obtain ⟨t, rfl⟩ := hk_odd; omega
    exact ⟨hk_odd, by omega⟩
  have hv₀_eval : evalDelta v₀ = alphaPS s (gpow s (q - 1)) := by
    rw [(T5Poly_spec (4 * q ^ 2 + 1)).2, Tp5_delta_four_q_sq_add_one]
  let w : ℕ → Polynomial (ZMod 2) := fun i => (T5Map)^[i] v₀
  have hw_supp : ∀ i : ℕ, ∀ k ∈ (w i).support, Odd k ∧ k < 4 * q ^ 2 := fun i =>
    T5Map_iter_support_bound i hv₀_supp
  have hw_eval : ∀ i : ℕ, evalDelta (w i) = (Tp 5)^[i] (alphaPS s (gpow s (q - 1))) := fun i => by
    dsimp only [w]; rw [evalDelta_T5Map_iter, hv₀_eval]
  have hw_T3 : ∀ i : ℕ, Tp 3 (evalDelta (w i)) = 0 := fun i => by
    rw [hw_eval]; exact Tp3_iter_Tp5_alphaPS s i _
  have hw_eval_delta : ∀ i : ℕ, evalDelta (w i) = (Tp 5)^[i + 1] (deltaPS ^ (4 * q ^ 2 + 1)) :=
    fun i => by
      rw [hw_eval, ← Tp5_delta_four_q_sq_add_one, ← Function.iterate_succ_apply]
  have hw_top : w (q - 1) = Polynomial.X := by
    apply evalDelta_injective
    rw [hw_eval_delta, show q - 1 + 1 = q by omega, Tp5_pow2_delta_four_q_sq_add_one, evalDelta_X]
  have hw_ge_zero : ∀ i : ℕ, q ≤ i → w i = 0 := by
    intro i hi
    apply evalDelta_injective
    rw [hw_eval_delta, map_zero]
    have hsplit : i + 1 = (i - q) + (1 + q) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      Tp5_pow2_delta_four_q_sq_add_one, Tp_deltaPS_prime Nat.prime_five ⟨2, rfl⟩, Tp_iter_zero]
  let linComb : (Fin q → ZMod 2) → Polynomial (ZMod 2) :=
    fun c => ∑ i : Fin q, Polynomial.C (c i) * w i.val
  have hlc_zero : linComb 0 = 0 := by
    dsimp only [linComb]; simp
  have hlc_add : ∀ c₁ c₂ : Fin q → ZMod 2, linComb (c₁ + c₂) = linComb c₁ + linComb c₂ := by
    intro c₁ c₂
    dsimp only [linComb]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, map_add, add_mul]
  have hlc_supp : ∀ c : Fin q → ZMod 2, ∀ k ∈ (linComb c).support, Odd k ∧ k < 4 * q ^ 2 := by
    intro c k hk
    rw [Polynomial.mem_support_iff] at hk
    dsimp only [linComb] at hk
    rw [Polynomial.finsetSum_coeff] at hk
    by_contra hbad
    apply hk
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
    by_cases h0 : (w i.val).coeff k = 0
    · rw [h0, mul_zero]
    · exact absurd (hw_supp i.val k (Polynomial.mem_support_iff.mpr h0)) hbad
  have hlc_eval : ∀ c : Fin q → ZMod 2,
      evalDelta (linComb c) = ∑ i : Fin q, c i • evalDelta (w i.val) := by
    intro c
    dsimp only [linComb]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, evalDelta_C, ps_C_mul_eq_smul]
  have hlc_T3 : ∀ c : Fin q → ZMod 2, Tp 3 (evalDelta (linComb c)) = 0 := by
    intro c
    rw [hlc_eval]
    have hsum : ∀ (S : Finset (Fin q)),
        Tp 3 (∑ i ∈ S, c i • evalDelta (w i.val)) = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [Tp_zero]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Tp_add, Tp_smul, hw_T3, smul_zero, zero_add, ih]
    exact hsum Finset.univ
  have hlc_inj : Function.Injective linComb := by
    intro c₁ c₂ heq
    set c := c₁ + c₂
    have hlc0 : linComb c = 0 := by
      rw [hlc_add, heq, poly_charTwo_add_self]
    have hc0 : c = 0 := by
      by_contra hne
      have hne_set : (Finset.univ.filter fun i : Fin q => c i ≠ 0).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne
        funext i
        by_contra hci
        have : i ∈ Finset.univ.filter fun i : Fin q => c i ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        rw [hemp] at this
        exact Finset.notMem_empty i this
      set r := (Finset.univ.filter fun i : Fin q => c i ≠ 0).min' hne_set
      have hr_mem : r ∈ Finset.univ.filter fun i : Fin q => c i ≠ 0 := Finset.min'_mem _ hne_set
      have hr_ne : c r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
      have hr_eq1 : c r = 1 := by
        have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact hz2 _ hr_ne
      have hr_min : ∀ i : Fin q, i < r → c i = 0 := by
        intro i hi
        by_contra hci
        have hle : r ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
        exact not_le_of_gt hi hle
      have hT := congrArg (fun g => (Tp 5)^[q - 1 - r.val] g) (congrArg evalDelta hlc0)
      rw [map_zero, Tp_iter_zero, hlc_eval, Tp_iter_sum] at hT
      have hterm : ∀ i : Fin q,
          (Tp 5)^[q - 1 - r.val] (c i • evalDelta (w i.val)) =
            c i • evalDelta (w (q - 1 - r.val + i.val)) := fun i => by
        rw [Tp_iter_smul, hw_eval, hw_eval, ← Function.iterate_add_apply]
      simp_rw [hterm] at hT
      rw [Finset.sum_eq_single r] at hT
      · rw [hr_eq1, one_smul, show q - 1 - r.val + r.val = q - 1 by omega, hw_top, evalDelta_X] at hT
        have h1 := congrArg (PowerSeries.coeff 1) hT
        rw [coeff_deltaPS_one, map_zero] at h1
        exact one_ne_zero h1
      · intro i _ hir
        by_cases hlt : i < r
        · rw [hr_min i hlt, zero_smul]
        · have hgt : r.val < i.val := by
            have hle : r ≤ i := not_lt.mp hlt
            exact lt_of_le_of_ne hle (Ne.symm (fun h => hir (Fin.ext h)))
          rw [hw_ge_zero _ (by omega), map_zero, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    funext i
    have hi := congrFun hc0 i
    dsimp only [c] at hi
    rw [Pi.add_apply, Pi.zero_apply] at hi
    calc c₁ i = c₁ i + (c₂ i + c₂ i) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (c₁ i + c₂ i) + c₂ i := by ring
      _ = c₂ i := by rw [hi, zero_add]
  set DI : Finset (Polynomial (ZMod 2)) := Finset.univ.image linComb
  have hDI_card : DI.card = 2 ^ q := by
    rw [Finset.card_image_of_injective _ hlc_inj, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  set S : Finset (Polynomial (ZMod 2)) := DI ∪ DI.image (fun Q => Q + P)
  have hS_card : S.card ≤ 2 ^ q := by
    apply card_kerT3_bound s S
    · intro Q₁ hQ₁ Q₂ hQ₂
      rcases Finset.mem_union.mp hQ₁ with h1 | h1 <;>
      rcases Finset.mem_union.mp hQ₂ with h2 | h2
      · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c₁ + c₂, Finset.mem_univ _, hlc_add c₁ c₂⟩)
      · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hR₂
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨linComb (c₁ + c₂),
          Finset.mem_image.mpr ⟨c₁ + c₂, Finset.mem_univ _, rfl⟩, ?_⟩)
        rw [hlc_add]; ring
      · obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hR₁
        obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp h2
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨linComb (c₁ + c₂),
          Finset.mem_image.mpr ⟨c₁ + c₂, Finset.mem_univ _, rfl⟩, ?_⟩)
        rw [hlc_add]; ring
      · obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hR₁
        obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hR₂
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c₁ + c₂, Finset.mem_univ _, ?_⟩)
        rw [hlc_add]
        calc linComb c₁ + linComb c₂ = linComb c₁ + linComb c₂ + (P + P) := by
              rw [poly_charTwo_add_self, add_zero]
          _ = linComb c₁ + P + (linComb c₂ + P) := by ring
    · intro Q hQ k hk
      rcases Finset.mem_union.mp hQ with hQ1 | hQ2
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ1
        exact (hlc_supp c k hk).1
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ2
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR
        rcases Finset.mem_union.mp (Polynomial.support_add hk) with h1 | h2
        · exact (hlc_supp c k h1).1
        · exact (hP_supp k h2).1
    · intro Q hQ k hk
      rcases Finset.mem_union.mp hQ with hQ1 | hQ2
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ1
        exact (hlc_supp c k hk).2
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ2
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR
        rcases Finset.mem_union.mp (Polynomial.support_add hk) with h1 | h2
        · exact (hlc_supp c k h1).2
        · exact (hP_supp k h2).2
    · intro Q hQ
      apply evalDelta_injective
      rw [evalDelta_T3Map, map_zero]
      rcases Finset.mem_union.mp hQ with hQ1 | hQ2
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ1
        exact hlc_T3 c
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ2
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR
        rw [map_add, Tp_add, hlc_T3 c, hT3, add_zero]
  have hDI_eq_S : DI = S :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hDI_card]; exact hS_card)
  have hP_mem_DI : P ∈ DI := by
    rw [hDI_eq_S]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, ?_, zero_add P⟩)
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hlc_zero⟩
  obtain ⟨c, _, hcP⟩ := Finset.mem_image.mp hP_mem_DI
  -- Apply `T_5` to `P = linComb c` using `Tp 5 (evalDelta P) = 0`
  let c' : Fin q → ZMod 2 := fun j => if hj : 0 < j.val then c ⟨j.val - 1, by omega⟩ else 0
  have hlc'_eval : evalDelta (linComb c') = Tp 5 (evalDelta P) := by
    rw [← hcP, hlc_eval, hlc_eval, ← Function.iterate_one (Tp 5), Tp_iter_sum]
    have hstep : ∀ i : Fin q,
        (Tp 5)^[1] (c i • evalDelta (w i.val)) = c i • evalDelta (w (i.val + 1)) := fun i => by
      rw [Tp_iter_smul, Function.iterate_one, hw_eval, hw_eval, Function.iterate_succ_apply']
    simp_rw [hstep]
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin q => 0 < j.val) (s := Finset.univ)]
    · symm
      rw [← Finset.sum_filter_of_ne (p := fun i : Fin q => i.val + 1 < q) (s := Finset.univ)]
      · refine Finset.sum_nbij'
          (fun i => if hi : i.val + 1 < q then ⟨i.val + 1, hi⟩ else ⟨0, hq_pos⟩)
          (fun j => ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          have hlt : i.val + 1 < q := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hlt]; omega
        · intro j hj
          have hpos : 0 < j.val := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro i hi
          have hlt : i.val + 1 < q := (Finset.mem_filter.mp hi).2
          ext; simp [dif_pos hlt]
        · intro j hj
          have hpos : 0 < j.val := (Finset.mem_filter.mp hj).2
          have hlt : j.val - 1 + 1 < q := by omega
          ext; simp [dif_pos hlt]; omega
        · intro i hi
          have hlt : i.val + 1 < q := (Finset.mem_filter.mp hi).2
          simp only [dif_pos hlt, c']
          rw [dif_pos (by omega : 0 < i.val + 1)]
          congr 2
      · intro i _ hne
        by_contra hnot
        have hge : q ≤ i.val + 1 := not_lt.mp hnot
        rw [hw_ge_zero _ hge, map_zero, smul_zero] at hne
        exact hne rfl
    · intro j _ hne
      by_contra hnot
      dsimp only [c'] at hne
      rw [dif_neg hnot, zero_smul] at hne
      exact hne rfl
  rw [hT5] at hlc'_eval
  have hc'_zero : c' = 0 := hlc_inj (evalDelta_injective (by rw [hlc'_eval, hlc_zero, map_zero]))
  have hc_lt : ∀ i : Fin q, i.val + 1 < q → c i = 0 := by
    intro i hi
    have h0 := congrFun hc'_zero ⟨i.val + 1, hi⟩
    simp only [c', Pi.zero_apply, dif_pos (by omega : 0 < i.val + 1)] at h0
    have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin q) = i := by ext; simp
    rw [heq] at h0
    exact h0
  set top : Fin q := ⟨q - 1, by omega⟩
  have hP_top : P = Polynomial.C (c top) * Polynomial.X := by
    rw [← hcP]
    dsimp only [linComb]
    rw [Finset.sum_eq_single top]
    · rw [show top.val = q - 1 from rfl, hw_top]
    · intro i _ hne
      have hlt : i.val + 1 < q := by
        have : i.val ≠ q - 1 := fun h => hne (Fin.ext h)
        omega
      rw [hc_lt i hlt, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ top) hnot
  have hctop : c top = 0 ∨ c top = 1 := by
    generalize c top = x
    fin_cases x
    · left; rfl
    · right; rfl
  rcases hctop with h0 | h1
  · left; rw [hP_top, h0, map_zero, zero_mul, map_zero]
  · right; rw [hP_top, h1, map_one, one_mul, evalDelta_X]

end OMA.Proof_PartitionParity_H2

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1_H1_R1.H2 := by
  intro f hf hT3 hT5
  have hD : (PowerSeries.mk fun i : ℕ =>
      @ite (ZMod 2) (∃ j : ℕ, Odd j ∧ i = j ^ 2) (Classical.propDecidable _) 1 0) =
      OMA.Proof_PartitionParity_H2.deltaPS := by
    ext i
    rw [PowerSeries.coeff_mk, OMA.Proof_PartitionParity_H2.coeff_deltaPS]
  have h3 : OMA.Proof_PartitionParity_H2.Tp 3 f = 0 := by
    rw [← hT3]
    ext n
    simp only [OMA.Proof_PartitionParity_H2.Tp, PowerSeries.coeff_mk]
  have h5 : OMA.Proof_PartitionParity_H2.Tp 5 f = 0 := by
    rw [← hT5]
    ext n
    simp only [OMA.Proof_PartitionParity_H2.Tp, PowerSeries.coeff_mk]
  rw [hD] at hf ⊢
  exact OMA.Proof_PartitionParity_H2.H2_main f hf h3 h5
