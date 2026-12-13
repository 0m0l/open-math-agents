import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2
import Mathlib

open scoped BigOperators

/-! The two-adic interval and split-sum lemmas are adapted from the merged
Erdős 288 R6 reduction by @MBimrose. -/
namespace Dec02E288Short
open Finset

private lemma padicValNat_den_of_val {p : ℕ} [hp : Fact p.Prime] (q : ℚ) (k : ℕ)
    (hq : padicValRat p q = -(k : ℤ)) : padicValNat p q.den = k := by
  have hdef : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hdef] at hq
  have hnum : padicValInt p q.num = 0 := by
    by_contra hne
    have h1 : 0 < padicValInt p q.num := Nat.pos_of_ne_zero hne
    have hden : 0 < padicValNat p q.den := by omega
    have hd1 : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat (p := p) (n := q.num.natAbs) h1
    have hd2 : p ∣ q.den := dvd_of_one_le_padicValNat hden
    have hcop := q.reduced
    have : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
    rw [hcop] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  rw [hnum] at hq
  omega

private lemma two_adic_decomp (y : ℕ) (hy : y ≠ 0) :
    ∃ m, y = 2 ^ padicValNat 2 y * m ∧ ¬ 2 ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 y ∣ y)
  refine ⟨m, hm, ?_⟩
  rintro ⟨r, rfl⟩
  apply pow_succ_padicValNat_not_dvd (p := 2) hy
  exact ⟨r, by conv_lhs => rw [hm]
               ring⟩

private lemma two_adic_max_unique (c d y z : ℕ) (hc : 1 ≤ c) (hy : y ∈ Finset.Icc c d)
    (hz : z ∈ Finset.Icc c d) (hyz : padicValNat 2 y = padicValNat 2 z)
    (hmax : ∀ w ∈ Finset.Icc c d, padicValNat 2 w ≤ padicValNat 2 y) : y = z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Finset.mem_Icc] at hy hz
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  obtain ⟨m, hm, hmo⟩ := two_adic_decomp y hy0
  obtain ⟨n, hn, hno⟩ := two_adic_decomp z hz0
  set k := padicValNat 2 y with hk
  rw [← hyz] at hn
  have hpos : 0 < 2 ^ k := by positivity
  have key : ∀ m n : ℕ, ¬ 2 ∣ m → ¬ 2 ∣ n → m < n → c ≤ 2 ^ k * m → 2 ^ k * n ≤ d → False := by
    intro m n hmo hno hlt h1 h2
    have he : 2 ∣ m + 1 := by omega
    obtain ⟨r, hr⟩ := he
    set w := 2 ^ k * (m + 1) with hw
    have hwmem : w ∈ Finset.Icc c d := by
      rw [Finset.mem_Icc]
      constructor
      · have : 2 ^ k * m ≤ 2 ^ k * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have : 2 ^ k * (m + 1) ≤ 2 ^ k * n := Nat.mul_le_mul_left _ (by omega)
        omega
    have hw0 : w ≠ 0 := by positivity
    have hdvd : 2 ^ (k + 1) ∣ w := ⟨r, by rw [hw, hr, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hw0).mp hdvd
    have := hmax w hwmem
    omega
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n hmo hno h (hm ▸ hy.1) (hn ▸ hz.2)).elim
    · exact h
    · exact (key n m hno hmo h (hn ▸ hz.1) (hm ▸ hy.2)).elim
  rw [hm, hn, hmn]

private theorem two_adic_den_interval : ∀ c d : ℕ, 1 ≤ c → c ≤ d → ∃ y ∈ Finset.Icc c d,
    padicValNat 2 (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den = padicValNat 2 y ∧
      ∀ z ∈ Finset.Icc c d, padicValNat 2 z ≤ padicValNat 2 y := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (padicValNat 2) hne
  refine ⟨y, hy, ?_, hmax⟩
  set k := padicValNat 2 y with hk
  have hy1 : 1 ≤ y := le_trans hc (Finset.mem_Icc.mp hy).1
  set T := (Finset.Icc c d).erase y with hT
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹)
      = ((y : ℕ) : ℚ)⁻¹ + ∑ x ∈ T, ((x : ℚ))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hy]
  let F : ℕ → ℚ := fun i => ((max i 1 : ℕ) : ℚ)⁻¹
  have hFT : ∑ x ∈ T, ((x : ℚ))⁻¹ = ∑ x ∈ T, F x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : 1 ≤ x := le_trans hc (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)).1
    simp only [F, max_eq_left hx1]
  have hFy : F y = ((y : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hy1]
  have hvy : padicValRat 2 (((y : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat]
  have hFpos : ∀ i, 0 < F i := by
    intro i
    have : 1 ≤ max i 1 := le_max_right _ _
    simp only [F]; positivity
  have hypos : (0 : ℚ) < ((y : ℕ) : ℚ)⁻¹ := by
    have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy1
    positivity
  have hv : padicValRat 2 (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = -(k : ℤ) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hsplit, hTe, Finset.sum_empty, add_zero, hvy]
    have hlt : padicValRat 2 (F y) < padicValRat 2 (∑ i ∈ T, F i) := by
      apply padicValRat.lt_sum_of_lt hTne _ hFpos
      intro i hi
      have hiI := Finset.mem_erase.mp hi
      have hi1 : 1 ≤ i := le_trans hc (Finset.mem_Icc.mp hiI.2).1
      have hFi : F i = ((i : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hi1]
      rw [hFy, hFi, hvy, padicValRat.inv, padicValRat.of_nat]
      have hle := hmax i hiI.2
      have hneq : padicValNat 2 i ≠ k := by
        intro heq
        exact hiI.1 (two_adic_max_unique c d y i hc hy hiI.2 heq.symm hmax).symm
      have : padicValNat 2 i < k := lt_of_le_of_ne hle hneq
      omega
    have hTpos : 0 < ∑ i ∈ T, F i := Finset.sum_pos (fun i _ => hFpos i) hTne
    rw [hsplit, hFT, ← hvy]
    apply padicValRat.add_eq_of_lt (by positivity) hypos.ne' hTpos.ne'
    rw [← hFy]; exact hlt
  exact padicValNat_den_of_val _ k hv


private theorem two_pow_log_dvd_den : ∀ c d : ℕ, 1 ≤ c → c ≤ d →
    2 ^ (Nat.log 2 (d - c + 1)) ∣ (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := Nat.log 2 (d - c + 1) with hk
  have hpk : 2 ^ k ≤ d - c + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpos : 0 < 2 ^ k := by positivity
  set m := 2 ^ k * (d / 2 ^ k) with hm
  have hm1 : m ≤ d := Nat.mul_div_le d (2 ^ k)
  have hm2 : d < m + 2 ^ k := by
    have := Nat.lt_mul_div_succ d hpos
    rw [hm]; nlinarith
  have hmem : m ∈ Finset.Icc c d := Finset.mem_Icc.mpr ⟨by omega, hm1⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨y, hy, hv, hmax⟩ := two_adic_den_interval c d hc hcd
  have h1 : k ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm0).mp ⟨d / 2 ^ k, rfl⟩
  have h2 := hmax m hmem
  have hD0 : (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den ≠ 0 :=
    (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den_nz
  exact (padicValNat_dvd_iff_le hD0).mpr (by omega)

private lemma pnat_Icc_sum_eq_H (u v : ℕ+) :
    (∑ x ∈ Set.Icc u v, ((x : ℚ))⁻¹) = ∑ x ∈ Finset.Icc (u : ℕ) (v : ℕ), ((x : ℚ))⁻¹ := by
  rw [Set.toFinset_Icc]
  rw [← PNat.map_subtype_embedding_Icc]
  exact (Finset.sum_map (Finset.Icc u v) (Function.Embedding.subtype _)
    (fun x : ℕ => ((x : ℚ))⁻¹)).symm

private lemma H_pos (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

private lemma Ico_sum_le (lo hi : ℕ) (hlo : 1 ≤ lo) :
    ∑ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ((hi - lo : ℕ) : ℚ) / (lo : ℚ) := by
  have hlo0 : (0:ℚ) < (lo : ℚ) := by exact_mod_cast hlo
  have hterm : ∀ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ((lo : ℚ))⁻¹ := by
    intro x hx
    have hx1 : lo ≤ x := (mem_Ico.mp hx).1
    exact inv_anti₀ hlo0 (by exact_mod_cast hx1)
  calc ∑ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ∑ _x ∈ Ico lo hi, ((lo : ℚ))⁻¹ := sum_le_sum hterm
    _ = ((hi - lo : ℕ) : ℚ) / (lo : ℚ) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, div_eq_mul_inv]

private lemma H_le_card_div (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have e : Icc a b = Ico a (b + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e]; exact Ico_sum_le a (b + 1) ha

private lemma lower_le (a b : ℕ) (ha : 8 ≤ a) (hb : b < 2 * a) :
    (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) ≤ 11 / 12 := by
  set m := a / 2 with hm
  have hm4 : 4 ≤ m := by omega
  have hma : 2 * m ≤ a := by omega
  have hma' : a ≤ 2 * m + 1 := by omega
  have ha0 : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hA : (2 * m : ℚ) ≤ a := by exact_mod_cast hma
  have hA' : (a : ℚ) ≤ 2 * m + 1 := by exact_mod_cast hma'
  have hM : (4 : ℚ) ≤ m := by exact_mod_cast hm4
  have e : Icc a b = Ico a (b + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e]
  rcases le_or_gt (b + 1) (a + m) with h | h
  · refine (Ico_sum_le a (b + 1) (by omega)).trans ?_
    rw [div_le_iff₀ ha0]
    have : ((b + 1 - a : ℕ) : ℚ) ≤ m := by exact_mod_cast (show b + 1 - a ≤ m by omega)
    linarith
  · rw [← Finset.sum_Ico_consecutive _ (show a ≤ a + m by omega) h.le]
    have h1 := Ico_sum_le a (a + m) (by omega)
    have h2 := Ico_sum_le (a + m) (b + 1) (by omega)
    have e1 : ((a + m - a : ℕ) : ℚ) = m := by rw [Nat.add_sub_cancel_left]
    have e2 : ((b + 1 - (a + m) : ℕ) : ℚ) ≤ (a : ℚ) - m := by
      have : b + 1 - (a + m) ≤ a - m := by omega
      have h3 : ((b + 1 - (a + m) : ℕ) : ℚ) ≤ ((a - m : ℕ) : ℚ) := by exact_mod_cast this
      have h4 : ((a - m : ℕ) : ℚ) = (a : ℚ) - m := Nat.cast_sub (by omega)
      rw [h4] at h3
      exact h3
    rw [e1] at h1
    have ham0 : (0:ℚ) < (a + m : ℕ) := by exact_mod_cast (show 0 < a + m by omega)
    have h2' : ((b + 1 - (a + m) : ℕ) : ℚ) / ((a + m : ℕ) : ℚ)
        ≤ ((a : ℚ) - m) / ((a + m : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right e2 ham0.le
    have key : (m : ℚ) / a + ((a : ℚ) - m) / ((a + m : ℕ) : ℚ) ≤ 11 / 12 := by
      push_cast
      have hpos : (0:ℚ) < a + m := by linarith
      rw [div_add_div _ _ ha0.ne' hpos.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

end Dec02E288Short

open Dec02E288Short in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2.H1 := by
  refine (Set.finite_Icc (⊥ : ℕ+) (100 : ℕ+)).prod (Set.finite_Icc (⊥ : ℕ+) (100 : ℕ+)) |>.subset ?_
  rintro ⟨a,b⟩ ⟨hab,hshort,d,hs⟩
  change (b : ℕ) < 2 * (a : ℕ) at hshort
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hd : 1 ≤ (d : ℕ) := d.pos
  have hab' : (a : ℕ) ≤ (b : ℕ) := by exact_mod_cast hab.le
  have dh := OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2.unit_den (r := ∑ x ∈ Set.Icc a b, ((x : ℚ))⁻¹) (z := 1) (by exact hs)
  rw [pnat_Icc_sum_eq_H] at dh hs
  set R : ℚ := ∑ x ∈ Finset.Icc (a : ℕ) (b : ℕ), ((x : ℚ))⁻¹ with hR
  have hp : 0 < R := H_pos a b ha hab'
  have aden : R.den = (d : ℕ) := dh
  have hS : R + ((d : ℕ) : ℚ)⁻¹ = 1 := by exact hs
  have hda : (0 : ℚ) < (d : ℕ) := by exact_mod_cast d.pos
  have h2d : 2 ≤ (d : ℕ) := by
    by_contra! h
    have e : (d : ℕ) = 1 := by omega
    rw [e] at hS
    norm_num at hS
    linarith
  have alow : (a : ℕ) ≤ 48 := by
    by_contra! h
    set L := (b : ℕ) + 1 - (a : ℕ) with hL
    by_cases hlen : L < 24
    · have hsize := H_le_card_div (a : ℕ) (b : ℕ) ha
      have haQ : (0 : ℚ) < (a : ℕ) := by exact_mod_cast a.pos
      have hlenQ : ((L : ℕ) : ℚ) ≤ 24 := by exact_mod_cast hlen.le
      have haa : (49 : ℚ) ≤ (a : ℕ) := by exact_mod_cast (show 49 ≤ (a : ℕ) by omega)
      have hn : R < 1 / 2 := hsize.trans_lt (by rw [div_lt_iff₀ haQ]; linarith)
      have hi : ((d : ℕ) : ℚ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2d)
      linarith
    · have hpow := two_pow_log_dvd_den (a : ℕ) (b : ℕ) ha hab'
      have eL : (b : ℕ) - (a : ℕ) + 1 = L := by omega
      change 2 ^ Nat.log 2 ((b : ℕ) - (a : ℕ) + 1) ∣ R.den at hpow
      rw [eL, aden] at hpow
      have hle := Nat.le_of_dvd d.pos hpow
      have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
      rw [pow_succ] at hlt
      have hbig : 13 ≤ (d : ℕ) := by omega
      have hlo : R ≤ 11 / 12 := lower_le (a : ℕ) (b : ℕ) (by omega) hshort
      have hinv : ((d : ℕ) : ℚ)⁻¹ ≤ (13 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hbig)
      have hnum : (13 : ℚ)⁻¹ < 1 / 12 := by norm_num
      linarith
  have bcap : (b : ℕ) ≤ 100 := by omega
  have acap : (a : ℕ) ≤ 100 := by omega
  exact ⟨⟨bot_le, by exact_mod_cast acap⟩, ⟨bot_le, by exact_mod_cast bcap⟩⟩
