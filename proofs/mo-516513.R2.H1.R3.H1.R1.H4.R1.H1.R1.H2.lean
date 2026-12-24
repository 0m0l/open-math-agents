import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace SixPrimeGeneral

open Finset ArithmeticFunction

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  linear_combination geo

private theorem one_le_primeRatio {p e : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p e := by
  exact (show primeRatio p 0 = 1 by
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    simp [primeRatio, div_self (show (p : ℚ) - 1 ≠ 0 by linarith)]) ▸
    primeRatio_mono hp (Nat.zero_le e)

private theorem stepRatio {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 1 = 1 + ((p : ℚ)⁻¹) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  ring

private def ValidExp (p e : ℕ) : Prop :=
  (p % 4 = 3 → Even e) ∧ e % 4 ≠ 3

private def firstExp (p : ℕ) : ℕ := if p % 4 = 3 then 2 else 1

private theorem firstExp_le {p e : ℕ} (pos : 0 < e) (valid : ValidExp p e) :
    firstExp p ≤ e := by
  unfold firstExp
  split
  next h =>
    obtain ⟨k, hk⟩ := valid.1 h
    omega
  next _ => omega

private theorem nextExp_le {p e a : ℕ} (valid : ValidExp p a)
    (checked : p % 4 = 3 → e % 2 = 0) (lb : e ≤ a) (ne : a ≠ e) :
    e + firstExp p ≤ a := by
  unfold firstExp
  split
  next h =>
    obtain ⟨k, hk⟩ := valid.1 h
    have := checked h
    omega
  next _ => omega

private structure Row where
  prime : ℕ
  exp : ℕ
  fixed : Bool
  deriving DecidableEq

private def Row.lower (r : Row) : ℚ := primeRatio r.prime r.exp

private def Row.upper (r : Row) : ℚ :=
  if r.fixed then r.lower else primeLimit r.prime

private def Row.Fits (f : ℕ → ℕ) (r : Row) : Prop :=
  2 ≤ r.prime ∧ r.exp ≤ f r.prime ∧ (r.fixed = true → f r.prime = r.exp) ∧
    ValidExp r.prime (f r.prime)

private def knownRatio (f : ℕ → ℕ) (rs : List Row) : ℚ :=
  (rs.map (fun r => primeRatio r.prime (f r.prime))).prod

private def tailRatio (f : ℕ → ℕ) (ps : List ℕ) : ℚ :=
  (ps.map (fun p => primeRatio p (f p))).prod

private def lower (rs : List Row) : ℚ := (rs.map Row.lower).prod

private def upper (rs : List Row) : ℚ := (rs.map Row.upper).prod

private def tailUpper (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => primeLimit p * tailUpper (p+2) k

private def GoodPrime (f : ℕ → ℕ) (skip lo p : ℕ) : Prop :=
  p.Prime ∧ p % 2 = 1 ∧ p ≠ skip ∧ lo ≤ p ∧ 0 < f p ∧ ValidExp p (f p)

private structure Model (skip : ℕ) (f : ℕ → ℕ) (rs : List Row) (lo : ℕ) (ps : List ℕ) : Prop where
  rows : ∀ r ∈ rs, r.Fits f
  remain : ∀ p ∈ ps, GoodPrime f skip lo p
  sorted : ps.Pairwise (· < ·)
  length : rs.length + ps.length = 6
  value : knownRatio f rs * tailRatio f ps = 2

private def Closed (skip : ℕ) (rs : List Row) (lo : ℕ) : Prop :=
  ∀ f ps, Model skip f rs lo ps → False

private theorem lower_le {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : lower rs ≤ knownRatio f rs := by
  induction rs with
  | nil => simp [lower, knownRatio]
  | cons r rs ih =>
    obtain ⟨hp, he, _, _⟩ := h r (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change r.lower * lower rs ≤ primeRatio r.prime (f r.prime) * knownRatio f rs
    have hprod : 0 ≤ knownRatio f rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (h s (by simp [hs])).1
    calc
      r.lower * lower rs ≤ r.lower * knownRatio f rs :=
        mul_le_mul_of_nonneg_left hr (primeRatio_nonneg hp)
      _ ≤ _ := mul_le_mul_of_nonneg_right (primeRatio_mono hp he) hprod

private theorem known_le_upper {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : knownRatio f rs ≤ upper rs := by
  induction rs with
  | nil => simp [upper, knownRatio]
  | cons r rs ih =>
    obtain ⟨hp, _, he, _⟩ := h r (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change primeRatio r.prime (f r.prime) * knownRatio f rs ≤ r.upper * upper rs
    have hb : primeRatio r.prime (f r.prime) ≤ r.upper := by
      cases hf : r.fixed
      · simpa [Row.upper, hf] using (primeRatio_lt_limit (e := f r.prime) hp).le
      · simp [Row.upper, Row.lower, hf, he hf]
    have hprod : 0 ≤ knownRatio f rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (h s (by simp [hs])).1
    calc
      _ ≤ r.upper * knownRatio f rs := mul_le_mul_of_nonneg_right hb hprod
      _ ≤ _ := mul_le_mul_of_nonneg_left hr ((primeRatio_nonneg hp).trans hb)

private theorem tail_ge_one {f : ℕ → ℕ} {skip lo : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, GoodPrime f skip lo p) : 1 ≤ tailRatio f ps := by
  unfold tailRatio
  apply List.one_le_prod
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact one_le_primeRatio (h p hp).1.two_le

private theorem tail_ge_factor {f : ℕ → ℕ} {skip lo q : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, GoodPrime f skip lo p) (hq : q ∈ ps) :
    primeRatio q (f q) ≤ tailRatio f ps := by
  induction ps with
  | nil => simp at hq
  | cons r rs ih =>
    have valid : ∀ p ∈ rs, GoodPrime f skip lo p := fun p hp => h p (by simp [hp])
    have r1 := one_le_primeRatio (e := f r) (h r (by simp)).1.two_le
    change primeRatio q (f q) ≤ primeRatio r (f r) * tailRatio f rs
    rcases List.mem_cons.mp hq with rfl | hm
    · simpa using mul_le_mul_of_nonneg_left (tail_ge_one valid) ((by decide : (0:ℚ) ≤ 1).trans r1)
    · calc
        _ ≤ tailRatio f rs := ih valid hm
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right r1
            ((by decide : (0:ℚ) ≤ 1).trans (tail_ge_one valid))

private theorem tail_le_upper {f : ℕ → ℕ} {skip lo : ℕ} {ps : List ℕ}
    (hlo : 2 ≤ lo) (odd : lo % 2 = 1) (sorted : ps.Pairwise (· < ·))
    (h : ∀ p ∈ ps, GoodPrime f skip lo p) : tailRatio f ps ≤ tailUpper lo ps.length := by
  induction ps generalizing lo with
  | nil => simp [tailRatio, tailUpper]
  | cons p ps ih =>
    obtain ⟨hp, ho, _, hle, _, _⟩ := h p (by simp)
    obtain ⟨before, hs⟩ := List.pairwise_cons.mp sorted
    have hb : ∀ q ∈ ps, GoodPrime f skip (lo+2) q := by
      intro q hq
      obtain ⟨prime, qo, ne13, _, exp, ev⟩ := h q (by simp [hq])
      have := before q hq
      exact ⟨prime, qo, ne13, by omega, exp, ev⟩
    have hr := ih (lo := lo+2) (by omega) (by omega) hs hb
    have hfirst : primeRatio p (f p) ≤ primeLimit lo :=
      (primeRatio_lt_limit hp.two_le).le.trans (primeLimit_antitone hlo hle)
    change primeRatio p (f p) * tailRatio f ps ≤ primeLimit lo * tailUpper (lo+2) ps.length
    calc
      _ ≤ primeLimit lo * tailRatio f ps :=
        mul_le_mul_of_nonneg_right hfirst ((by decide : (0 : ℚ) ≤ 1).trans (tail_ge_one hb))
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (primeLimit_nonneg hlo)

private theorem close_over {rs : List Row} {skip lo : ℕ} (h : 2 < lower rs) : Closed skip rs lo := by
  intro f ps m
  have h1 := lower_le m.rows
  have h2 := tail_ge_one m.remain
  have h3 : knownRatio f rs ≤ knownRatio f rs * tailRatio f ps := by
    simpa using mul_le_mul_of_nonneg_left h2 (show 0 ≤ knownRatio f rs by linarith)
  linarith [m.value]

private theorem close_under {rs : List Row} {skip lo : ℕ} (hl : 2 ≤ lo) (ho : lo % 2 = 1)
    (h : upper rs * tailUpper lo (6-rs.length) < 2) : Closed skip rs lo := by
  intro f ps m
  have h1 := known_le_upper m.rows
  have h2 := tail_le_upper hl ho m.sorted m.remain
  have h3 := (by decide : (0 : ℚ) ≤ 1).trans (tail_ge_one m.remain)
  have hl : ps.length = 6 - rs.length := by have := m.length; omega
  have h4 : 0 ≤ upper rs := by
    apply List.prod_nonneg
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hp := (m.rows r hr).1
    unfold Row.upper
    split
    · exact primeRatio_nonneg hp
    · exact primeLimit_nonneg hp
  have h5 := mul_le_mul h1 h2 h3 h4
  rw [hl, m.value] at h5
  linarith


private def checkGap (skip a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
      decide (a = skip ∨ 2 ≤ d ∧ d < a ∧ a % d = 0) && checkGap skip (a+1) ds

private def gap (skip a b : ℕ) (ds : List ℕ) : Bool :=
  decide (b ≤ a+ds.length) && checkGap skip a ds

private theorem checkGap_sound {skip a q : ℕ} {ds : List ℕ} (verified : checkGap skip a ds = true)
    (lo : a ≤ q) (hi : q < a+ds.length) (hp : q.Prime) (hn : q ≠ skip) : False := by
  induction ds generalizing a with
  | nil => simp at hi; omega
  | cons d ds ih =>
    simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at verified
    by_cases eq : q = a
    · subst q
      obtain ⟨hl, hu, hd⟩ := verified.1.resolve_left hn
      have eq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)
      omega
    · apply ih verified.2 (by omega)
      simp only [List.length_cons] at hi
      omega

private theorem gap_sound {skip a b q : ℕ} {ds : List ℕ} (verified : gap skip a b ds = true)
    (lo : a ≤ q) (hi : q < b) (hp : q.Prime) (hn : q ≠ skip) : False := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at verified
  exact checkGap_sound verified.2 lo (by omega) hp hn

private theorem split_exp {rs ts : List Row} {skip p e lo : ℕ}
    (he : p % 4 = 3 → e % 2 = 0)
    (same : e % 4 ≠ 3 → Closed skip (rs ++ ⟨p,e,true⟩ :: ts) lo)
    (higher : Closed skip (rs ++ ⟨p,e+firstExp p,false⟩ :: ts) lo) :
    Closed skip (rs ++ ⟨p,e,false⟩ :: ts) lo := by
  intro f ps m
  have hr := m.rows ⟨p,e,false⟩ (by simp)
  obtain ⟨hp, hle, _, hev⟩ := hr
  have hf := hev
  rcases eq_or_ne (f p) e with eq | ne
  · apply same (eq ▸ hf.2) f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, hle, fun _ => eq, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
  · apply higher f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, nextExp_le hf he hle ne, by simp, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value

private theorem split_prime {rs : List Row} {skip lo next : ℕ} {ds : List ℕ}
    (hg : gap skip (lo+1) next ds = true)
    (hit : Closed skip (rs ++ [⟨lo,firstExp lo,false⟩]) next)
    (miss : Closed skip rs next) : Closed skip rs lo := by
  intro f ps m
  by_cases found : lo ∈ ps
  · cases ps with
    | nil => simp at found
    | cons p ps =>
      obtain ⟨before, ordered⟩ := List.pairwise_cons.mp m.sorted
      have pl : lo ≤ p := (m.remain p (by simp)).2.2.2.1
      have pe : p = lo := by
        rcases List.mem_cons.mp found with eq | other
        · exact eq.symm
        · have := before lo other
          omega
      subst p
      obtain ⟨hp, _, _, _, he, even⟩ := m.remain lo (by simp)
      apply hit f ps
      refine ⟨?_, ?_, ordered, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hm | rfl
        · exact m.rows _ hm
        · exact ⟨hp.two_le, firstExp_le he even, by simp, even⟩
      · intro q hq
        obtain ⟨qp, qo, qne, _, exp, ev⟩ := m.remain q (by simp [hq])
        have lt := before q hq
        exact ⟨qp, qo, qne, by
          by_contra! h
          exact gap_sound hg (by omega) h qp qne, exp, ev⟩
      · have hlen := m.length
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · simpa [knownRatio, tailRatio, mul_assoc] using m.value
  · apply miss f ps
    refine ⟨m.rows, ?_, m.sorted, m.length, m.value⟩
    intro q hq
    obtain ⟨qp, qo, qne, lower, exp, ev⟩ := m.remain q hq
    have ne : q ≠ lo := fun eq => found (eq ▸ hq)
    exact ⟨qp, qo, qne, by
      by_contra! h
      exact gap_sound hg (by omega) h qp qne, exp, ev⟩

private theorem raise_floor {rs : List Row} {skip lo cutoff next : ℕ} {ds : List ℕ}
    (hc : 2 ≤ cutoff)
    (hb : 2 < lower rs * (1 + (((cutoff-1 : ℕ) : ℚ)⁻¹)))
    (hg : gap skip cutoff next ds = true) (later : Closed skip rs next) : Closed skip rs lo := by
  intro f ps m
  apply later f ps
  refine ⟨m.rows, ?_, m.sorted, m.length, m.value⟩
  intro q hq
  obtain ⟨hp, ho, hne, hlow, he, hev⟩ := m.remain q hq
  have lb : cutoff ≤ q := by
    by_contra! qlt
    have qle : (q : ℚ) ≤ ((cutoff-1 : ℕ) : ℚ) := by
      exact_mod_cast (show q ≤ cutoff-1 by omega)
    have qp : (0 : ℚ) < q := by exact_mod_cast hp.pos
    have qexp : primeRatio q 1 ≤ primeRatio q (f q) := primeRatio_mono hp.two_le (by omega)
    have hInv := (inv_le_inv₀ (lt_of_lt_of_le qp qle) qp).mpr qle
    have hRatio : 1 + (((cutoff-1 : ℕ) : ℚ)⁻¹) ≤ primeRatio q (f q) := by
      rw [stepRatio hp.two_le] at qexp
      linarith
    have hLower := lower_le m.rows
    have hn : 0 ≤ lower rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (m.rows r hr).1
    have hsingle := tail_ge_factor m.remain hq
    have hm := mul_le_mul hLower (hRatio.trans hsingle) (by positivity) (hn.trans hLower)
    have hv := m.value
    linarith
  exact ⟨hp, ho, hne, by
    by_contra! h
    exact gap_sound hg lb h hp hne, he, hev⟩


private structure Fraction where
  num : ℕ
  den : ℕ

private def Fraction.val (a : Fraction) : ℚ := (a.num : ℚ) / a.den

private def Fraction.mul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den⟩

private theorem Fraction.val_mul (a b : Fraction) :
    (a.mul b).val = a.val * b.val := by
  simp [Fraction.val, Fraction.mul, Nat.cast_mul, div_mul_div_comm]

private theorem Fraction.less {a : Fraction} (hd : 0 < a.den)
    (h : a.num < 2*a.den) : a.val < 2 := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  exact (div_lt_iff₀ hd').2 (by exact_mod_cast h)

private theorem Fraction.more {a : Fraction} (hd : 0 < a.den)
    (h : 2*a.den < a.num) : 2 < a.val := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  exact (lt_div_iff₀ hd').2 (by exact_mod_cast h)

private def exactFrac (p e : ℕ) : Fraction :=
  ⟨p^(e+1)-1, p^e*(p-1)⟩

private def limitFrac (p : ℕ) : Fraction := ⟨p,p-1⟩

private theorem exactFrac_pos {p : ℕ} (h : 2 ≤ p) (e : ℕ) : 0 < (exactFrac p e).den := by
  change 0 < p^e*(p-1)
  exact Nat.mul_pos (pow_pos (by omega) e) (by omega)

private theorem exactFrac_val {p : ℕ} (h : 2 ≤ p) (e : ℕ) :
    (exactFrac p e).val = primeRatio p e := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  have hpow : 1 ≤ p^(e+1) := Nat.one_le_pow _ _ (by omega)
  unfold Fraction.val exactFrac primeRatio
  push_cast [Nat.cast_sub hpow, Nat.cast_sub (show 1 ≤ p by omega)]
  rw [pow_succ]
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ)-1 ≠ 0 by linarith]

private theorem limitFrac_pos {p : ℕ} (h : 2 ≤ p) : 0 < (limitFrac p).den := by
  change 0 < p-1
  omega

private theorem limitFrac_val {p : ℕ} (h : 2 ≤ p) :
    (limitFrac p).val = primeLimit p := by
  unfold Fraction.val limitFrac primeLimit
  rw [Nat.cast_sub (show 1 ≤ p by omega)]
  rfl

private def boundsFrac (hi : Bool) : List Row → Fraction
  | [] => ⟨1,1⟩
  | r :: rs =>
    (if hi && !r.fixed then limitFrac r.prime else exactFrac r.prime r.exp).mul (boundsFrac hi rs)

private theorem boundsFrac_sound {f : ℕ → ℕ} {rs : List Row}
    (fits : ∀ r ∈ rs, r.Fits f) (hi : Bool) :
    0 < (boundsFrac hi rs).den ∧ (boundsFrac hi rs).val = (if hi then upper rs else lower rs) := by
  induction rs with
  | nil => simp [boundsFrac, Fraction.val, upper, lower]
  | cons r rs ih =>
    have hp := (fits r (by simp)).1
    obtain ⟨pos, val⟩ := ih (fun s hs => fits s (by simp [hs]))
    rw [boundsFrac]
    refine ⟨?_, ?_⟩
    · apply Nat.mul_pos _ pos
      split <;> first | exact exactFrac_pos hp _ | exact limitFrac_pos hp
    · rw [Fraction.val_mul, val]
      cases hi <;> cases hr : r.fixed <;>
        simp [hr, upper, lower, Row.upper, Row.lower, exactFrac_val hp, limitFrac_val hp]

private def tailFrac (p : ℕ) : ℕ → Fraction
  | 0 => ⟨1,1⟩
  | k+1 => (limitFrac p).mul (tailFrac (p+2) k)

private theorem tailFrac_sound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < (tailFrac p k).den ∧ (tailFrac p k).val = tailUpper p k := by
  induction k generalizing p with
  | zero => simp [tailFrac, Fraction.val, tailUpper]
  | succ k ih =>
    obtain ⟨pos, val⟩ := ih (p := p+2) (by omega)
    rw [tailFrac, tailUpper]
    exact ⟨Nat.mul_pos (limitFrac_pos hp) pos, by rw [Fraction.val_mul, limitFrac_val hp, val]⟩

private inductive Tree where
  | above
  | tooSmall
  | exp (index : ℕ) (same higher : Tree)
  | prime (next : ℕ) (ds : List ℕ) (hit miss : Tree)
  | raise (cutoff next : ℕ) (ds : List ℕ) (later : Tree)
  | assume (index : ℕ)

private abbrev State := List Row × ℕ

private def check (skip : ℕ) (hyp : List State) : Tree → List Row → ℕ → Bool
  | .above, rs, _ => decide (2 * (boundsFrac false rs).den < (boundsFrac false rs).num)
  | .tooSmall, rs, p =>
      let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
      decide (2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den)
  | .exp i same higher, rs, p =>
      if h : i < rs.length then
        let r := rs[i]
        decide (r.fixed = false ∧ (r.prime % 4 = 3 → r.exp % 2 = 0)) &&
        (decide (r.exp % 4 = 3) || check skip hyp same (rs.take i ++ {r with fixed := true} :: rs.drop (i+1)) p) &&
        check skip hyp higher (rs.take i ++ {r with exp := r.exp+firstExp r.prime} :: rs.drop (i+1)) p
      else false
  | .prime next ds hit miss, rs, p =>
      gap skip (p+1) next ds && check skip hyp hit (rs ++ [⟨p,firstExp p,false⟩]) next &&
        check skip hyp miss rs next
  | .raise cutoff next ds later, rs, p =>
      let b := (boundsFrac false rs).mul (limitFrac cutoff)
      decide (2 ≤ cutoff ∧ 2*b.den < b.num) &&
      gap skip cutoff next ds && check skip hyp later rs next
  | .assume i, rs, p => decide (hyp[i]? = some (rs,p))

private theorem check_sound {skip : ℕ} {hyp : List State} (assumptions : ∀ s ∈ hyp, Closed skip s.1 s.2)
    {tree : Tree} {rs : List Row} {p : ℕ} (verified : check skip hyp tree rs p = true) :
    Closed skip rs p := by
  induction tree generalizing rs p with
  | above =>
    intro f ps m
    obtain ⟨pos, val⟩ := boundsFrac_sound m.rows false
    have h := Fraction.more pos (of_decide_eq_true verified)
    rw [val] at h
    exact close_over h f ps m
  | tooSmall =>
    intro f ps m
    let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
    obtain ⟨hl, ho, h⟩ : 2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den :=
      of_decide_eq_true verified
    obtain ⟨pos1, val1⟩ := boundsFrac_sound m.rows true
    obtain ⟨pos2, val2⟩ := tailFrac_sound hl (6-rs.length)
    have h1 := Fraction.less (Nat.mul_pos pos1 pos2) h
    rw [Fraction.val_mul, val1, val2] at h1
    exact close_under hl ho h1 f ps m
  | exp i same higher ihs ihh =>
    simp only [check] at verified
    split at verified
    next h =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at verified
      obtain ⟨⟨⟨fix, even⟩, hs⟩, hh⟩ := verified
      have shape : rs.take i ++ rs[i] :: rs.drop (i+1) = rs := by
        have hd : rs.drop i = rs[i] :: rs.drop (i+1) := List.drop_eq_getElem_cons h
        rw [← hd, List.take_append_drop]
      have splitResult := split_exp (rs := rs.take i) (ts := rs.drop (i+1)) even
        (fun h => ihs (hs.resolve_left h)) (ihh (by simpa [fix] using hh))
      have row : ({ prime := rs[i].prime, exp := rs[i].exp, fixed := false } : Row) = rs[i] := by
        cases hr : rs[i]
        simp [hr] at fix
        simp [fix]
      rw [row, shape] at splitResult
      exact splitResult
    next _ => simp at verified
  | prime next ds hit miss ihh ihm =>
    simp only [check, Bool.and_eq_true] at verified
    exact split_prime verified.1.1 (ihh verified.1.2) (ihm verified.2)
  | raise cutoff next ds later ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨hc, hb⟩, hg⟩, ht⟩ := verified
    intro f ps m
    obtain ⟨pos, val⟩ := boundsFrac_sound m.rows false
    have h := Fraction.more (Nat.mul_pos pos (limitFrac_pos hc)) hb
    rw [Fraction.val_mul, val, limitFrac_val hc] at h
    have eq : primeLimit cutoff = 1 + (((cutoff-1 : ℕ) : ℚ)⁻¹) := by
      have hc' : (2 : ℚ) ≤ cutoff := by exact_mod_cast hc
      unfold primeLimit
      rw [Nat.cast_sub (by omega : 1 ≤ cutoff)]
      field_simp [show (cutoff : ℚ)-1 ≠ 0 by linarith]
      ring
    rw [eq] at h
    exact raise_floor hc h hg (ih ht) f ps m
  | assume i =>
    exact assumptions _ (List.mem_of_getElem? (of_decide_eq_true verified))


private def geom (p e : ℕ) : ℕ := ∑ i ∈ range (e+1), p^i

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem factor_from_geom {n p q : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ geom p (n.factorization p)) : q ∣ n := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at h
  exact (hq.dvd_mul.mp h).resolve_left (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

private theorem four_geom_impossible {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hd : 4 ∣ geom p (n.factorization p)) : False := by
  have hh := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at hh
  have hn := Nat.odd_iff.mp odd
  omega

private theorem even_prime_exp {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hmod : p % 4 = 3) : Even (n.factorization p) := by
  by_contra he
  rw [Nat.even_iff] at he
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hfour (k : ℕ) : 4 ∣ ∑ i ∈ range (2*k), p^i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2*k+2 = (2*k+1)+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (Dvd.dvd.mul_left (by omega : 4 ∣ 1+p) _)
  have hEq : n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) := by omega
  apply four_geom_impossible perf odd hp
  unfold geom
  rw [hEq]
  exact hfour _

private theorem valid_exp {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (mem : p ∈ n.primeFactors) : ValidExp p (n.factorization p) := by
  refine ⟨even_prime_exp perf odd, ?_⟩
  have pd := Nat.dvd_of_mem_primeFactors mem
  have pp := Nat.prime_of_mem_primeFactors mem
  have pn2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two pn2)
  intro conflict
  by_cases mod3 : p % 4 = 3
  · obtain ⟨k, hk⟩ := even_prime_exp perf odd mod3
    omega
  · have mod1 : p % 4 = 1 := by omega
    have hg (k : ℕ) : (∑ i ∈ range k, p^i) % 4 = k % 4 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, mod1, one_pow]
        omega
    apply four_geom_impossible perf odd mem
    unfold geom
    exact Nat.dvd_of_mod_eq_zero (by rw [hg]; omega)

private theorem perfect_ratio {n : ℕ} (perf : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, primeRatio p (n.factorization p)) = 2 := by
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      primeRatio p (n.factorization p) =
          (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [← sigma_primeRatio (Nat.prime_of_mem_primeFactors hp)]
    simp [sigma_one_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), geom]
  calc
    _ = ∏ p ∈ n.primeFactors, (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p :=
      Finset.prod_congr rfl hs
    _ = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
      rw [Finset.prod_div_distrib, sigma_geom perf.2.ne', Nat.cast_prod]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization perf.2.ne').symm
    _ = 2 := by
      rw [(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]
      push_cast
      have hn : (n : ℚ) ≠ 0 := by exact_mod_cast perf.2.ne'
      field_simp


private theorem exponent_pos_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : 0 < n.factorization p :=
  pp.factorization_pos_of_dvd perf.2.ne' pd

private theorem member_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pp, pd, perf.2.ne'⟩

private theorem forced {n p q a : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (e : n.factorization p = a) (hd : q ∣ geom p a) : q ∣ n :=
  factor_from_geom perf hp hq hq2 (e.symm ▸ hd)

private theorem upper_model {n skip lo : ℕ} {rs : List Row}
    (perf : Nat.Perfect n) (odd : Odd n) (card : n.primeFactors.card = 6)
    (nd : (rs.map Row.prime).Nodup)
    (mem : ∀ r ∈ rs, r.prime ∈ n.primeFactors)
    (fits : ∀ r ∈ rs, r.Fits n.factorization)
    (skipMem : skip ∈ rs.map Row.prime)
    (floor : ∀ p ∈ n.primeFactors, p ∉ rs.map Row.prime → lo ≤ p)
    (checked : Closed skip rs lo) : False := by
  let known := (rs.map Row.prime).toFinset
  let rest := n.primeFactors \ known
  let ps := rest.sort
  have sub : known ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact mem r hr
  have klen : known.card = rs.length := by
    simp [known, List.toFinset_card_of_nodup nd]
  apply checked n.factorization ps
  refine ⟨fits, ?_, List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _), ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ rest := by simpa [ps] using hp
    obtain ⟨member, new⟩ := Finset.mem_sdiff.mp hp'
    have pp := Nat.prime_of_mem_primeFactors member
    have pd := Nat.dvd_of_mem_primeFactors member
    have pne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
    have pnew : p ∉ rs.map Row.prime := fun h => new (List.mem_toFinset.mpr h)
    exact ⟨pp, Nat.odd_iff.mp (pp.odd_of_ne_two pne2),
      fun h => pnew (h.symm ▸ skipMem), floor p member pnew,
      exponent_pos_of_dvd perf pp pd, valid_exp perf odd member⟩
  · have hlen : ps.length = 6 - rs.length := by
      simp [ps, rest, Finset.card_sdiff_of_subset sub, klen, card]
    have hle := Finset.card_le_card sub
    omega
  · have htail : tailRatio n.factorization ps =
        ∏ p ∈ rest, primeRatio p (n.factorization p) := by
      unfold tailRatio
      have conv := List.prod_toFinset (fun p => primeRatio p (n.factorization p))
        (Finset.sort_nodup (s := rest) (r := (· ≤ ·)))
      simpa [ps, Finset.sort_toFinset] using conv.symm
    have hknown : knownRatio n.factorization rs =
        ∏ p ∈ known, primeRatio p (n.factorization p) := by
      simpa [known, knownRatio, List.map_map, Function.comp_def] using
        (List.prod_toFinset (fun p => primeRatio p (n.factorization p)) nd).symm
    rw [htail, hknown, mul_comm]
    exact (Finset.prod_sdiff sub).trans (perfect_ratio perf)

private theorem lower_floor {n p : ℕ} (odd : Odd n) (no7 : ¬ 7 ∣ n)
    (mem : p ∈ n.primeFactors) (ne3 : p ≠ 3) (ne5 : p ≠ 5) : 11 ≤ p := by
  have pp := Nat.prime_of_mem_primeFactors mem
  have pd := Nat.dvd_of_mem_primeFactors mem
  have pne2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
  have pne7 : p ≠ 7 := fun h => no7 (h ▸ pd)
  have pne9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ pp)
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two pne2)
  have pl := pp.two_le
  omega

set_option maxRecDepth 1000 in
private theorem checked1 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨109,2,false⟩] 173 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 174 179 [2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked2 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 113 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 163 163 [] (.exp 4 (.prime 167 [2, 3, 2] (.above) (.tooSmall)) (.raise 165 167 [3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 142 149 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.prime 139 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked3 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨137,1,false⟩] 227 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 229 229 [] (.prime 233 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked4 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 139 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 224 227 [2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 198 199 [2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 187 191 [11, 2, 3, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 181 181 [] (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 176 179 [2, 3, 2] (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked5 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨97,2,false⟩] 811 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 887 887 [] (.exp 4 (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked6 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 173 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 179 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked7 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 101 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],173)]) ?_ (tree := (.prime 103 [2] (.raise 611 613 [13, 2] (.exp 4 (.tooSmall) (.raise 649 653 [11, 2, 3, 2] (.tooSmall)))) (.prime 107 [2, 3, 2] (.raise 577 577 [] (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 109 [2] (.raise 476 479 [2, 3, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 424 431 [2, 5, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 440 443 [2, 3, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 373 373 [] (.exp 4 (.prime 379 [2, 3, 2, 13, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 384 389 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 279 281 [3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 261 263 [3, 2] (.tooSmall)) (.prime 139 [2] (.raise 237 239 [3, 2] (.exp 4 (.tooSmall) (.raise 240 241 [2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 234 239 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 208 211 [2, 11, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 206 211 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 195 197 [3, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 187 191 [11, 2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 182 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked6
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked8 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩] 89 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨97,2,false⟩],811), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],101)]) ?_ (tree := (.exp 3 (.above) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 3161 3163 [29, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 3168 3169 [2] (.tooSmall))) (.raise 3170 3181 [2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2] (.tooSmall))) (.raise 5222 5227 [2, 3, 2, 5, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 5240 5261 [2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 5245 5261 [5, 2, 3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 5263 5273 [19, 2, 3, 2, 23, 2, 11, 2, 3, 2] (.tooSmall))))) (.raise 5261 5261 [] (.exp 2 (.exp 3 (.prime 5273 [2, 19, 2, 3, 2, 23, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 5279 5279 [] (.prime 5281 [2] (.above) (.prime 5297 [2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 67, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.exp 4 (.above) (.above)))) (.tooSmall))))) (.raise 5284 5297 [2, 5, 2, 17, 2, 3, 2, 11, 2, 67, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 5302 5303 [2] (.prime 5309 [2, 5, 2, 3, 2] (.exp 3 (.exp 4 (.above) (.above)) (.above)) (.tooSmall))))))))))) (.prime 101 [2, 3, 2] (.raise 811 811 [] (.exp 4 (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.above) (.tooSmall)) (.assume 0))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked5
    · exact checked7
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked9 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩] 67 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨137,1,false⟩],227), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],139), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩],89)]) ?_ (tree := (.raise 86 89 [2, 3, 2] (.exp 3 (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 1926 1931 [2, 41, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 2536 2539 [2, 43, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 2541 2543 [3, 2] (.tooSmall))) (.raise 2545 2549 [5, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 2550 2551 [2] (.tooSmall)))))))) (.prime 101 [2, 3, 2] (.raise 696 701 [2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 751 751 [] (.prime 757 [2, 3, 2, 5, 2] (.above) (.tooSmall))))) (.prime 103 [2] (.raise 543 547 [3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 574 577 [2, 5, 2] (.tooSmall)))) (.prime 107 [2, 3, 2] (.raise 516 521 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 109 [2] (.raise 434 439 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 391 397 [17, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 404 409 [2, 3, 2, 11, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 347 347 [] (.exp 4 (.prime 349 [2] (.above) (.tooSmall)) (.raise 357 359 [3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 264 269 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 248 251 [2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 226 227 [2] (.assume 0)) (.assume 1))))))))))) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked3
    · exact checked4
    · exact checked8
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked10 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨97,2,false⟩] 127 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 128 131 [2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked11 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 103 [2] (.raise 120 127 [2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 107 [2, 3, 2] (.raise 119 127 [7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 109 [2] (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.tooSmall) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked12 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 59 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨97,2,false⟩],127), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],101)]) ?_ (tree := (.prime 61 [2] (.raise 907 907 [] (.exp 4 (.prime 911 [2, 3, 2] (.above) (.tooSmall)) (.raise 911 911 [] (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.above) (.tooSmall))))) (.prime 67 [2, 3, 2, 5, 2] (.raise 518 521 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 600 601 [2] (.exp 4 (.tooSmall) (.prime 607 [2, 3, 2, 5, 2] (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.tooSmall)))))) (.prime 71 [2, 3, 2] (.raise 317 317 [] (.exp 4 (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 73 [2] (.raise 249 251 [3, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 218 223 [2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.raise 227 227 [] (.prime 229 [2] (.above) (.tooSmall))))) (.prime 83 [2, 3, 2] (.raise 183 191 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 165 167 [3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 142 149 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 126 127 [2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked10
    · exact checked11
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked13 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨109,1,false⟩] 113 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked14 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [2, 3, 2, 5, 2] (.raise 88 89 [2] (.exp 4 (.tooSmall) (.raise 90 97 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 79 79 [] (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.prime 73 [2] (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked15 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],61)]) ?_ (tree := (.prime 41 [2, 3, 2] (.raise 1006 1009 [2, 19, 2] (.exp 4 (.tooSmall) (.raise 3537 3539 [3, 2] (.exp 4 (.exp 2 (.prime 3541 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 3548 3557 [2, 3, 2, 53, 2, 11, 2, 3, 2] (.tooSmall))) (.raise 3795 3797 [3, 2] (.exp 2 (.exp 4 (.above) (.raise 3803 3803 [] (.prime 3821 [2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall)))) (.raise 3807 3821 [3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))))))) (.prime 43 [2] (.raise 281 281 [] (.exp 4 (.prime 283 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 335 337 [5, 2] (.exp 4 (.tooSmall) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 47 [2, 3, 2] (.raise 241 241 [] (.exp 4 (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 242 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 162 163 [2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 111 113 [3, 2] (.exp 4 (.tooSmall) (.raise 116 127 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 61 [2] (.raise 95 97 [5, 2] (.tooSmall)) (.assume 0)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked14
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked16 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨37,1,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 96 97 [2] (.exp 4 (.tooSmall) (.raise 103 103 [] (.exp 4 (.prime 107 [2, 3, 2] (.above) (.tooSmall)) (.prime 107 [2, 3, 2] (.above) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked17 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [2] (.raise 77 79 [7, 2] (.exp 4 (.tooSmall) (.raise 81 83 [3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 64 67 [2, 5, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked18 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨29,1,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨37,1,false⟩],41), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩],41)]) ?_ (tree := (.exp 3 (.prime 37 [2, 3, 2, 5, 2] (.raise 183 191 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 41 [2, 3, 2] (.raise 87 89 [3, 2] (.exp 4 (.tooSmall) (.raise 92 97 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 43 [2] (.raise 71 71 [] (.exp 4 (.prime 73 [2] (.above) (.tooSmall)) (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 68 71 [2, 3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 60 61 [2] (.tooSmall)) (.tooSmall)))))) (.exp 3 (.prime 37 [2, 3, 2, 5, 2] (.raise 232 233 [2] (.exp 4 (.tooSmall) (.raise 234 239 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 41 [2, 3, 2] (.assume 0) (.assume 1))) (.prime 37 [2, 3, 2, 5, 2] (.raise 234 239 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 41 [2, 3, 2] (.raise 97 97 [] (.exp 4 (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 104 107 [2, 3, 2] (.tooSmall)))) (.prime 43 [2] (.raise 77 79 [7, 2] (.exp 4 (.tooSmall) (.raise 81 83 [3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 64 67 [2, 5, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked16
    · exact checked17
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked19 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩, ⟨41,1,false⟩] 43 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 66 67 [2] (.exp 4 (.tooSmall) (.raise 68 71 [2, 3, 2] (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked20 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩] 43 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 47 [2, 3, 2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 56 59 [2, 3, 2] (.tooSmall)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked21 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨29,1,false⟩],31), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩, ⟨41,1,false⟩],43), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩],43)]) ?_ (tree := (.prime 31 [2] (.assume 0) (.prime 37 [2, 3, 2, 5, 2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 79 79 [] (.exp 4 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.raise 83 83 [] (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 84 89 [2, 5, 2, 3, 2] (.tooSmall)))))) (.prime 43 [2] (.assume 1) (.assume 2))) (.prime 41 [2, 3, 2] (.raise 79 79 [] (.exp 4 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.raise 84 89 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 43 [2] (.raise 66 67 [2] (.exp 4 (.tooSmall) (.raise 68 71 [2, 3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 56 59 [2, 3, 2] (.tooSmall)) (.tooSmall)))))) (.prime 41 [2, 3, 2] (.exp 3 (.prime 43 [2] (.raise 47 47 [] (.exp 4 (.prime 53 [2, 7, 2, 3, 2] (.above) (.tooSmall)) (.raise 48 53 [2, 7, 2, 3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.tooSmall) (.tooSmall))) (.prime 43 [2] (.raise 48 53 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 47 [2, 3, 2] (.prime 53 [2, 7, 2, 3, 2] (.above) (.tooSmall)) (.tooSmall)))) (.tooSmall))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked18
    · exact checked19
    · exact checked20
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked22 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],37), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩],29)]) ?_ (tree := (.prime 29 [2, 5, 2, 3, 2] (.raise 36 37 [2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 930 937 [2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 2742 2749 [2, 13, 2, 3, 2, 41, 2] (.exp 4 (.tooSmall) (.raise 2894 2897 [2, 3, 2] (.exp 2 (.exp 4 (.above) (.raise 2898 2903 [2, 13, 2, 3, 2] (.tooSmall))) (.raise 2901 2903 [3, 2] (.exp 4 (.above) (.raise 2905 2909 [5, 2, 3, 2] (.tooSmall)))))))))) (.prime 43 [2] (.raise 274 277 [2, 5, 2] (.exp 4 (.tooSmall) (.raise 326 331 [2, 3, 2, 7, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 237 239 [3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 160 163 [2, 7, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 110 113 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 115 127 [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 61 [2] (.raise 94 97 [2, 5, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 87 89 [3, 2] (.exp 4 (.tooSmall) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 79 79 [] (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.prime 73 [2] (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)) (.tooSmall)))))))))) (.assume 0))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked15
    · exact checked21
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked23 : Closed 1093 [⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],59), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨109,1,false⟩],113), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩],23)]) ?_ (tree := (.prime 23 [2, 3, 2] (.raise 55 59 [5, 2, 3, 2] (.exp 3 (.assume 0) (.prime 61 [2] (.raise 1045 1049 [5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1050 1051 [2] (.prime 1061 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall))))) (.prime 67 [2, 3, 2, 5, 2] (.raise 560 563 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 657 659 [3, 2] (.exp 4 (.tooSmall) (.prime 661 [2] (.above) (.tooSmall)))))) (.prime 71 [2, 3, 2] (.raise 332 337 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 73 [2] (.raise 259 263 [7, 2, 3, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 225 227 [3, 2] (.exp 4 (.tooSmall) (.raise 235 239 [5, 2, 3, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 188 191 [2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 169 173 [13, 2, 3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 145 149 [5, 2, 3, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 128 131 [2, 3, 2] (.tooSmall)) (.prime 103 [2] (.raise 122 127 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 107 [2, 3, 2] (.raise 121 127 [11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 109 [2] (.raise 116 127 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.assume 1) (.tooSmall)))))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked12
    · exact checked13
    · exact checked22
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked24 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨181,1,true⟩] 577 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked25 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 269 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 271 [2] (.raise 283 283 [] (.exp 4 (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.above) (.tooSmall)) (.raise 284 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 277 [2, 3, 2, 5, 2] (.raise 282 283 [2] (.tooSmall)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked26 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 191 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],269)]) ?_ (tree := (.prime 193 [2] (.raise 502 503 [2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 482 487 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 488 491 [2, 3, 2] (.tooSmall)))) (.prime 199 [2] (.raise 459 461 [3, 2] (.exp 4 (.tooSmall) (.raise 464 467 [2, 3, 2] (.tooSmall)))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 453 457 [3, 2, 5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 401 401 [] (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 227 [2, 3, 2] (.raise 364 367 [2, 5, 2] (.tooSmall)) (.prime 229 [2] (.raise 354 359 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 347 347 [] (.exp 4 (.prime 349 [2] (.above) (.tooSmall)) (.raise 349 349 [] (.prime 353 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))) (.prime 239 [2, 5, 2, 3, 2] (.raise 338 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 241 [2] (.raise 328 331 [2, 7, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 322 331 [2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 308 311 [2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 298 307 [2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 291 293 [3, 2] (.tooSmall)) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked25
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked27 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨277,1,true⟩] 2657 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.tooSmall) (.raise 2660 2663 [2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked28 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨277,2,false⟩] 2657 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 2749 2749 [] (.exp 2 (.prime 2753 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 2755 2767 [5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2] (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked29 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨401,2,false⟩] 673 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 674 677 [2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked30 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨487,2,false⟩] 491 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 520 521 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked31 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 491 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 515 521 [5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 506 509 [2, 3, 2] (.tooSmall)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked32 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 409 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨487,2,false⟩],491), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],491)]) ?_ (tree := (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 650 653 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 659 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 421 [2] (.raise 629 631 [17, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 622 631 [2, 7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 433 [2] (.raise 603 607 [3, 2, 5, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 598 599 [2] (.exp 4 (.tooSmall) (.prime 601 [2] (.above) (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 588 593 [2, 19, 2, 3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 581 587 [7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 570 571 [2] (.exp 4 (.tooSmall) (.prime 577 [2, 3, 2, 5, 2] (.above) (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 557 557 [] (.exp 4 (.prime 563 [2, 13, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 559 563 [13, 2, 3, 2] (.tooSmall)))) (.prime 463 [2] (.raise 551 557 [19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 550 557 [2, 19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 544 547 [2, 5, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 529 541 [23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.assume 0) (.assume 1)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked30
    · exact checked31
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked33 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 337 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨401,2,false⟩],673), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],409)]) ?_ (tree := (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 983 983 [] (.exp 4 (.prime 991 [2, 5, 2, 3, 2, 23, 2] (.above) (.tooSmall)) (.raise 991 991 [] (.prime 997 [2, 3, 2, 5, 2] (.above) (.tooSmall))))) (.prime 349 [2] (.raise 914 919 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 894 907 [2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 359 [2, 5, 2, 3, 2] (.raise 868 877 [2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 840 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 799 809 [17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 767 769 [13, 2] (.exp 4 (.tooSmall) (.raise 772 773 [2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 747 751 [3, 2, 7, 2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 732 733 [2] (.prime 739 [2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall))) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 708 709 [2] (.exp 4 (.tooSmall) (.raise 711 719 [3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 683 683 [] (.exp 4 (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.above) (.tooSmall)) (.raise 686 691 [2, 3, 2, 13, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 671 673 [11, 2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked29
    · exact checked32
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked34 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 281 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],337)]) ?_ (tree := (.prime 283 [2] (.raise 2337 2339 [3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 2341 2341 [] (.prime 2347 [2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.raise 2408 2411 [2, 3, 2] (.exp 2 (.tooSmall) (.raise 2412 2417 [2, 19, 2, 3, 2] (.tooSmall)))))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 2270 2273 [2, 3, 2] (.exp 2 (.tooSmall) (.raise 2274 2281 [2, 5, 2, 3, 2, 43, 2] (.tooSmall)))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 1745 1747 [5, 2] (.exp 4 (.exp 2 (.tooSmall) (.prime 1753 [2, 3, 2, 17, 2] (.above) (.tooSmall))) (.raise 1781 1783 [13, 2] (.exp 2 (.tooSmall) (.prime 1787 [2, 3, 2] (.above) (.tooSmall)))))) (.prime 311 [2, 3, 2] (.raise 1393 1399 [7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 313 [2] (.raise 1316 1319 [2, 3, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 1265 1277 [5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1281 1283 [3, 2] (.exp 2 (.tooSmall) (.prime 1289 [2, 5, 2, 3, 2] (.above) (.tooSmall)))))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 1204 1213 [2, 5, 2, 17, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 1218 1223 [2, 23, 2, 3, 2] (.tooSmall)))) (.prime 337 [2, 3, 2, 5, 2] (.raise 1047 1049 [3, 2] (.tooSmall)) (.assume 0)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked33
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked35 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨269,2,false⟩] 18839 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 19110 19121 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 19129 19139 [11, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 19355 19373 [5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3, 2, 107, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 19375 19379 [5, 2, 3, 2] (.prime 19381 [2] (.exp 3 (.tooSmall) (.above)) (.prime 19387 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.prime 19391 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 19403 [2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 3 (.tooSmall) (.exp 2 (.tooSmall) (.exp 4 (.above) (.exp 3 (.above) (.above)))))) (.tooSmall))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked36 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨277,2,false⟩] 6217 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.raise 6240 6247 [2, 79, 2, 3, 2, 5, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked37 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨277,2,false⟩] 6247 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.prime 6257 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.above) (.tooSmall)) (.raise 6273 6277 [3, 2, 5, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked38 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨293,1,true⟩] 2707 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.raise 2711 2711 [] (.prime 2713 [2] (.above) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked39 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨293,2,false⟩] 2707 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 2787 2789 [3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 2793 2797 [3, 2, 5, 2] (.tooSmall))) (.raise 2794 2797 [2, 5, 2] (.exp 3 (.tooSmall) (.raise 2799 2801 [3, 2] (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked40 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨359,2,false⟩] 367 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1012 1013 [2] (.prime 1019 [2, 5, 2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked41 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 463 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 467 [2, 3, 2] (.raise 619 619 [] (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.above) (.tooSmall))) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 612 613 [2] (.prime 617 [2, 3, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above)))) (.tooSmall))) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 593 593 [] (.prime 599 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 491 [2, 3, 2] (.raise 581 587 [7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 575 577 [5, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 564 569 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 559 563 [13, 2, 3, 2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 551 557 [19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 523 [2] (.raise 538 541 [2, 7, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall) (.tooSmall)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked42 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 401 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],463)]) ?_ (tree := (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 777 787 [3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 749 751 [7, 2] (.exp 4 (.tooSmall) (.raise 752 757 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 421 [2] (.raise 720 727 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 712 719 [2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 433 [2] (.raise 687 691 [3, 2, 13, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 680 683 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 668 673 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 659 659 [] (.prime 661 [2] (.above) (.tooSmall))) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 644 647 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 653 [2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 628 631 [2, 17, 2] (.exp 4 (.tooSmall) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 463 [2] (.raise 621 631 [3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked41
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked43 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 367 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],401)]) ?_ (tree := (.prime 373 [2, 3, 2, 7, 2] (.raise 953 953 [] (.prime 967 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.exp 5 (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall))) (.prime 379 [2, 3, 2, 13, 2] (.raise 909 911 [3, 2] (.exp 4 (.tooSmall) (.raise 915 919 [3, 2, 7, 2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 881 881 [] (.prime 883 [2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.above)) (.tooSmall))) (.prime 389 [2, 5, 2, 3, 2] (.raise 860 863 [2, 3, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 826 827 [2] (.exp 4 (.prime 829 [2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 831 839 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 793 797 [13, 2, 3, 2] (.exp 4 (.tooSmall) (.prime 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 3 (.tooSmall) (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above))))) (.above)) (.tooSmall)))) (.assume 0)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked42
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked44 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 331 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨359,2,false⟩],367), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],367)]) ?_ (tree := (.prime 337 [2, 3, 2, 5, 2] (.raise 1330 1361 [2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1228 1229 [2] (.exp 4 (.exp 2 (.prime 1231 [2] (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)) (.prime 1231 [2] (.exp 3 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.raise 1241 1249 [17, 2, 11, 2, 3, 2, 29, 2] (.tooSmall)))) (.prime 349 [2] (.raise 1122 1123 [2] (.prime 1129 [2, 3, 2, 7, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 3 (.exp 4 (.exp 5 (.tooSmall) (.above)) (.above)) (.above))) (.above)) (.tooSmall))) (.prime 353 [2, 3, 2] (.raise 1091 1091 [] (.exp 4 (.prime 1097 [2, 0, 2, 3, 2] (.above) (.tooSmall)) (.raise 1101 1103 [3, 2] (.prime 1109 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))) (.prime 359 [2, 5, 2, 3, 2] (.raise 1054 1061 [2, 5, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1063 1063 [] (.prime 1069 [2, 3, 2, 11, 2] (.above) (.tooSmall))))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.assume 0) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked40
    · exact checked43
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked45 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 307 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],331)]) ?_ (tree := (.prime 311 [2, 3, 2] (.raise 1942 1949 [2, 29, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 313 [2] (.raise 1796 1801 [2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.prime 1811 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above))) (.tooSmall))))) (.prime 317 [2, 3, 2] (.raise 1702 1709 [2, 13, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1731 1733 [3, 2] (.exp 2 (.exp 3 (.tooSmall) (.prime 1741 [2, 5, 2, 3, 2, 37, 2] (.exp 5 (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall))) (.raise 1734 1741 [2, 5, 2, 3, 2, 37, 2] (.tooSmall)))))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 1593 1597 [3, 2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.prime 1601 [2, 3, 2] (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.raise 1618 1619 [2] (.exp 2 (.exp 3 (.tooSmall) (.raise 1620 1621 [2] (.tooSmall))) (.raise 1620 1621 [2] (.exp 3 (.tooSmall) (.raise 1622 1627 [2, 3, 2, 5, 2] (.tooSmall)))))))) (.assume 0)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked44
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked46 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 281 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨293,1,true⟩],2707), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨293,2,false⟩],2707), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],307)]) ?_ (tree := (.prime 283 [2] (.raise 4442 4447 [2, 3, 2, 5, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 4455 4457 [3, 2] (.tooSmall))) (.raise 4459 4463 [7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 4472 4481 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall))))) (.raise 4706 4721 [2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 53, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.prime 4723 [2] (.exp 4 (.exp 5 (.exp 3 (.tooSmall) (.above)) (.above)) (.above)) (.prime 4729 [2, 3, 2, 29, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.raise 4725 4729 [3, 2, 29, 2] (.exp 3 (.tooSmall) (.raise 4740 4751 [2, 11, 2, 3, 2, 5, 2, 47, 2, 3, 2] (.tooSmall)))))))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 4206 4211 [2, 7, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 4218 4219 [2] (.prime 4229 [2, 3, 2, 41, 2, 5, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall)))) (.raise 4221 4229 [3, 2, 41, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 4233 4241 [3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)))))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 2700 2707 [2, 37, 2, 3, 2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.assume 0)) (.assume 1))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked38
    · exact checked39
    · exact checked45
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked47 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 271 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨277,2,false⟩],6217), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨277,2,false⟩],6247), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],281)]) ?_ (tree := (.prime 277 [2, 3, 2, 5, 2] (.raise 12392 12401 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 12494 12497 [2, 3, 2] (.prime 12503 [2, 29, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 12511 [2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))) (.raise 12521 12527 [19, 2, 7, 2, 3, 2] (.exp 3 (.prime 12539 [2, 11, 2, 3, 2, 83, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 12626 12637 [2, 3, 2, 73, 2, 17, 2, 3, 2, 5, 2] (.prime 12641 [2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 12647 [2, 47, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above))))) (.tooSmall)))))))) (.prime 281 [2, 3, 2] (.raise 5750 5779 [2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 29, 2, 23, 2, 3, 2, 53, 2] (.exp 4 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.raise 5800 5801 [2] (.prime 5807 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.raise 6214 6217 [2, 5, 2] (.exp 2 (.assume 0) (.raise 6247 6247 [] (.assume 1)))))) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked36
    · exact checked37
    · exact checked46
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked48 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩] 251 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨269,2,false⟩],18839), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],271)]) ?_ (tree := (.raise 264 269 [2, 5, 2, 3, 2] (.exp 3 (.above) (.prime 271 [2] (.raise 14940 14947 [2, 67, 2, 3, 2, 5, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 15090 15091 [2] (.prime 15101 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.raise 15129 15131 [3, 2] (.exp 3 (.tooSmall) (.raise 15283 15287 [17, 2, 3, 2] (.prime 15289 [2] (.exp 3 (.tooSmall) (.above)) (.prime 15299 [2, 3, 2, 41, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))))) (.raise 18810 18839 [2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 7, 2, 3, 2, 67, 2, 19, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 19047 19051 [3, 2, 43, 2] (.exp 4 (.prime 19069 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 23, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 19066 19069 [2, 23, 2] (.prime 19073 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 19079 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 19081 [2] (.exp 3 (.tooSmall) (.above)) (.prime 19087 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above)))) (.tooSmall))))))))) (.assume 0))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked35
    · exact checked47
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked49 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩] 139 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨277,1,true⟩],2657), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨277,2,false⟩],2657), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],281), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩],251)]) ?_ (tree := (.raise 251 251 [] (.exp 3 (.prime 257 [2, 11, 2, 3, 2] (.above) (.prime 263 [2, 7, 2, 3, 2] (.raise 10323 10331 [3, 2, 5, 2, 23, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 10413 10427 [3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 12227 12227 [] (.exp 2 (.prime 12239 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 12353 12373 [11, 2, 5, 2, 3, 2, 17, 2, 47, 2, 3, 2, 5, 2, 83, 2, 3, 2, 89, 2] (.tooSmall)))))) (.prime 269 [2, 5, 2, 3, 2] (.raise 5851 5851 [] (.exp 2 (.prime 5857 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 5880 5881 [2] (.prime 5897 [2, 3, 2, 5, 2, 7, 2, 3, 2, 43, 2, 71, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.prime 271 [2] (.raise 3707 3709 [11, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 3718 3719 [2] (.tooSmall))) (.raise 3906 3907 [2] (.exp 2 (.prime 3911 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 3919 3919 [] (.prime 3923 [2, 3, 2] (.above) (.tooSmall))))))) (.prime 277 [2, 3, 2, 5, 2] (.raise 3527 3527 [] (.exp 2 (.prime 3529 [2] (.above) (.tooSmall)) (.raise 3537 3539 [3, 2] (.tooSmall)))) (.prime 281 [2, 3, 2] (.raise 2654 2657 [2, 3, 2] (.exp 4 (.assume 0) (.assume 1))) (.assume 2))))))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked27
    · exact checked28
    · exact checked34
    · exact checked48
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked50 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,false⟩] 139 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨181,1,true⟩],577), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],191), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩],139)]) ?_ (tree := (.exp 3 (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 43215 43223 [3, 2, 23, 2, 11, 2, 3, 2] (.exp 2 (.exp 4 (.tooSmall) (.raise 43922 43933 [2, 3, 2, 5, 2, 13, 2, 3, 2, 197, 2] (.tooSmall))) (.raise 44836 44839 [2, 13, 2] (.exp 4 (.tooSmall) (.raise 45597 45599 [3, 2] (.tooSmall)))))) (.prime 151 [2] (.raise 1805 1811 [5, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1964 1973 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 1670 1693 [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 1119 1123 [3, 2, 19, 2] (.exp 4 (.tooSmall) (.raise 1172 1181 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 918 919 [2] (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 808 809 [2] (.prime 811 [2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall))) (.prime 179 [2, 5, 2, 3, 2] (.raise 676 677 [2] (.exp 4 (.tooSmall) (.raise 692 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 181 [2] (.raise 609 613 [3, 2, 13, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 577 577 [] (.exp 4 (.assume 0) (.raise 587 587 [] (.prime 593 [2, 19, 2, 3, 2] (.above) (.tooSmall))))) (.assume 1)))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked24
    · exact checked26
    · exact checked49
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked51 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨109,1,true⟩] 743 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked52 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨181,1,false⟩] 191 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 201 211 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked53 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 113 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨181,1,false⟩],191)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 599 599 [] (.exp 4 (.prime 601 [2] (.above) (.tooSmall)) (.raise 628 631 [2, 17, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 388 389 [2] (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.exp 5 (.tooSmall) (.above))))) (.tooSmall))) (.prime 137 [2, 7, 2, 3, 2] (.raise 355 359 [5, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 312 313 [2] (.exp 4 (.tooSmall) (.raise 317 317 [] (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 307 307 [] (.prime 311 [2, 3, 2] (.above) (.tooSmall))) (.prime 151 [2] (.raise 264 269 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 261 263 [3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 242 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 231 233 [3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 224 227 [2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 212 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 181 [2] (.raise 205 211 [5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.assume 0) (.tooSmall))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked52
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked54 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 191 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 193 [2] (.raise 197 197 [] (.prime 199 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 197 [2, 3, 2] (.tooSmall) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked55 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 113 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],191)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 656 659 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 691 691 [] (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.above) (.tooSmall))))) (.prime 131 [2, 3, 2] (.raise 412 419 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 374 379 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 139 [2] (.raise 327 331 [3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 332 337 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 321 331 [3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 151 [2] (.raise 274 277 [2, 5, 2] (.exp 4 (.tooSmall) (.raise 278 281 [2, 3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 271 271 [] (.prime 277 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 163 [2, 3, 2, 7, 2] (.raise 251 251 [] (.exp 4 (.prime 257 [2, 11, 2, 3, 2] (.above) (.tooSmall)) (.raise 253 257 [11, 2, 3, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 239 239 [] (.prime 241 [2] (.above) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 231 233 [3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 219 223 [3, 2, 13, 2] (.tooSmall)) (.prime 181 [2] (.raise 211 211 [] (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 207 211 [3, 2, 11, 2] (.tooSmall)) (.assume 0))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked54
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked56 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 97 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],113)]) ?_ (tree := (.prime 101 [2, 3, 2] (.raise 12802 12809 [2, 7, 2, 5, 2, 3, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 12868 12889 [2, 17, 2, 61, 2, 3, 2, 5, 2, 79, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2] (.tooSmall))) (.raise 12941 12941 [] (.exp 3 (.prime 12953 [2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 13008 13009 [2] (.prime 13033 [2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 83, 2] (.exp 5 (.tooSmall) (.exp 3 (.exp 2 (.tooSmall) (.above)) (.above))) (.tooSmall)))))) (.above))) (.prime 103 [2] (.raise 2073 2081 [3, 2, 5, 2, 31, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 2596 2609 [2, 7, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.raise 2611 2617 [7, 2, 3, 2, 5, 2] (.tooSmall)))))))) (.prime 107 [2, 3, 2] (.raise 1726 1733 [2, 11, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.prime 1741 [2, 5, 2, 3, 2, 37, 2] (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall))))) (.prime 109 [2] (.raise 1057 1061 [7, 2, 3, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 832 839 [2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 894 907 [2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))) (.assume 0))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked55
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked57 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 53 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 59 [2, 5, 2, 3, 2] (.raise 795 797 [3, 2] (.exp 4 (.tooSmall) (.raise 1101 1103 [3, 2] (.exp 4 (.tooSmall) (.raise 1109 1109 [] (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.exp 2 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))))))) (.prime 61 [2] (.raise 350 353 [2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 271 271 [] (.exp 4 (.prime 277 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 292 293 [2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 203 211 [7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 73 [2] (.raise 173 173 [] (.prime 179 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 79 [2, 3, 2, 7, 2] (.raise 158 163 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 83 [2, 3, 2] (.raise 139 139 [] (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 89 [2, 5, 2, 3, 2] (.raise 128 131 [2, 3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 103 103 [] (.exp 4 (.prime 107 [2, 3, 2] (.above) (.tooSmall)) (.raise 104 107 [2, 3, 2] (.tooSmall)))) (.tooSmall)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked58 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨47,2,true⟩] 127 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 131 [2, 3, 2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked59 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨47,4,false⟩] 127 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 131 [2, 3, 2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked60 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩] 53 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 59 [2, 5, 2, 3, 2] (.raise 94 97 [2, 5, 2] (.exp 4 (.tooSmall) (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 61 [2] (.raise 82 83 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 76 79 [2, 7, 2] (.tooSmall)) (.prime 71 [2, 3, 2] (.tooSmall) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked61 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩] 37 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 41 [2, 3, 2] (.raise 378 379 [2] (.exp 4 (.prime 383 [2, 3, 2] (.exp 3 (.above) (.above)) (.tooSmall)) (.raise 518 521 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 523 523 [] (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))))))) (.prime 43 [2] (.raise 192 193 [2] (.exp 4 (.tooSmall) (.raise 216 223 [2, 7, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 173 173 [] (.exp 4 (.prime 179 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 128 131 [2, 3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 94 97 [2, 5, 2] (.exp 4 (.tooSmall) (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 61 [2] (.raise 82 83 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 77 79 [7, 2] (.tooSmall)) (.prime 71 [2, 3, 2] (.tooSmall) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked62 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,1,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨47,2,true⟩],127), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨47,4,false⟩],127), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩],53), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩],37)]) ?_ (tree := (.raise 33 37 [3, 2, 5, 2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 261 263 [3, 2] (.exp 4 (.tooSmall) (.raise 320 331 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 43 [2] (.raise 156 157 [2] (.exp 4 (.tooSmall) (.raise 172 173 [2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 143 149 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 111 113 [3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 85 89 [5, 2, 3, 2] (.tooSmall)) (.prime 61 [2] (.raise 75 79 [3, 2, 7, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 70 71 [2] (.exp 4 (.tooSmall) (.raise 72 73 [2] (.tooSmall)))) (.tooSmall)))))))) (.exp 3 (.prime 41 [2, 3, 2] (.raise 373 373 [] (.exp 4 (.prime 379 [2, 3, 2, 13, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 507 509 [3, 2] (.exp 4 (.tooSmall) (.raise 512 521 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))))) (.prime 43 [2] (.raise 190 191 [2] (.exp 4 (.tooSmall) (.raise 214 223 [2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 171 173 [3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 127 127 [] (.exp 4 (.assume 0) (.assume 1))) (.assume 2))))) (.assume 3))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked58
    · exact checked59
    · exact checked60
    · exact checked61
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked63 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩, ⟨59,2,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 69 71 [3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked64 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [2, 3, 2, 5, 2] (.tooSmall) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked65 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩] 37 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 41 [2, 3, 2] (.exp 3 (.prime 43 [2] (.raise 73 73 [] (.exp 4 (.prime 79 [2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 77 79 [7, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 70 71 [2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 62 67 [2, 3, 2, 5, 2] (.tooSmall)) (.tooSmall)))) (.prime 43 [2] (.raise 77 79 [7, 2] (.exp 4 (.tooSmall) (.raise 81 83 [3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 64 67 [2, 5, 2] (.tooSmall)) (.exp 3 (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall))))))) (.prime 43 [2] (.exp 3 (.prime 47 [2, 3, 2] (.raise 60 61 [2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.prime 59 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.tooSmall))) (.prime 47 [2, 3, 2] (.raise 62 67 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 55 59 [5, 2, 3, 2] (.tooSmall)) (.tooSmall)))) (.prime 47 [2, 3, 2] (.prime 53 [2, 7, 2, 3, 2] (.tooSmall) (.tooSmall)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked66 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨29,1,false⟩],31), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩, ⟨59,2,false⟩],61), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩],61), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩],37)]) ?_ (tree := (.prime 31 [2] (.assume 0) (.prime 37 [2, 3, 2, 5, 2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 201 211 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 234 239 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 43 [2] (.raise 132 137 [2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 144 149 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 123 127 [3, 2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 99 101 [3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 77 79 [7, 2] (.exp 4 (.tooSmall) (.prime 83 [2, 3, 2] (.above) (.tooSmall)))) (.prime 61 [2] (.assume 1) (.assume 2))))))) (.prime 41 [2, 3, 2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 236 239 [2, 3, 2] (.tooSmall)))) (.prime 43 [2] (.raise 133 137 [7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 144 149 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 124 127 [2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 99 101 [3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 77 79 [7, 2] (.exp 4 (.tooSmall) (.raise 80 83 [2, 3, 2] (.tooSmall)))) (.prime 61 [2] (.raise 69 71 [3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.tooSmall) (.tooSmall))))))))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked62
    · exact checked63
    · exact checked64
    · exact checked65
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked67 : Closed 1093 [⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],53), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩],29)]) ?_ (tree := (.prime 29 [2, 5, 2, 3, 2] (.raise 50 53 [2, 3, 2] (.exp 3 (.prime 59 [2, 5, 2, 3, 2] (.raise 746 751 [2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 1010 1013 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 1016 1019 [2, 3, 2] (.tooSmall)))))) (.prime 61 [2] (.raise 340 347 [2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 265 269 [5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 285 293 [3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 73 [2] (.raise 171 173 [3, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 156 157 [2] (.exp 4 (.tooSmall) (.raise 160 163 [2, 7, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 137 137 [] (.prime 139 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 89 [2, 5, 2, 3, 2] (.raise 126 127 [2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 113 113 [] (.exp 4 (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 101 [2, 3, 2] (.raise 102 103 [2] (.exp 4 (.tooSmall) (.prime 107 [2, 3, 2] (.above) (.tooSmall)))) (.tooSmall))))))))))) (.assume 0))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked57
    · exact checked66
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked68 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨181,1,false⟩] 677 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 683 [2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 691 691 [] (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.above) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked69 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 257 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 263 [2, 7, 2, 3, 2] (.raise 322 331 [2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 315 317 [3, 2] (.tooSmall)) (.prime 271 [2] (.raise 305 307 [5, 2] (.exp 4 (.tooSmall) (.prime 311 [2, 3, 2] (.exp 2 (.exp 4 (.exp 5 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)))) (.prime 277 [2, 3, 2, 5, 2] (.raise 304 307 [2, 5, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 283 [2] (.raise 291 293 [3, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked70 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 191 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],257)]) ?_ (tree := (.prime 193 [2] (.raise 575 577 [5, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 550 557 [2, 19, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 558 563 [2, 13, 2, 3, 2] (.tooSmall)))) (.prime 199 [2] (.raise 520 521 [2] (.exp 4 (.tooSmall) (.raise 527 541 [17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 513 521 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 447 449 [3, 2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 401 401 [] (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 229 [2] (.raise 389 389 [] (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 233 [2, 3, 2] (.raise 380 383 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 389 [2, 5, 2, 3, 2] (.above) (.tooSmall)))) (.prime 239 [2, 5, 2, 3, 2] (.raise 370 373 [2, 7, 2] (.tooSmall)) (.prime 241 [2] (.raise 358 359 [2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 351 353 [3, 2] (.exp 4 (.tooSmall) (.prime 359 [2, 5, 2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 334 337 [2, 5, 2] (.tooSmall)) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked69
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked71 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,true⟩, ⟨17,2,true⟩, ⟨281,2,true⟩, ⟨6277,1,false⟩] 6287 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked72 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨337,2,false⟩] 1319 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1329 1361 [3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked73 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨401,1,false⟩] 811 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.above) (.tooSmall)) (.raise 815 821 [5, 2, 19, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked74 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 491 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 593 593 [] (.prime 599 [2, 5, 2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 503 [2, 3, 2] (.raise 582 587 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 577 577 [] (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 568 569 [2] (.exp 4 (.tooSmall) (.prime 571 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 523 [2] (.raise 553 557 [7, 2, 3, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 552 557 [2, 7, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked75 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 409 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],491)]) ?_ (tree := (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 780 787 [2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 421 [2] (.raise 749 751 [7, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 740 743 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall)))) (.prime 433 [2] (.raise 714 719 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 705 709 [3, 2, 7, 2] (.exp 4 (.tooSmall) (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 693 701 [3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 683 683 [] (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 667 673 [23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 650 653 [2, 3, 2] (.tooSmall)) (.prime 463 [2] (.raise 642 643 [2] (.exp 4 (.tooSmall) (.raise 644 647 [2, 3, 2] (.tooSmall)))) (.prime 467 [2, 3, 2] (.raise 640 641 [2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 633 641 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 612 613 [2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 599 599 [] (.prime 601 [2] (.above) (.tooSmall))) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked74
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked76 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 347 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨401,1,false⟩],811), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],409)]) ?_ (tree := (.prime 349 [2] (.raise 1193 1193 [] (.exp 2 (.prime 1201 [2, 5, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 1194 1201 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 353 [2, 3, 2] (.raise 1159 1163 [19, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1170 1171 [2] (.exp 2 (.tooSmall) (.prime 1181 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall)))))) (.prime 359 [2, 5, 2, 3, 2] (.raise 1117 1117 [] (.exp 4 (.prime 1123 [2, 3, 2, 19, 2] (.exp 2 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 1127 1129 [7, 2] (.tooSmall)))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1070 1087 [2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 1004 1009 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 955 967 [5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 383 [2, 3, 2] (.raise 924 929 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 901 907 [17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 864 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 827 827 [] (.exp 4 (.prime 829 [2] (.above) (.tooSmall)) (.raise 832 839 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 811 811 [] (.assume 0)) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked73
    · exact checked75
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked77 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 283 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨337,2,false⟩],1319), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],347)]) ?_ (tree := (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 5419 5419 [] (.exp 2 (.prime 5431 [2, 3, 2, 11, 2, 5, 2, 3, 2, 61, 2] (.above) (.tooSmall)) (.raise 5444 5449 [2, 3, 2, 13, 2] (.tooSmall)))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 3153 3163 [3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.exp 4 (.tooSmall) (.raise 3273 3299 [3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 311 [2, 3, 2] (.raise 2166 2179 [2, 11, 2, 3, 2, 13, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 313 [2] (.raise 1985 1987 [5, 2] (.exp 2 (.tooSmall) (.raise 1988 1993 [2, 3, 2, 11, 2] (.tooSmall)))) (.prime 317 [2, 3, 2] (.raise 1871 1871 [] (.exp 4 (.exp 2 (.prime 1873 [2] (.above) (.tooSmall)) (.raise 1874 1877 [2, 3, 2] (.tooSmall))) (.raise 1907 1907 [] (.exp 2 (.prime 1913 [2, 23, 2, 3, 2] (.above) (.tooSmall)) (.raise 1910 1913 [2, 3, 2] (.tooSmall)))))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 1740 1741 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 1743 1747 [3, 2, 5, 2] (.tooSmall))) (.raise 1771 1777 [7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 337 [2, 3, 2, 5, 2] (.raise 1431 1433 [3, 2] (.exp 2 (.tooSmall) (.prime 1439 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1313 1319 [13, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked72
    · exact checked76
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked78 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,2,false⟩, ⟨17,5,false⟩, ⟨293,2,false⟩, ⟨9887,2,false⟩] 9901 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked79 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨317,1,true⟩] 2689 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 3 (.prime 2693 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 2694 2699 [2, 5, 2, 3, 2] (.tooSmall))) (.raise 2695 2699 [5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 2700 2707 [2, 37, 2, 3, 2, 5, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked80 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨373,1,false⟩] 1187 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.exp 2 (.tooSmall) (.prime 1193 [2, 29, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.raise 1195 1201 [5, 2, 3, 2, 11, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked81 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨467,2,false⟩, ⟨727,2,false⟩] 733 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked82 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 557 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 563 [2, 13, 2, 3, 2] (.raise 579 587 [3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 573 577 [3, 2, 5, 2] (.tooSmall)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked83 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 479 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],557)]) ?_ (tree := (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 699 701 [3, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 682 683 [2] (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 674 677 [2, 3, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 660 661 [2] (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above)))) (.tooSmall))) (.prime 509 [2, 5, 2, 3, 2] (.raise 653 653 [] (.prime 659 [2, 5, 2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.above)) (.tooSmall))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 642 643 [2] (.exp 4 (.tooSmall) (.prime 647 [2, 3, 2] (.above) (.tooSmall)))) (.prime 523 [2] (.raise 623 631 [7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 622 631 [2, 7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 547 [2, 3, 2, 5, 2] (.raise 597 599 [3, 2] (.exp 4 (.tooSmall) (.prime 601 [2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall)))) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 591 593 [3, 2] (.tooSmall)) (.assume 0)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked82
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked84 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 419 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨467,2,false⟩, ⟨727,2,false⟩],733), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],479)]) ?_ (tree := (.prime 421 [2] (.raise 883 883 [] (.prime 887 [2, 3, 2] (.above) (.tooSmall))) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 870 877 [2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 433 [2] (.raise 834 839 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 823 823 [] (.exp 4 (.prime 827 [2, 3, 2] (.above) (.tooSmall)) (.raise 827 827 [] (.prime 829 [2] (.above) (.tooSmall))))) (.prime 443 [2, 3, 2] (.raise 806 809 [2, 3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 793 797 [13, 2, 3, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 771 773 [3, 2] (.exp 4 (.tooSmall) (.raise 774 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 749 751 [7, 2] (.exp 4 (.tooSmall) (.prime 757 [2, 3, 2, 5, 2] (.above) (.tooSmall)))) (.prime 463 [2] (.raise 738 739 [2] (.exp 4 (.prime 743 [2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 741 743 [3, 2] (.tooSmall)))) (.prime 467 [2, 3, 2] (.raise 736 739 [2, 11, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 726 727 [2] (.prime 733 [2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.assume 0)) (.tooSmall))) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked81
    · exact checked83
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked85 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 379 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],419)]) ?_ (tree := (.prime 383 [2, 3, 2] (.raise 1137 1151 [3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 1102 1103 [2] (.prime 1109 [2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 1048 1049 [2] (.exp 4 (.prime 1051 [2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above))) (.tooSmall)) (.raise 1055 1061 [5, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 994 997 [2, 5, 2] (.exp 4 (.tooSmall) (.raise 1001 1009 [7, 2, 17, 2, 3, 2, 19, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 970 971 [2] (.exp 4 (.prime 977 [2, 7, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 976 977 [2] (.prime 983 [2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above))) (.tooSmall))))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 926 929 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 932 937 [2, 3, 2, 5, 2] (.tooSmall)))) (.assume 0)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked84
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked86 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 331 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨373,1,false⟩],1187), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],379)]) ?_ (tree := (.prime 337 [2, 3, 2, 5, 2] (.raise 2017 2017 [] (.exp 2 (.exp 3 (.prime 2027 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 2020 2027 [2, 43, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 2020 2027 [2, 43, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1791 1801 [3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 1819 1823 [17, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.raise 1824 1831 [2, 5, 2, 3, 2, 31, 2] (.tooSmall))))))) (.prime 349 [2] (.raise 1574 1579 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 1515 1523 [3, 2, 37, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1534 1543 [2, 5, 2, 29, 2, 3, 2, 23, 2] (.tooSmall)))) (.prime 359 [2, 5, 2, 3, 2] (.raise 1444 1447 [2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.prime 1451 [2, 3, 2] (.above) (.tooSmall)))) (.raise 1461 1471 [3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1366 1367 [2] (.exp 2 (.exp 3 (.tooSmall) (.prime 1373 [2, 37, 2, 3, 2] (.above) (.tooSmall))) (.raise 1368 1373 [2, 37, 2, 3, 2] (.tooSmall)))) (.prime 373 [2, 3, 2, 7, 2] (.raise 1261 1277 [13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 1185 1187 [3, 2] (.assume 0)) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked80
    · exact checked85
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked87 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 307 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨317,1,true⟩],2689), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],331)]) ?_ (tree := (.prime 311 [2, 3, 2] (.raise 3863 3863 [] (.exp 2 (.exp 3 (.prime 3877 [2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 3873 3877 [3, 2, 5, 2] (.tooSmall))) (.raise 3876 3877 [2] (.exp 3 (.tooSmall) (.raise 3886 3889 [2, 13, 2] (.tooSmall)))))) (.prime 313 [2] (.raise 3324 3329 [2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 3331 3331 [] (.prime 3343 [2, 3, 2, 5, 2, 47, 2, 3, 2, 13, 2] (.above) (.tooSmall)))) (.raise 3333 3343 [3, 2, 5, 2, 47, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 317 [2, 3, 2] (.raise 3015 3019 [3, 2, 7, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 3021 3023 [3, 2] (.tooSmall))) (.raise 3023 3023 [] (.exp 3 (.prime 3037 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 3029 3037 [13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))))) (.raise 3110 3119 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.prime 3121 [2] (.above) (.tooSmall)) (.raise 3125 3137 [5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall))))))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 2689 2689 [] (.exp 4 (.assume 0) (.raise 2763 2767 [3, 2, 5, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 2768 2777 [2, 3, 2, 17, 2, 47, 2, 3, 2] (.tooSmall))) (.raise 2769 2777 [3, 2, 17, 2, 47, 2, 3, 2] (.tooSmall)))))) (.assume 1)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked79
    · exact checked86
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked88 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩] 269 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,2,false⟩, ⟨17,5,false⟩, ⟨293,2,false⟩, ⟨9887,2,false⟩],9901), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],307)]) ?_ (tree := (.raise 283 283 [] (.exp 3 (.above) (.raise 284 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 8749 8753 [13, 2, 3, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 8800 8803 [2, 13, 2] (.prime 8807 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.raise 8813 8819 [7, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 8865 8867 [3, 2] (.prime 8887 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 83, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 9737 9739 [7, 2] (.exp 2 (.exp 3 (.prime 9743 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 9801 9803 [3, 2] (.prime 9811 [2, 5, 2, 3, 2, 17, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall)))) (.raise 9817 9817 [] (.exp 3 (.prime 9829 [2, 3, 2, 7, 2, 11, 2, 3, 2, 31, 2] (.exp 4 (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)) (.raise 9882 9883 [2] (.prime 9887 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 9901 [2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2] (.assume 0) (.tooSmall)))))))))) (.assume 1)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked78
    · exact checked87
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked89 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩] 269 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,true⟩, ⟨17,2,true⟩, ⟨281,2,true⟩, ⟨6277,1,false⟩],6287), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],283), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩],269)]) ?_ (tree := (.exp 3 (.prime 271 [2] (.raise 72773 72797 [61, 2, 5, 2, 3, 2, 7, 2, 73, 2, 3, 2, 5, 2, 11, 2, 3, 2, 83, 2, 7, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 77488 77489 [2] (.prime 77491 [2] (.exp 2 (.tooSmall) (.above)) (.prime 77509 [2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 17, 2, 3, 2, 179, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))))) (.above))) (.prime 277 [2, 3, 2, 5, 2] (.raise 36351 36353 [3, 2] (.exp 2 (.exp 4 (.tooSmall) (.raise 36418 36433 [2, 79, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 17, 2] (.tooSmall))) (.raise 37491 37493 [3, 2] (.exp 4 (.tooSmall) (.raise 37562 37567 [2, 3, 2, 5, 2] (.tooSmall)))))) (.prime 281 [2, 3, 2] (.raise 8284 8287 [2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 8342 8353 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.tooSmall))) (.raise 9283 9283 [] (.exp 2 (.prime 9293 [2, 3, 2, 37, 2, 7, 2, 3, 2] (.above) (.tooSmall)) (.raise 9355 9371 [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)))))) (.prime 283 [2] (.raise 5817 5821 [3, 2, 11, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 5845 5849 [5, 2, 3, 2] (.tooSmall))) (.raise 6277 6277 [] (.exp 2 (.prime 6287 [2, 3, 2, 11, 2, 61, 2, 3, 2] (.exp 4 (.assume 0) (.above)) (.tooSmall)) (.raise 6311 6311 [] (.prime 6317 [2, 59, 2, 3, 2] (.above) (.tooSmall))))))) (.assume 1))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked71
    · exact checked77
    · exact checked88
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked90 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨181,1,false⟩],677), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],191), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩],269)]) ?_ (tree := (.raise 143 149 [11, 2, 5, 2, 3, 2] (.exp 3 (.prime 151 [2] (.raise 3356 3359 [2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 3365 3371 [5, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 3949 3967 [11, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 17, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.prime 3989 [2, 3, 2, 11, 2, 29, 2, 3, 2, 41, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.above) (.tooSmall))))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 2918 2927 [2, 3, 2, 23, 2, 37, 2, 3, 2] (.exp 2 (.tooSmall) (.prime 2939 [2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.prime 163 [2, 3, 2, 7, 2] (.raise 1568 1571 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 1674 1693 [2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 1200 1201 [2] (.exp 2 (.tooSmall) (.prime 1213 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.exp 5 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall)))) (.prime 173 [2, 13, 2, 3, 2] (.raise 1019 1019 [] (.prime 1021 [2] (.above) (.tooSmall))) (.prime 179 [2, 5, 2, 3, 2] (.raise 817 821 [19, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 840 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.tooSmall)))) (.prime 181 [2] (.raise 722 727 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 677 677 [] (.assume 0)) (.assume 1))))))))) (.raise 269 269 [] (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked68
    · exact checked70
    · exact checked89
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked91 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 131 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 137 [2, 7, 2, 3, 2] (.raise 390 397 [2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 139 [2] (.raise 339 347 [3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 333 337 [3, 2, 5, 2] (.tooSmall)) (.prime 151 [2] (.raise 283 283 [] (.exp 4 (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.above) (.tooSmall)) (.raise 287 293 [7, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 279 281 [3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 258 263 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 246 251 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 237 239 [3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 224 227 [2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 216 223 [2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 212 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 193 [2] (.raise 201 211 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 198 199 [2] (.exp 4 (.tooSmall) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.above) (.tooSmall)))) (.tooSmall))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked92 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,true⟩, ⟨19,4,false⟩, ⟨107,2,false⟩] 1451 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 1453 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 1452 1453 [2] (.prime 1459 [2, 3, 2, 31, 2] (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked93 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,2,false⟩, ⟨19,4,false⟩, ⟨107,2,true⟩, ⟨1453,2,false⟩] 1459 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked94 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 191 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 193 [2] (.raise 207 211 [3, 2, 11, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 204 211 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 199 [2] (.exp 4 (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.above) (.tooSmall)) (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall))) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked95 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 109 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],191)]) ?_ (tree := (.prime 113 [2, 3, 2] (.raise 1057 1061 [7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1159 1163 [19, 2, 3, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 789 797 [3, 2, 7, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 840 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 460 461 [2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 414 419 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 356 359 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 363 367 [3, 2, 5, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 350 353 [2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 295 307 [5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 291 293 [3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 268 269 [2] (.exp 4 (.tooSmall) (.raise 271 271 [] (.prime 277 [2, 3, 2, 5, 2] (.above) (.tooSmall))))) (.prime 167 [2, 3, 2] (.raise 255 257 [3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 246 251 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 232 233 [2] (.exp 4 (.tooSmall) (.raise 234 239 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 181 [2] (.raise 223 223 [] (.prime 227 [2, 3, 2] (.above) (.tooSmall))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 219 223 [3, 2, 13, 2] (.tooSmall)) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked94
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked96 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 101 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,true⟩, ⟨19,4,false⟩, ⟨107,2,false⟩],1451), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,2,false⟩, ⟨19,4,false⟩, ⟨107,2,true⟩, ⟨1453,2,false⟩],1459), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],109)]) ?_ (tree := (.prime 103 [2] (.raise 4420 4421 [2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 4427 4441 [19, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2] (.tooSmall))) (.raise 4436 4441 [2, 3, 2, 23, 2] (.exp 3 (.tooSmall) (.raise 4444 4447 [2, 5, 2] (.tooSmall))))) (.raise 7740 7741 [2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 7764 7789 [2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 43, 2, 3, 2, 13, 2] (.tooSmall))) (.raise 7790 7793 [2, 3, 2] (.exp 3 (.tooSmall) (.raise 7815 7817 [3, 2] (.tooSmall))))) (.raise 7798 7817 [2, 11, 2, 29, 2, 3, 2, 5, 2, 37, 2, 3, 2, 73, 2, 13, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 7822 7823 [2] (.prime 7829 [2, 5, 2, 3, 2] (.exp 4 (.above) (.above)) (.tooSmall)))) (.raise 7849 7853 [47, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 7874 7877 [2, 3, 2] (.tooSmall)))))))))) (.prime 107 [2, 3, 2] (.raise 3093 3109 [3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.raise 3110 3119 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall))))) (.prime 109 [2] (.raise 1450 1451 [2] (.exp 2 (.assume 0) (.raise 1452 1453 [2] (.exp 4 (.prime 1459 [2, 3, 2, 31, 2] (.exp 5 (.tooSmall) (.assume 1)) (.tooSmall)) (.raise 1454 1459 [2, 3, 2, 31, 2] (.tooSmall)))))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked92
    · exact checked93
    · exact checked95
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked97 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩, ⟨101,1,false⟩] 103 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.prime 107 [2, 3, 2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked98 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 53 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩, ⟨101,1,false⟩],103)]) ?_ (tree := (.prime 59 [2, 5, 2, 3, 2] (.raise 998 1009 [2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.raise 1533 1543 [3, 2, 5, 2, 29, 2, 3, 2, 23, 2] (.exp 4 (.tooSmall) (.raise 1549 1549 [] (.exp 2 (.prime 1553 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 1551 1553 [3, 2] (.tooSmall)))))))) (.prime 61 [2] (.raise 384 389 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 291 293 [3, 2] (.exp 4 (.tooSmall) (.raise 316 317 [2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 215 223 [5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 73 [2] (.raise 181 181 [] (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 79 [2, 3, 2, 7, 2] (.raise 164 167 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 169 173 [13, 2, 3, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 144 149 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 132 137 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 117 127 [3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 106 107 [2] (.exp 4 (.tooSmall) (.prime 109 [2] (.above) (.tooSmall)))) (.prime 103 [2] (.assume 0) (.tooSmall))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked97
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked99 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,1,true⟩, ⟨61,2,false⟩, ⟨73,1,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked100 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩, ⟨37,2,false⟩] 599 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 603 607 [3, 2, 5, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked101 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,4,false⟩, ⟨53,1,true⟩, ⟨97,2,true⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked102 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩] 41 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,4,false⟩, ⟨53,1,true⟩, ⟨97,2,true⟩],101)]) ?_ (tree := (.prime 43 [2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 228 229 [2] (.exp 4 (.prime 233 [2, 3, 2] (.exp 5 (.tooSmall) (.exp 3 (.above) (.above))) (.tooSmall)) (.prime 233 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 47 [2, 3, 2] (.raise 181 181 [] (.exp 4 (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 132 137 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 96 97 [2] (.exp 4 (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.exp 3 (.above) (.exp 5 (.assume 0) (.above)))) (.tooSmall)) (.raise 100 101 [2] (.tooSmall)))) (.prime 61 [2] (.raise 84 89 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 78 79 [2] (.exp 4 (.tooSmall) (.raise 80 83 [2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.prime 73 [2] (.above) (.tooSmall)) (.tooSmall))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked101
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked103 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,2,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩, ⟨37,2,false⟩],599), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩],41)]) ?_ (tree := (.exp 3 (.prime 41 [2, 3, 2] (.raise 412 419 [2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 583 587 [11, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 589 593 [19, 2, 3, 2] (.tooSmall)))))) (.prime 43 [2] (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 226 227 [2] (.exp 4 (.tooSmall) (.prime 229 [2] (.above) (.tooSmall)))))) (.prime 47 [2, 3, 2] (.raise 179 179 [] (.exp 4 (.prime 181 [2] (.above) (.tooSmall)) (.raise 180 181 [2] (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 132 137 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 96 97 [2] (.exp 4 (.tooSmall) (.raise 99 101 [3, 2] (.tooSmall)))) (.prime 61 [2] (.raise 83 83 [] (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 67 [2, 3, 2, 5, 2] (.raise 78 79 [2] (.exp 4 (.tooSmall) (.raise 80 83 [2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.prime 73 [2] (.above) (.tooSmall)) (.tooSmall))))))))) (.prime 41 [2, 3, 2] (.raise 419 419 [] (.exp 4 (.prime 421 [2] (.above) (.tooSmall)) (.raise 597 599 [3, 2] (.assume 0)))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked100
    · exact checked102
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked104 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩, ⟨41,1,false⟩] 137 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 139 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 149 149 [] (.exp 4 (.prime 151 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 151 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked105 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩] 43 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 47 [2, 3, 2] (.raise 127 127 [] (.exp 4 (.prime 131 [2, 3, 2] (.above) (.tooSmall)) (.prime 131 [2, 3, 2] (.above) (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 101 101 [] (.exp 4 (.prime 103 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 103 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 79 79 [] (.exp 4 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.raise 81 83 [3, 2] (.tooSmall)))) (.prime 61 [2] (.raise 70 71 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.prime 71 [2, 3, 2] (.above) (.tooSmall))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked106 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨31,2,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩, ⟨41,1,false⟩],137), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨31,2,true⟩],43)]) ?_ (tree := (.exp 3 (.prime 41 [2, 3, 2] (.raise 212 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.raise 249 251 [3, 2] (.exp 4 (.tooSmall) (.prime 257 [2, 11, 2, 3, 2] (.above) (.tooSmall)))))) (.prime 43 [2] (.raise 137 137 [] (.assume 0)) (.assume 1))) (.prime 41 [2, 3, 2] (.raise 213 223 [3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.raise 251 251 [] (.exp 4 (.prime 257 [2, 11, 2, 3, 2] (.above) (.tooSmall)) (.raise 253 257 [11, 2, 3, 2] (.tooSmall)))))) (.prime 43 [2] (.raise 138 139 [2] (.exp 4 (.tooSmall) (.raise 150 151 [2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 128 131 [2, 3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 101 101 [] (.exp 4 (.prime 103 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 102 103 [2] (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 79 79 [] (.exp 4 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.raise 81 83 [3, 2] (.tooSmall)))) (.prime 61 [2] (.raise 70 71 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.prime 71 [2, 3, 2] (.above) (.tooSmall))) (.tooSmall)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked104
    · exact checked105
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked107 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨37,2,false⟩, ⟨41,1,true⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.prime 83 [2, 3, 2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked108 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨37,2,false⟩, ⟨41,2,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 83 83 [] (.exp 3 (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked109 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨31,2,false⟩],37), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨37,2,false⟩, ⟨41,1,true⟩],79), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨37,2,false⟩, ⟨41,2,false⟩],79)]) ?_ (tree := (.prime 37 [2, 3, 2, 5, 2] (.assume 0) (.prime 41 [2, 3, 2] (.exp 3 (.prime 43 [2] (.raise 75 79 [3, 2, 7, 2] (.tooSmall)) (.prime 47 [2, 3, 2] (.raise 72 73 [2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.tooSmall)))) (.prime 43 [2] (.raise 79 79 [] (.exp 4 (.assume 1) (.assume 2))) (.prime 47 [2, 3, 2] (.raise 75 79 [3, 2, 7, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 65 67 [5, 2] (.tooSmall)) (.exp 3 (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall))))))) (.prime 43 [2] (.exp 3 (.prime 47 [2, 3, 2] (.raise 60 61 [2] (.prime 67 [2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.exp 4 (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.above))) (.tooSmall))) (.prime 53 [2, 7, 2, 3, 2] (.raise 54 59 [2, 5, 2, 3, 2] (.tooSmall)) (.tooSmall))) (.prime 47 [2, 3, 2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 56 59 [2, 3, 2] (.tooSmall)) (.tooSmall)))) (.prime 47 [2, 3, 2] (.prime 53 [2, 7, 2, 3, 2] (.tooSmall) (.tooSmall)) (.tooSmall)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked106
    · exact checked107
    · exact checked108
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked110 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,1,true⟩, ⟨61,2,false⟩, ⟨73,1,false⟩],79), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨29,2,false⟩],37), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩],31)]) ?_ (tree := (.prime 31 [2] (.raise 33 37 [3, 2, 5, 2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 280 281 [2] (.exp 4 (.tooSmall) (.raise 349 349 [] (.exp 4 (.prime 353 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 351 353 [3, 2] (.tooSmall)))))) (.prime 43 [2] (.raise 163 163 [] (.exp 4 (.prime 167 [2, 3, 2] (.above) (.tooSmall)) (.raise 180 181 [2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 149 149 [] (.exp 4 (.prime 151 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 151 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 87 89 [3, 2] (.exp 4 (.tooSmall) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 61 [2] (.raise 76 79 [2, 7, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 72 73 [2] (.exp 4 (.tooSmall) (.prime 79 [2, 3, 2, 7, 2] (.assume 0) (.tooSmall)))) (.tooSmall)))))))) (.assume 1))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked99
    · exact checked103
    · exact checked109
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked111 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],53), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩],29)]) ?_ (tree := (.prime 29 [2, 5, 2, 3, 2] (.raise 51 53 [3, 2] (.exp 3 (.prime 59 [2, 5, 2, 3, 2] (.raise 923 929 [13, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1362 1367 [2, 29, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1374 1381 [2, 5, 2, 3, 2, 7, 2] (.tooSmall)))))) (.prime 61 [2] (.raise 372 373 [2] (.exp 4 (.tooSmall) (.prime 379 [2, 3, 2, 13, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 67 [2, 3, 2, 5, 2] (.raise 284 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 308 311 [2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 211 211 [] (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 73 [2] (.raise 179 179 [] (.prime 181 [2] (.above) (.tooSmall))) (.prime 79 [2, 3, 2, 7, 2] (.raise 162 163 [2] (.exp 4 (.tooSmall) (.raise 167 167 [] (.prime 173 [2, 13, 2, 3, 2] (.above) (.tooSmall))))) (.prime 83 [2, 3, 2] (.raise 142 149 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 131 131 [] (.prime 137 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 116 127 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 105 107 [3, 2] (.tooSmall)) (.tooSmall))))))))))) (.assume 0))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked98
    · exact checked110
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked112 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨173,1,false⟩] 853 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 857 [2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 878 881 [2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked113 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨229,2,false⟩] 389 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 391 397 [17, 2, 3, 2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked114 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 233 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 239 [2, 5, 2, 3, 2] (.raise 377 379 [13, 2] (.exp 4 (.tooSmall) (.raise 380 383 [2, 3, 2] (.tooSmall)))) (.prime 241 [2] (.raise 365 367 [5, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 358 359 [2] (.exp 4 (.tooSmall) (.raise 360 367 [2, 19, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 340 347 [2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 328 331 [2, 7, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 320 331 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 271 [2] (.raise 310 311 [2] (.exp 4 (.tooSmall) (.prime 313 [2] (.above) (.tooSmall)))) (.prime 277 [2, 3, 2, 5, 2] (.raise 309 311 [3, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 300 307 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 283 [2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 294 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.tooSmall))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked115 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 179 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨229,2,false⟩],389), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],233)]) ?_ (tree := (.prime 181 [2] (.raise 750 751 [2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 701 701 [] (.exp 4 (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 716 719 [2, 3, 2] (.tooSmall)))) (.prime 193 [2] (.raise 593 593 [] (.prime 599 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 197 [2, 3, 2] (.raise 566 569 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 574 577 [2, 5, 2] (.tooSmall)))) (.prime 199 [2] (.raise 534 541 [2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.prime 547 [2, 3, 2, 5, 2] (.exp 5 (.exp 2 (.exp 4 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 527 541 [17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 458 461 [2, 3, 2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 397 397 [] (.prime 401 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 233 [2, 3, 2] (.raise 388 389 [2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked113
    · exact checked114
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked116 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,1,true⟩, ⟨151,2,false⟩] 3581 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.exp 4 (.prime 3583 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 3585 3593 [3, 2, 17, 2, 37, 2, 3, 2] (.tooSmall))) (.raise 3587 3593 [17, 2, 37, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked117 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,true⟩, ⟨1093,2,false⟩, ⟨17,1,true⟩, ⟨151,2,false⟩] 3593 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 3596 3607 [2, 3, 2, 59, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked118 : Closed 1093 [⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,2,false⟩, ⟨17,1,true⟩, ⟨151,2,false⟩] 3593 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 3597 3607 [3, 2, 59, 2, 13, 2, 3, 2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked119 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨163,2,false⟩] 1297 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1299 1301 [3, 2] (.exp 2 (.tooSmall) (.prime 1303 [2] (.exp 1 (.exp 5 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.exp 5 (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.above))) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked120 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨193,1,false⟩] 569 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.exp 1 (.above) (.raise 570 571 [2] (.tooSmall))) (.raise 578 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked121 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨241,1,false⟩] 359 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.exp 1 (.above) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.raise 361 367 [19, 2, 3, 2, 5, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked122 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 251 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 257 [2, 11, 2, 3, 2] (.raise 341 347 [11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 329 331 [7, 2] (.exp 4 (.tooSmall) (.exp 1 (.above) (.prime 337 [2, 3, 2, 5, 2] (.above) (.tooSmall))))) (.prime 269 [2, 5, 2, 3, 2] (.raise 321 331 [3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 271 [2] (.raise 311 311 [] (.exp 4 (.exp 1 (.above) (.prime 313 [2] (.above) (.tooSmall))) (.raise 312 313 [2] (.exp 1 (.above) (.prime 317 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 277 [2, 3, 2, 5, 2] (.raise 310 311 [2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 301 307 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 283 [2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 295 307 [5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked123 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 197 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨241,1,false⟩],359), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],251)]) ?_ (tree := (.prime 199 [2] (.raise 537 541 [3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 544 547 [2, 5, 2] (.tooSmall)))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 530 541 [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 460 461 [2] (.exp 1 (.above) (.prime 463 [2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.exp 4 (.tooSmall) (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above))))))) (.tooSmall)))) (.prime 227 [2, 3, 2] (.raise 411 419 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 398 401 [2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 389 389 [] (.exp 4 (.exp 1 (.above) (.raise 390 397 [2, 17, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 392 397 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 239 [2, 5, 2, 3, 2] (.raise 378 379 [2] (.exp 4 (.exp 1 (.above) (.prime 383 [2, 3, 2] (.above) (.tooSmall))) (.raise 381 383 [3, 2] (.tooSmall)))) (.prime 241 [2] (.raise 366 367 [2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 359 359 [] (.assume 0)) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked121
    · exact checked122
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked124 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 167 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨193,1,false⟩],569), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],197)]) ?_ (tree := (.prime 173 [2, 13, 2, 3, 2] (.raise 1087 1087 [] (.exp 1 (.above) (.raise 1090 1091 [2] (.prime 1097 [2, 0, 2, 3, 2] (.exp 2 (.exp 1 (.tooSmall) (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.above)))) (.above)) (.tooSmall))))) (.prime 179 [2, 5, 2, 3, 2] (.raise 861 863 [3, 2] (.exp 4 (.exp 1 (.above) (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.exp 2 (.exp 1 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.raise 886 887 [2] (.exp 1 (.above) (.raise 888 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))))) (.prime 181 [2] (.raise 756 757 [2] (.exp 1 (.above) (.prime 761 [2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.exp 1 (.tooSmall) (.exp 4 (.exp 1 (.tooSmall) (.above)) (.above)))) (.above)) (.tooSmall)))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 706 709 [2, 7, 2] (.exp 4 (.tooSmall) (.raise 722 727 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 193 [2] (.raise 597 599 [3, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 569 569 [] (.assume 0)) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked120
    · exact checked123
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked125 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 157 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨163,2,false⟩],1297), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],167)]) ?_ (tree := (.prime 163 [2, 3, 2, 7, 2] (.raise 1735 1741 [5, 2, 3, 2, 37, 2] (.exp 4 (.exp 1 (.above) (.exp 2 (.exp 1 (.prime 1747 [2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 1743 1747 [3, 2, 5, 2] (.tooSmall))) (.raise 1744 1747 [2, 5, 2] (.tooSmall)))) (.raise 1866 1867 [2] (.exp 1 (.above) (.raise 1873 1873 [] (.exp 2 (.exp 1 (.prime 1877 [2, 3, 2] (.exp 5 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 1874 1877 [2, 3, 2] (.tooSmall))) (.raise 1876 1877 [2] (.exp 1 (.prime 1879 [2] (.exp 5 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall)) (.prime 1879 [2] (.exp 5 (.exp 4 (.exp 1 (.tooSmall) (.above)) (.above)) (.above)) (.prime 1889 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.above)))) (.tooSmall))))))))))) (.prime 167 [2, 3, 2] (.raise 1296 1297 [2] (.exp 1 (.above) (.assume 0))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked119
    · exact checked124
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked126 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩] 149 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,1,true⟩, ⟨151,2,false⟩],3581), ([⟨3,6,true⟩, ⟨5,8,true⟩, ⟨1093,2,false⟩, ⟨17,1,true⟩, ⟨151,2,false⟩],3593), ([⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,2,false⟩, ⟨17,1,true⟩, ⟨151,2,false⟩],3593), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],157)]) ?_ (tree := (.prime 151 [2] (.raise 4228 4229 [2] (.exp 4 (.exp 1 (.above) (.raise 4265 4271 [5, 2, 17, 2, 3, 2] (.exp 2 (.exp 1 (.tooSmall) (.raise 4272 4273 [2] (.prime 4283 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)))) (.raise 4280 4283 [2, 3, 2] (.exp 1 (.tooSmall) (.raise 4287 4289 [3, 2] (.prime 4297 [2, 7, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)))))))) (.raise 5214 5227 [2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2] (.exp 1 (.above) (.raise 5270 5273 [2, 3, 2] (.exp 2 (.exp 1 (.exp 4 (.tooSmall) (.raise 5279 5279 [] (.prime 5281 [2] (.above) (.tooSmall)))) (.raise 5282 5297 [2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 67, 2, 3, 2] (.tooSmall))) (.raise 5294 5297 [2, 3, 2] (.exp 1 (.exp 4 (.tooSmall) (.raise 5302 5303 [2] (.tooSmall))) (.raise 5305 5309 [5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 5313 5323 [3, 2, 5, 2, 13, 2, 3, 2, 17, 2] (.tooSmall)))))))))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 3555 3557 [3, 2] (.exp 1 (.above) (.raise 3581 3581 [] (.exp 2 (.assume 0) (.raise 3592 3593 [2] (.exp 1 (.assume 1) (.assume 2))))))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked116
    · exact checked117
    · exact checked118
    · exact checked125
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked127 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨293,1,false⟩] 307 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 3760 3761 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 3772 3779 [2, 7, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 3932 3943 [2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.raise 3945 3947 [3, 2] (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked128 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨347,2,false⟩] 349 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1270 1277 [2, 31, 2, 19, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked129 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨421,1,true⟩] 769 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 773 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked130 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨421,2,false⟩] 773 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked131 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 491 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 612 613 [2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 600 601 [2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 594 599 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 585 587 [3, 2] (.tooSmall)) (.prime 523 [2] (.raise 570 571 [2] (.exp 4 (.tooSmall) (.prime 577 [2, 3, 2, 5, 2] (.above) (.tooSmall)))) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 568 569 [2] (.prime 571 [2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall))) (.prime 547 [2, 3, 2, 5, 2] (.raise 548 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.tooSmall)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked132 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 431 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],491)]) ?_ (tree := (.prime 433 [2] (.raise 741 743 [3, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 732 733 [2] (.exp 4 (.tooSmall) (.raise 735 739 [3, 2, 11, 2] (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 718 719 [2] (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))) (.prime 449 [2, 5, 2, 3, 2] (.raise 708 709 [2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 690 691 [2] (.exp 4 (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)) (.raise 693 701 [3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 672 673 [2] (.exp 4 (.prime 677 [2, 3, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)) (.raise 675 677 [3, 2] (.tooSmall)))) (.prime 463 [2] (.raise 664 673 [2, 5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 662 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 654 659 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 632 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 618 619 [2] (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked131
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked133 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 349 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨421,1,true⟩],769), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨421,2,false⟩],773), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],431)]) ?_ (tree := (.prime 353 [2, 3, 2] (.raise 1232 1237 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 1244 1249 [2, 3, 2, 29, 2] (.tooSmall)))) (.prime 359 [2, 5, 2, 3, 2] (.raise 1184 1187 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 1196 1201 [2, 3, 2, 11, 2] (.tooSmall)))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1132 1151 [2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 1059 1061 [3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 1004 1009 [2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.raise 1012 1013 [2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 970 971 [2] (.prime 977 [2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 389 [2, 5, 2, 3, 2] (.raise 945 947 [3, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 904 907 [2, 5, 2] (.exp 4 (.tooSmall) (.raise 910 911 [2] (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))))) (.prime 401 [2, 3, 2] (.raise 864 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 846 853 [2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 812 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 421 [2] (.raise 779 787 [19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 769 769 [] (.exp 4 (.assume 0) (.raise 772 773 [2] (.assume 1)))) (.assume 2))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked129
    · exact checked130
    · exact checked132
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked134 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 307 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨347,2,false⟩],349), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],349)]) ?_ (tree := (.prime 311 [2, 3, 2] (.raise 2436 2437 [2] (.exp 2 (.tooSmall) (.raise 2441 2441 [] (.prime 2447 [2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))) (.prime 313 [2] (.raise 2210 2213 [2, 3, 2] (.exp 2 (.tooSmall) (.raise 2214 2221 [2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 317 [2, 3, 2] (.raise 2069 2069 [] (.exp 4 (.exp 2 (.prime 2081 [2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 2073 2081 [3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall))) (.raise 2114 2129 [2, 3, 2, 29, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 1910 1913 [2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.prime 1931 [2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.raise 1947 1949 [3, 2] (.exp 2 (.tooSmall) (.raise 1950 1951 [2] (.tooSmall)))))) (.prime 337 [2, 3, 2, 5, 2] (.raise 1545 1549 [3, 2, 7, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1408 1409 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 1410 1423 [2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2] (.tooSmall))) (.raise 1426 1427 [2] (.exp 2 (.tooSmall) (.prime 1429 [2] (.above) (.tooSmall)))))) (.prime 349 [2] (.assume 0) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked128
    · exact checked133
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked135 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,true⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨277,2,false⟩] 23041 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 23053 [2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 23066 23071 [2, 3, 2, 17, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked136 : Closed 1093 [⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨277,2,false⟩] 23269 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.exp 4 (.tooSmall) (.raise 23286 23291 [2, 11, 2, 3, 2] (.tooSmall))) (.raise 23305 23311 [5, 2, 3, 2, 11, 2] (.exp 4 (.prime 23321 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)) (.raise 23330 23333 [2, 3, 2] (.prime 23339 [2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.prime 23357 [2, 17, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 11, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked137 : Closed 1093 [⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨281,3,false⟩, ⟨10589,1,false⟩] 10597 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked138 : Closed 1093 [⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,1,true⟩, ⟨17,2,true⟩, ⟨293,2,false⟩] 4133 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 4138 4139 [2] (.prime 4153 [2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2] (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked139 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨293,2,false⟩] 4133 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 4145 4153 [5, 2, 11, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.prime 4157 [2, 3, 2] (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked140 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,2,true⟩, ⟨337,1,true⟩] 1433 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1439 [2, 5, 2, 3, 2] (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked141 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨337,2,false⟩] 1451 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.prime 1453 [2] (.above) (.tooSmall)) (.raise 1453 1453 [] (.prime 1459 [2, 3, 2, 31, 2] (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked142 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨401,2,false⟩] 859 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 863 [2, 3, 2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked143 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 491 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 616 617 [2] (.prime 619 [2] (.exp 5 (.tooSmall) (.exp 2 (.exp 1 (.tooSmall) (.above)) (.above))) (.tooSmall))) (.prime 503 [2, 3, 2] (.raise 604 607 [2, 5, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 599 599 [] (.prime 601 [2] (.above) (.tooSmall))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 589 593 [19, 2, 3, 2] (.tooSmall)) (.prime 523 [2] (.raise 574 577 [2, 5, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 572 577 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 547 [2, 3, 2, 5, 2] (.raise 551 557 [19, 2, 7, 2, 3, 2] (.tooSmall)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked144 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 409 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],491)]) ?_ (tree := (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 820 821 [2] (.exp 4 (.prime 823 [2] (.exp 5 (.tooSmall) (.exp 2 (.exp 1 (.tooSmall) (.above)) (.above))) (.tooSmall)) (.raise 824 827 [2, 3, 2] (.tooSmall)))) (.prime 421 [2] (.raise 787 787 [] (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 776 787 [2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 433 [2] (.raise 747 751 [3, 2, 7, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 739 739 [] (.exp 4 (.prime 743 [2, 3, 2] (.above) (.tooSmall)) (.raise 741 743 [3, 2] (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 724 727 [2, 5, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 714 719 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 696 701 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 678 683 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 463 [2] (.raise 669 673 [3, 2, 11, 2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 667 673 [23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 659 659 [] (.prime 661 [2] (.above) (.tooSmall))) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 637 641 [7, 2, 3, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 623 631 [7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked143
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked145 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 347 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨401,2,false⟩],859), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],409)]) ?_ (tree := (.prime 349 [2] (.raise 1291 1291 [] (.exp 2 (.prime 1297 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 1292 1297 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 353 [2, 3, 2] (.raise 1251 1259 [3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1264 1277 [2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall)))) (.prime 359 [2, 5, 2, 3, 2] (.raise 1202 1213 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 1214 1217 [2, 3, 2] (.tooSmall)))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1148 1151 [2, 3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 1073 1087 [29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 1017 1019 [3, 2] (.exp 4 (.tooSmall) (.raise 1024 1031 [2, 5, 2, 13, 2, 3, 2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 982 983 [2] (.prime 991 [2, 5, 2, 3, 2, 23, 2] (.exp 2 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.tooSmall))) (.prime 389 [2, 5, 2, 3, 2] (.raise 956 967 [2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 915 919 [3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 920 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 873 877 [3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 878 881 [2, 3, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 855 857 [3, 2] (.exp 4 (.tooSmall) (.raise 859 859 [] (.assume 0)))) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked142
    · exact checked144
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked146 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 307 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,2,true⟩, ⟨337,1,true⟩],1433), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨337,2,false⟩],1451), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],347)]) ?_ (tree := (.exp 1 (.above) (.prime 311 [2, 3, 2] (.raise 2511 2521 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 313 [2] (.raise 2271 2273 [3, 2] (.exp 2 (.exp 1 (.tooSmall) (.raise 2274 2281 [2, 5, 2, 3, 2, 43, 2] (.tooSmall))) (.raise 2276 2281 [2, 3, 2, 43, 2] (.tooSmall)))) (.prime 317 [2, 3, 2] (.raise 2123 2129 [11, 2, 5, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.exp 1 (.tooSmall) (.prime 2131 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.raise 2170 2179 [2, 13, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 1956 1973 [2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1995 1997 [3, 2] (.exp 2 (.exp 1 (.tooSmall) (.prime 1999 [2] (.exp 5 (.tooSmall) (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above))) (.tooSmall))) (.raise 1998 1999 [2] (.exp 1 (.tooSmall) (.raise 2000 2003 [2, 3, 2] (.tooSmall)))))))) (.prime 337 [2, 3, 2, 5, 2] (.raise 1574 1579 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1433 1433 [] (.exp 4 (.exp 2 (.assume 0) (.raise 1435 1439 [5, 2, 3, 2] (.tooSmall))) (.raise 1451 1451 [] (.assume 1)))) (.assume 2))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked140
    · exact checked141
    · exact checked145
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked147 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 283 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,1,true⟩, ⟨17,2,true⟩, ⟨293,2,false⟩],4133), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨293,2,false⟩],4133), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],307)]) ?_ (tree := (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 8124 8147 [2, 5, 2, 3, 2, 11, 2, 47, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, 17, 2, 3, 2] (.exp 1 (.above) (.raise 8261 8263 [11, 2] (.exp 2 (.exp 1 (.prime 8269 [2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 8289 8291 [3, 2] (.exp 1 (.prime 8293 [2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 8295 8297 [3, 2] (.prime 8311 [2, 43, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 8319 8329 [3, 2, 53, 2, 7, 2, 3, 2, 11, 2] (.exp 1 (.tooSmall) (.raise 8347 8353 [17, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.prime 8363 [2, 3, 2, 61, 2, 13, 2, 3, 2] (.exp 4 (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)))))))))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 3911 3911 [] (.exp 4 (.exp 1 (.above) (.raise 3942 3943 [2] (.exp 2 (.exp 1 (.tooSmall) (.raise 3948 3967 [2, 11, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 17, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 3955 3967 [5, 2, 3, 2, 37, 2, 17, 2, 3, 2, 5, 2] (.tooSmall))))) (.raise 4096 4099 [2, 17, 2] (.exp 1 (.above) (.raise 4131 4133 [3, 2] (.exp 2 (.exp 1 (.tooSmall) (.assume 0)) (.assume 1))))))) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked138
    · exact checked139
    · exact checked146
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked148 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 281 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨281,3,false⟩, ⟨10589,1,false⟩],10597), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],283)]) ?_ (tree := (.prime 283 [2] (.raise 9052 9059 [2, 11, 2, 5, 2, 3, 2] (.exp 4 (.exp 1 (.above) (.raise 9223 9227 [23, 2, 3, 2] (.exp 2 (.exp 1 (.tooSmall) (.raise 9258 9277 [2, 47, 2, 3, 2, 59, 2, 5, 2, 3, 2, 13, 2, 73, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 9294 9311 [2, 5, 2, 3, 2, 17, 2, 71, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.exp 1 (.tooSmall) (.raise 9330 9337 [2, 7, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.prime 9341 [2, 3, 2] (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))))))))) (.raise 10219 10223 [11, 2, 3, 2] (.exp 1 (.above) (.raise 10437 10453 [3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2] (.exp 2 (.exp 1 (.tooSmall) (.raise 10482 10487 [2, 11, 2, 3, 2] (.exp 1 (.prime 10499 [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 10491 10499 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall))))) (.raise 10529 10529 [] (.exp 1 (.prime 10531 [2] (.exp 4 (.exp 5 (.tooSmall) (.above)) (.above)) (.prime 10559 [2, 3, 2, 5, 2, 41, 2, 3, 2, 83, 2, 13, 2, 3, 2, 53, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.raise 10575 10589 [3, 2, 7, 2, 71, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.prime 10597 [2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.assume 0)) (.tooSmall)))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked137
    · exact checked147
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked149 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩] 277 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,true⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨277,2,false⟩],23041), ([⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,2,false⟩, ⟨17,2,true⟩, ⟨277,2,false⟩],23269), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],281)]) ?_ (tree := (.prime 281 [2, 3, 2] (.raise 16872 16879 [2, 47, 2, 3, 2, 7, 2] (.exp 4 (.exp 1 (.above) (.raise 17475 17477 [3, 2] (.exp 2 (.exp 1 (.tooSmall) (.raise 17601 17609 [3, 2, 29, 2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.raise 17627 17627 [] (.prime 17657 [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 127, 2, 3, 2] (.above) (.tooSmall)))))) (.raise 17735 17737 [5, 2] (.exp 1 (.tooSmall) (.raise 17864 17881 [2, 3, 2, 17, 2, 107, 2, 3, 2, 61, 2, 5, 2, 3, 2, 19, 2] (.exp 1 (.tooSmall) (.raise 17891 17891 [] (.prime 17903 [2, 29, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.above) (.tooSmall)))))))))) (.raise 21605 21611 [5, 2, 17, 2, 3, 2] (.exp 1 (.above) (.raise 22605 22613 [3, 2, 13, 2, 23, 2, 3, 2] (.exp 2 (.exp 1 (.exp 4 (.tooSmall) (.raise 22629 22637 [3, 2, 7, 2, 13, 2, 3, 2] (.tooSmall))) (.raise 22817 22817 [] (.exp 1 (.exp 4 (.prime 22853 [2, 19, 2, 3, 2, 29, 2, 5, 2, 3, 2, 37, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 53, 2, 3, 2, 11, 2, 73, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 22841 22853 [7, 2, 53, 2, 3, 2, 11, 2, 73, 2, 3, 2] (.tooSmall))) (.raise 22859 22859 [] (.exp 4 (.prime 22861 [2] (.above) (.prime 22871 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall))) (.raise 22884 22901 [2, 5, 2, 3, 2, 47, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))))))) (.raise 23041 23041 [] (.exp 1 (.assume 0) (.raise 23260 23269 [2, 7, 2, 43, 2, 3, 2, 53, 2] (.assume 1)))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked135
    · exact checked136
    · exact checked148
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked150 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,4,true⟩, ⟨293,2,false⟩, ⟨19421,1,false⟩] 19423 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked151 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,4,true⟩, ⟨293,2,false⟩] 19423 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 19427 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 19429 [2] (.exp 4 (.tooSmall) (.above)) (.prime 19433 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 19441 [2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked152 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,5,false⟩, ⟨293,2,false⟩] 19421 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 19673 19681 [103, 2, 5, 2, 3, 2, 11, 2] (.prime 19687 [2, 3, 2, 5, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 19697 [2, 3, 2, 7, 2, 47, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 19699 [2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 19709 [2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked153 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,6,false⟩, ⟨313,2,false⟩, ⟨3709,1,true⟩] 3719 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked154 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,2,false⟩, ⟨17,4,true⟩, ⟨349,2,false⟩] 1667 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1669 [2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked155 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,2,false⟩, ⟨17,5,false⟩, ⟨349,2,false⟩] 1667 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1668 1669 [2] (.prime 1693 [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.exp 5 (.tooSmall) (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked156 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨389,2,false⟩] 1117 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1123 [2, 3, 2, 19, 2] (.exp 2 (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.exp 5 (.exp 3 (.tooSmall) (.above)) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked157 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨443,2,false⟩, ⟨827,2,false⟩] 829 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked158 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨541,1,false⟩] 547 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 616 617 [2] (.exp 4 (.prime 619 [2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above)))) (.tooSmall)) (.prime 619 [2] (.exp 5 (.exp 2 (.exp 3 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.above)) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked159 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨571,2,false⟩] 577 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 582 587 [2, 11, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked160 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 449 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨541,1,false⟩],547), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨571,2,false⟩],577)]) ?_ (tree := (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 803 809 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 779 787 [19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 463 [2] (.raise 767 769 [13, 2] (.exp 4 (.tooSmall) (.raise 770 773 [2, 3, 2] (.tooSmall)))) (.prime 467 [2, 3, 2] (.raise 764 769 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 754 757 [2, 5, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 724 727 [2, 5, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 707 709 [7, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 699 701 [3, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 683 683 [] (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 509 [2, 5, 2, 3, 2] (.raise 676 677 [2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 663 673 [3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 523 [2] (.raise 644 647 [2, 3, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 643 643 [] (.prime 647 [2, 3, 2] (.above) (.tooSmall))) (.prime 547 [2, 3, 2, 5, 2] (.assume 0) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 610 613 [2, 13, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 596 599 [2, 3, 2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 591 593 [3, 2] (.tooSmall)) (.prime 571 [2] (.raise 583 587 [11, 2, 3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.assume 1) (.tooSmall))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked158
    · exact checked159
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked161 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 397 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨443,2,false⟩, ⟨827,2,false⟩],829), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],449)]) ?_ (tree := (.prime 401 [2, 3, 2] (.raise 1048 1049 [2] (.exp 4 (.prime 1051 [2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)) (.raise 1055 1061 [5, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 1021 1021 [] (.exp 4 (.prime 1031 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)) (.raise 1027 1031 [13, 2, 3, 2] (.tooSmall)))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 973 977 [7, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 978 983 [2, 11, 2, 3, 2] (.tooSmall)))) (.prime 421 [2] (.raise 925 929 [5, 2, 3, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 911 911 [] (.exp 4 (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.above) (.tooSmall)) (.raise 916 919 [2, 7, 2] (.tooSmall)))) (.prime 433 [2] (.raise 872 877 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 860 863 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.above) (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 840 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 826 827 [2] (.prime 829 [2] (.assume 0) (.tooSmall))) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked157
    · exact checked160
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked162 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 353 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨389,2,false⟩],1117), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],397)]) ?_ (tree := (.prime 359 [2, 5, 2, 3, 2] (.raise 1559 1559 [] (.exp 4 (.exp 2 (.exp 3 (.prime 1567 [2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 1561 1567 [7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 1561 1567 [7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 1579 1579 [] (.exp 2 (.exp 3 (.prime 1583 [2, 3, 2] (.above) (.tooSmall)) (.raise 1580 1583 [2, 3, 2] (.tooSmall))) (.raise 1581 1583 [3, 2] (.exp 3 (.tooSmall) (.prime 1597 [2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2] (.above) (.tooSmall)))))))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1469 1471 [13, 2] (.exp 2 (.tooSmall) (.exp 3 (.prime 1481 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 1472 1481 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))))) (.prime 373 [2, 3, 2, 7, 2] (.raise 1348 1361 [2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 1261 1277 [13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 383 [2, 3, 2] (.raise 1207 1213 [17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 1168 1171 [2, 7, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 1108 1109 [2] (.exp 4 (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)) (.raise 1116 1117 [2] (.assume 0)))) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked156
    · exact checked161
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked163 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 317 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,2,false⟩, ⟨17,4,true⟩, ⟨349,2,false⟩],1667), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,2,false⟩, ⟨17,5,false⟩, ⟨349,2,false⟩],1667), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],353)]) ?_ (tree := (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 3119 3119 [] (.exp 4 (.exp 2 (.exp 3 (.prime 3121 [2] (.above) (.tooSmall)) (.raise 3125 3137 [5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall))) (.raise 3127 3137 [53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall))) (.raise 3218 3221 [2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 3225 3229 [3, 2, 7, 2] (.tooSmall))) (.raise 3227 3229 [7, 2] (.exp 3 (.tooSmall) (.raise 3234 3251 [2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)))))))) (.prime 337 [2, 3, 2, 5, 2] (.raise 2249 2251 [13, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 2253 2267 [3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.tooSmall))) (.raise 2254 2267 [2, 5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.tooSmall)))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1971 1973 [3, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 1974 1979 [2, 5, 2, 3, 2] (.tooSmall))) (.raise 1974 1979 [2, 5, 2, 3, 2] (.tooSmall))) (.raise 2006 2011 [2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.raise 2012 2017 [2, 3, 2, 5, 2] (.tooSmall))))))) (.prime 349 [2] (.raise 1712 1721 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 1642 1657 [2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 1664 1667 [2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.assume 0) (.assume 1)))))) (.assume 2))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked154
    · exact checked155
    · exact checked162
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked164 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 307 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,6,false⟩, ⟨313,2,false⟩, ⟨3709,1,true⟩],3719), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],317)]) ?_ (tree := (.prime 311 [2, 3, 2] (.raise 4816 4817 [2] (.exp 2 (.exp 3 (.prime 4831 [2, 61, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall)) (.raise 4831 4831 [] (.prime 4861 [2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.above) (.tooSmall)))) (.raise 4835 4861 [5, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.tooSmall)))) (.prime 313 [2] (.raise 4005 4007 [3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 4016 4019 [2, 3, 2] (.tooSmall))) (.raise 4019 4019 [] (.exp 3 (.prime 4021 [2] (.above) (.tooSmall)) (.raise 4029 4049 [3, 2, 29, 2, 37, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)))))) (.prime 317 [2, 3, 2] (.raise 3566 3571 [2, 3, 2, 43, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 3574 3581 [2, 5, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 3576 3581 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 3585 3593 [3, 2, 17, 2, 37, 2, 3, 2] (.tooSmall))))) (.raise 3700 3701 [2] (.exp 2 (.exp 3 (.tooSmall) (.raise 3709 3709 [] (.prime 3719 [2, 3, 2, 47, 2, 5, 2, 3, 2] (.exp 5 (.exp 3 (.tooSmall) (.assume 0)) (.above)) (.tooSmall)))) (.raise 3711 3719 [3, 2, 47, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 3720 3727 [2, 61, 2, 3, 2, 5, 2] (.tooSmall)))))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked153
    · exact checked163
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked165 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,5,false⟩, ⟨293,1,true⟩] 19949 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.prime 19961 [2, 71, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 20104 20107 [2, 5, 2] (.exp 1 (.prime 20113 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.prime 20117 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 20123 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.raise 20137 20143 [13, 2, 3, 2, 11, 2] (.prime 20147 [2, 3, 2] (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above)) (.prime 20149 [2] (.exp 3 (.tooSmall) (.above)) (.prime 20161 [2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.above)) (.prime 20173 [2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.above) (.exp 3 (.exp 5 (.tooSmall) (.above)) (.above))))) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked166 : Closed 1093 [⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,1,true⟩, ⟨17,5,true⟩, ⟨293,2,false⟩] 26293 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 26297 [2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.above) (.above))) (.tooSmall)) (.raise 26308 26309 [2] (.prime 26317 [2, 83, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.above)) (.prime 26321 [2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.prime 26339 [2, 11, 2, 3, 2, 7, 2, 113, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.above) (.exp 5 (.exp 1 (.tooSmall) (.above)) (.above)))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked167 : Closed 1093 [⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,1,true⟩, ⟨17,6,false⟩, ⟨293,2,false⟩] 26293 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 26307 26309 [3, 2] (.exp 4 (.prime 26317 [2, 83, 2, 3, 2, 5, 2] (.exp 1 (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.above)) (.prime 26321 [2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.prime 26339 [2, 11, 2, 3, 2, 7, 2, 113, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.above) (.exp 3 (.exp 5 (.tooSmall) (.above)) (.above)))) (.tooSmall)))) (.raise 26335 26339 [5, 2, 3, 2] (.prime 26347 [2, 7, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.above)) (.prime 26357 [2, 3, 2, 13, 2, 19, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.above) (.above))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked168 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨293,2,false⟩] 25523 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,1,true⟩, ⟨17,5,true⟩, ⟨293,2,false⟩],26293), ([⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,1,true⟩, ⟨17,6,false⟩, ⟨293,2,false⟩],26293)]) ?_ (tree := (.exp 3 (.exp 1 (.exp 4 (.tooSmall) (.raise 25532 25537 [2, 3, 2, 5, 2] (.tooSmall))) (.raise 25776 25793 [2, 149, 2, 3, 2, 7, 2, 19, 2, 3, 2, 107, 2, 17, 2, 3, 2] (.exp 1 (.exp 4 (.tooSmall) (.raise 25802 25819 [2, 3, 2, 5, 2, 131, 2, 3, 2, 53, 2, 83, 2, 3, 2, 11, 2] (.tooSmall))) (.raise 25830 25841 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.prime 25847 [2, 43, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.above) (.above))) (.tooSmall)) (.raise 25857 25867 [3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.prime 25873 [2, 3, 2, 41, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)))))))) (.raise 25945 25951 [5, 2, 3, 2, 7, 2] (.exp 1 (.exp 3 (.exp 4 (.tooSmall) (.raise 25972 25981 [2, 19, 2, 5, 2, 3, 2, 83, 2] (.tooSmall))) (.raise 25971 25981 [3, 2, 19, 2, 5, 2, 3, 2, 83, 2] (.exp 4 (.tooSmall) (.raise 25998 25999 [2] (.prime 26003 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 26224 26227 [2, 5, 2] (.exp 1 (.exp 3 (.exp 4 (.tooSmall) (.raise 26251 26251 [] (.prime 26261 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.above) (.tooSmall)))) (.raise 26251 26251 [] (.exp 4 (.prime 26261 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.above) (.tooSmall)) (.raise 26278 26293 [2, 11, 2, 41, 2, 3, 2, 5, 2, 97, 2, 3, 2, 61, 2] (.tooSmall))))) (.raise 26280 26293 [2, 41, 2, 3, 2, 5, 2, 97, 2, 3, 2, 61, 2] (.exp 3 (.assume 0) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked166
    · exact checked167
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked169 : Closed 1093 [⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,2,false⟩, ⟨17,5,false⟩, ⟨293,2,false⟩] 26879 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.exp 4 (.prime 26881 [2] (.exp 1 (.tooSmall) (.above)) (.prime 26891 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall))) (.raise 26899 26903 [37, 2, 3, 2] (.prime 26921 [2, 5, 2, 3, 2, 71, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)))) (.raise 26899 26903 [37, 2, 3, 2] (.exp 4 (.prime 26921 [2, 5, 2, 3, 2, 71, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)) (.raise 26928 26947 [2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked170 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨293,2,false⟩] 24247 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨293,2,false⟩],25523), ([⟨3,6,true⟩, ⟨5,10,false⟩, ⟨1093,2,false⟩, ⟨17,5,false⟩, ⟨293,2,false⟩],26879)]) ?_ (tree := (.exp 1 (.above) (.raise 25506 25523 [2, 23, 2, 3, 2, 97, 2, 31, 2, 3, 2, 17, 2, 13, 2, 3, 2] (.exp 2 (.assume 0) (.raise 26062 26083 [2, 67, 2, 5, 2, 3, 2, 131, 2, 29, 2, 3, 2, 5, 2, 89, 2, 3, 2, 11, 2] (.exp 3 (.exp 1 (.exp 4 (.tooSmall) (.raise 26089 26099 [7, 2, 3, 2, 97, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 26344 26347 [2, 5, 2] (.exp 1 (.exp 4 (.tooSmall) (.raise 26371 26371 [] (.prime 26387 [2, 3, 2, 5, 2, 13, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.above) (.tooSmall)))) (.raise 26401 26407 [17, 2, 3, 2, 5, 2] (.exp 4 (.prime 26417 [2, 3, 2, 7, 2, 61, 2, 3, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)) (.raise 26428 26431 [2, 13, 2] (.prime 26437 [2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.above)) (.prime 26449 [2, 3, 2, 137, 2, 31, 2, 3, 2, 53, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall))))))))) (.raise 26521 26539 [11, 2, 3, 2, 5, 2, 41, 2, 3, 2, 43, 2, 13, 2, 3, 2, 7, 2] (.exp 1 (.exp 3 (.exp 4 (.tooSmall) (.raise 26548 26557 [2, 139, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 26548 26557 [2, 139, 2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 26576 26591 [2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall))))) (.raise 26812 26813 [2] (.exp 1 (.exp 3 (.exp 4 (.tooSmall) (.raise 26840 26849 [2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 26840 26849 [2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 26868 26879 [2, 97, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall))))) (.raise 26871 26879 [3, 2, 7, 2, 5, 2, 3, 2] (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked168
    · exact checked169
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked171 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨311,2,false⟩] 4229 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.exp 1 (.tooSmall) (.raise 4235 4241 [5, 2, 19, 2, 3, 2] (.tooSmall))) (.raise 4239 4241 [3, 2] (.exp 1 (.prime 4243 [2] (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above)))) (.tooSmall)) (.raise 4247 4253 [31, 2, 7, 2, 3, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked172 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨317,1,true⟩] 3251 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.raise 3254 3257 [2, 3, 2] (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked173 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨317,1,true⟩] 3253 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.exp 1 (.tooSmall) (.raise 3256 3257 [2] (.prime 3259 [2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)))) (.raise 3259 3259 [] (.exp 1 (.prime 3271 [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall)) (.raise 3263 3271 [13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked174 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨317,2,false⟩] 3251 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 3351 3359 [3, 2, 7, 2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.prime 3361 [2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 3363 3371 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)))) (.raise 3360 3361 [2] (.exp 3 (.exp 1 (.tooSmall) (.raise 3365 3371 [5, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 3368 3371 [2, 3, 2] (.exp 1 (.tooSmall) (.raise 3372 3373 [2] (.prime 3389 [2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 1 (.exp 5 (.tooSmall) (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above))) (.exp 5 (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.above))) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked175 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨349,2,false⟩] 1699 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.exp 1 (.prime 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 1700 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 1701 1709 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked176 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨367,2,false⟩] 1373 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.prime 1381 [2, 5, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)) (.raise 1374 1381 [2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked177 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨397,1,true⟩] 1061 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1063 [2] (.exp 5 (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above)) (.above)) (.above)) (.prime 1069 [2, 3, 2, 11, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked178 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨397,2,false⟩] 1069 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1087 [2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.exp 5 (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above))) (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above)) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked179 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,true⟩, ⟨1093,1,true⟩, ⟨17,5,true⟩, ⟨431,2,false⟩, ⟨881,1,true⟩] 883 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked180 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨431,2,false⟩] 883 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 887 [2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.exp 3 (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.above)))) (.above))))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked181 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨467,2,false⟩, ⟨761,1,true⟩] 769 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.exp 3 (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above)) (.above)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked182 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨571,2,false⟩, ⟨587,2,false⟩] 593 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked183 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 479 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨571,2,false⟩, ⟨587,2,false⟩],593)]) ?_ (tree := (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 731 733 [17, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 713 719 [23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 705 709 [3, 2, 7, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 689 691 [13, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 681 683 [3, 2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 669 673 [3, 2, 11, 2] (.tooSmall)) (.prime 523 [2] (.raise 649 653 [11, 2, 3, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 648 653 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 547 [2, 3, 2, 5, 2] (.raise 621 631 [3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 614 617 [2, 3, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 601 601 [] (.exp 4 (.prime 607 [2, 3, 2, 5, 2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above)))) (.above)) (.tooSmall)) (.raise 602 607 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 569 [2, 5, 2, 3, 2] (.raise 595 599 [5, 2, 3, 2] (.tooSmall)) (.prime 571 [2] (.raise 588 593 [2, 19, 2, 3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 586 587 [2] (.prime 593 [2, 19, 2, 3, 2] (.exp 2 (.assume 0) (.above)) (.tooSmall))) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall) (.tooSmall))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked182
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked184 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 433 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨467,2,false⟩, ⟨761,1,true⟩],769), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],479)]) ?_ (tree := (.prime 439 [2, 3, 2, 19, 2] (.raise 869 877 [11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 443 [2, 3, 2] (.raise 849 853 [3, 2, 23, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 835 839 [5, 2, 3, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 811 811 [] (.exp 4 (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.above) (.tooSmall)) (.raise 814 821 [2, 5, 2, 19, 2, 3, 2] (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 786 787 [2] (.exp 4 (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.above)) (.tooSmall)) (.raise 789 797 [3, 2, 7, 2, 13, 2, 3, 2] (.tooSmall)))) (.prime 463 [2] (.raise 775 787 [5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 772 773 [2] (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 3 (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.above)))) (.tooSmall))) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 761 761 [] (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.exp 5 (.exp 2 (.assume 0) (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above))) (.above)) (.tooSmall))) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked181
    · exact checked183
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked185 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 401 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,true⟩, ⟨1093,1,true⟩, ⟨17,5,true⟩, ⟨431,2,false⟩, ⟨881,1,true⟩],883), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨431,2,false⟩],883), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],433)]) ?_ (tree := (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 1034 1039 [2, 3, 2, 17, 2] (.exp 4 (.tooSmall) (.raise 1040 1049 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 984 991 [2, 5, 2, 3, 2, 23, 2] (.exp 4 (.tooSmall) (.prime 997 [2, 3, 2, 5, 2] (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above))) (.above)) (.above)) (.tooSmall)))) (.prime 421 [2] (.raise 936 937 [2] (.prime 941 [2, 3, 2] (.exp 5 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above)))) (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.exp 3 (.tooSmall) (.above)) (.above))) (.above))) (.tooSmall))) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 921 929 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 433 [2] (.raise 881 881 [] (.prime 883 [2] (.exp 5 (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.exp 3 (.assume 0) (.above)) (.above))) (.above)) (.above)) (.assume 1))) (.assume 2))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked179
    · exact checked180
    · exact checked184
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked186 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 373 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨397,1,true⟩],1061), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨397,2,false⟩],1069), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],401)]) ?_ (tree := (.prime 379 [2, 3, 2, 13, 2] (.raise 1281 1283 [3, 2] (.exp 4 (.exp 2 (.prime 1289 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.tooSmall)) (.prime 1289 [2, 5, 2, 3, 2] (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.raise 1293 1297 [3, 2, 5, 2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 1226 1229 [2, 3, 2] (.exp 2 (.tooSmall) (.prime 1231 [2] (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.above))))) (.tooSmall)))) (.prime 389 [2, 5, 2, 3, 2] (.raise 1185 1187 [3, 2] (.exp 2 (.prime 1193 [2, 29, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.tooSmall)) (.prime 1193 [2, 29, 2, 3, 2] (.above) (.tooSmall)))) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 1123 1123 [] (.exp 4 (.prime 1129 [2, 3, 2, 7, 2] (.above) (.tooSmall)) (.raise 1131 1151 [3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 1061 1061 [] (.exp 4 (.assume 0) (.raise 1068 1069 [2] (.assume 1)))) (.assume 2))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked177
    · exact checked178
    · exact checked185
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked187 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 353 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨367,2,false⟩],1373), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],373)]) ?_ (tree := (.prime 359 [2, 5, 2, 3, 2] (.raise 1590 1597 [2, 37, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 1610 1613 [2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.prime 1619 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.exp 3 (.exp 1 (.tooSmall) (.prime 1619 [2, 5, 2, 3, 2] (.exp 5 (.exp 1 (.tooSmall) (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above))) (.above)) (.tooSmall))) (.raise 1614 1619 [2, 5, 2, 3, 2] (.tooSmall))))))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1496 1499 [2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.prime 1511 [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above))) (.tooSmall)) (.prime 1511 [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall))))) (.prime 373 [2, 3, 2, 7, 2] (.raise 1371 1373 [3, 2] (.exp 2 (.exp 3 (.tooSmall) (.prime 1381 [2, 5, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall))) (.assume 0))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked176
    · exact checked186
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked188 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 331 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨349,2,false⟩],1699), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],353)]) ?_ (tree := (.prime 337 [2, 3, 2, 5, 2] (.raise 2313 2333 [3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 2020 2027 [2, 43, 2, 7, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.raise 2028 2029 [2] (.prime 2039 [2, 3, 2, 19, 2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 1 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.exp 3 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.above))))) (.tooSmall)))))) (.raise 2057 2063 [11, 2, 29, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.prime 2069 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 2065 2069 [5, 2, 3, 2] (.tooSmall)))))))) (.prime 349 [2] (.raise 1748 1753 [2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.exp 1 (.prime 1759 [2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 1754 1759 [2, 3, 2, 7, 2] (.tooSmall)))))) (.prime 353 [2, 3, 2] (.raise 1676 1693 [2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.raise 1699 1699 [] (.exp 2 (.assume 0) (.raise 1701 1709 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)))))) (.assume 1)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked175
    · exact checked187
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked189 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 313 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,4,false⟩, ⟨317,1,true⟩],3251), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨317,1,true⟩],3253), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨317,2,false⟩],3251), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],331)]) ?_ (tree := (.prime 317 [2, 3, 2] (.raise 3729 3733 [3, 2, 7, 2] (.exp 4 (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.raise 3735 3739 [3, 2, 37, 2] (.tooSmall))) (.raise 3738 3739 [2] (.exp 1 (.prime 3761 [2, 3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 3744 3761 [2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall))))) (.raise 3741 3761 [3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall))) (.raise 3876 3877 [2] (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.raise 3882 3889 [2, 11, 2, 3, 2, 13, 2] (.tooSmall))) (.raise 3886 3889 [2, 13, 2] (.exp 1 (.tooSmall) (.raise 3892 3907 [2, 17, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.tooSmall))))) (.raise 3889 3889 [] (.exp 3 (.exp 1 (.prime 3907 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 3895 3907 [5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 3899 3907 [7, 2, 47, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.prime 3911 [2, 3, 2] (.exp 1 (.tooSmall) (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above))) (.tooSmall)))))))))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 3243 3251 [3, 2, 5, 2, 17, 2, 3, 2] (.exp 4 (.exp 2 (.assume 0) (.raise 3252 3253 [2] (.assume 1))) (.assume 2))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked172
    · exact checked173
    · exact checked174
    · exact checked188
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked190 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩] 307 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨311,2,false⟩],4229), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],313)]) ?_ (tree := (.exp 1 (.above) (.prime 311 [2, 3, 2] (.raise 5119 5119 [] (.exp 2 (.exp 3 (.exp 1 (.prime 5147 [2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.above) (.tooSmall)) (.raise 5129 5147 [23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.tooSmall))) (.raise 5136 5147 [2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.exp 1 (.tooSmall) (.prime 5153 [2, 19, 2, 3, 2] (.above) (.tooSmall))))) (.raise 5141 5147 [53, 2, 37, 2, 3, 2] (.exp 3 (.exp 1 (.tooSmall) (.raise 5152 5153 [2] (.prime 5167 [2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2] (.exp 1 (.exp 5 (.tooSmall) (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above)))) (.above)) (.tooSmall)))) (.raise 5158 5167 [2, 7, 2, 13, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.raise 5169 5171 [3, 2] (.prime 5179 [2, 7, 2, 3, 2, 31, 2] (.exp 1 (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.above)) (.tooSmall))))))))) (.prime 313 [2] (.raise 4212 4217 [2, 11, 2, 3, 2] (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.raise 4220 4229 [2, 3, 2, 41, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 4224 4229 [2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.raise 4232 4241 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall))))) (.raise 4227 4229 [3, 2] (.assume 0)))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked171
    · exact checked189
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked191 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩] 293 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,true⟩, ⟨17,5,false⟩, ⟨293,1,true⟩],19949), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩, ⟨293,2,false⟩],24247), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],307)]) ?_ (tree := (.exp 3 (.above) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 18917 18917 [] (.exp 4 (.exp 1 (.above) (.raise 19679 19681 [11, 2] (.exp 2 (.exp 3 (.exp 1 (.tooSmall) (.raise 19839 19841 [3, 2] (.exp 1 (.tooSmall) (.raise 19872 19889 [2, 7, 2, 3, 2, 11, 2, 103, 2, 3, 2, 59, 2, 5, 2, 3, 2] (.tooSmall))))) (.raise 19940 19949 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.assume 0))) (.raise 20009 20011 [11, 2] (.exp 3 (.exp 1 (.tooSmall) (.raise 20174 20177 [2, 3, 2] (.exp 1 (.tooSmall) (.raise 20207 20219 [11, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall))))) (.raise 20278 20287 [2, 7, 2, 17, 2, 3, 2, 5, 2] (.exp 1 (.prime 20297 [2, 3, 2, 103, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 20448 20477 [2, 11, 2, 3, 2, 113, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 97, 2, 3, 2, 11, 2, 59, 2, 3, 2] (.exp 1 (.tooSmall) (.raise 20482 20483 [2] (.prime 20507 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 103, 2, 3, 2, 13, 2, 7, 2, 3, 2] (.exp 3 (.exp 1 (.tooSmall) (.above)) (.above)) (.prime 20509 [2] (.exp 3 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.above) (.exp 3 (.exp 1 (.exp 2 (.tooSmall) (.above)) (.above)) (.above))))) (.tooSmall))))))))))))) (.raise 24240 24247 [2, 7, 2, 3, 2, 5, 2] (.assume 1)))) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked165
    · exact checked170
    · exact checked190
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked192 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩] 277 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,4,true⟩, ⟨293,2,false⟩, ⟨19421,1,false⟩],19423), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,4,true⟩, ⟨293,2,false⟩],19423), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨17,5,false⟩, ⟨293,2,false⟩],19421), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,4,false⟩],307), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩],293)]) ?_ (tree := (.raise 287 293 [7, 2, 17, 2, 3, 2] (.exp 1 (.exp 3 (.above) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 15847 15859 [13, 2, 3, 2, 11, 2, 83, 2, 3, 2, 101, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 16015 16033 [5, 2, 3, 2, 83, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2] (.tooSmall))) (.raise 16060 16061 [2] (.exp 3 (.tooSmall) (.raise 16233 16249 [3, 2, 5, 2, 13, 2, 3, 2, 109, 2, 37, 2, 3, 2, 7, 2] (.tooSmall))))) (.raise 19420 19421 [2] (.exp 2 (.exp 3 (.prime 19423 [2] (.assume 0) (.assume 1)) (.assume 2)) (.raise 19740 19751 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.prime 19753 [2] (.exp 4 (.tooSmall) (.above)) (.prime 19759 [2, 3, 2, 23, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.raise 20002 20011 [2, 83, 2, 5, 2, 3, 2, 11, 2] (.prime 20021 [2, 3, 2, 5, 2, 37, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 20023 [2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 20029 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 20047 [2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall)))))))))))) (.assume 3))) (.assume 4)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked150
    · exact checked151
    · exact checked152
    · exact checked164
    · exact checked191
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked193 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩] 277 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩, ⟨293,1,false⟩],307), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],307), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,2,true⟩],277), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨17,3,false⟩],277)]) ?_ (tree := (.exp 3 (.exp 1 (.prime 281 [2, 3, 2] (.raise 14386 14387 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 14561 14561 [] (.prime 14563 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.raise 17691 17707 [3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 17957 17957 [] (.prime 17959 [2] (.exp 4 (.exp 5 (.tooSmall) (.above)) (.above)) (.prime 17971 [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.prime 17977 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))))))) (.prime 283 [2] (.raise 8284 8287 [2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 8342 8353 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.tooSmall))) (.raise 9251 9257 [11, 2, 19, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 9323 9323 [] (.prime 9337 [2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))))))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 7500 7507 [2, 13, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 7547 7547 [] (.prime 7549 [2] (.above) (.prime 7559 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.assume 0) (.assume 1))))) (.assume 2)) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked127
    · exact checked134
    · exact checked149
    · exact checked192
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked194 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨17,1,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨173,1,false⟩],853), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],179), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],149), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩],277)]) ?_ (tree := (.raise 144 149 [2, 5, 2, 3, 2] (.exp 3 (.exp 1 (.prime 151 [2] (.raise 4052 4057 [2, 3, 2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 4066 4073 [2, 7, 2, 13, 2, 3, 2] (.tooSmall))) (.raise 4950 4951 [2] (.exp 2 (.exp 4 (.tooSmall) (.raise 4957 4957 [] (.prime 4967 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.raise 4970 4973 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 4978 4987 [2, 13, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 3430 3433 [2, 47, 2] (.exp 2 (.exp 4 (.tooSmall) (.raise 3434 3449 [2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 3440 3449 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 163 [2, 3, 2, 7, 2] (.raise 1705 1709 [5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 1831 1831 [] (.exp 2 (.prime 1847 [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.above) (.tooSmall)) (.raise 1834 1847 [2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.tooSmall)))))) (.prime 167 [2, 3, 2] (.raise 1279 1279 [] (.exp 2 (.prime 1283 [2, 3, 2] (.above) (.tooSmall)) (.raise 1280 1283 [2, 3, 2] (.tooSmall)))) (.prime 173 [2, 13, 2, 3, 2] (.raise 1075 1087 [5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 853 853 [] (.assume 0)) (.assume 1))))))) (.assume 2)) (.raise 272 277 [2, 3, 2, 5, 2] (.assume 3))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked112
    · exact checked115
    · exact checked126
    · exact checked193
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked195 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨109,1,false⟩] 967 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 1045 1049 [5, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked196 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 193 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 197 [2, 3, 2] (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked197 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 113 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],193)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 734 739 [2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 779 787 [19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 441 443 [3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 398 401 [2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 345 347 [3, 2] (.exp 4 (.tooSmall) (.raise 351 353 [3, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 339 347 [3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 287 293 [7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 283 283 [] (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.above) (.tooSmall))) (.prime 163 [2, 3, 2, 7, 2] (.raise 262 263 [2] (.exp 4 (.tooSmall) (.raise 264 269 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 249 251 [3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 240 241 [2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 227 227 [] (.exp 4 (.prime 229 [2] (.above) (.tooSmall)) (.raise 229 229 [] (.prime 233 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))) (.prime 181 [2] (.raise 219 223 [3, 2, 13, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 214 223 [2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 193 [2] (.raise 203 211 [7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked196
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked198 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨19,2,true⟩, ⟨103,2,true⟩] 2473 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.prime 2477 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 2475 2477 [3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked199 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨103,4,false⟩] 2473 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 1 (.prime 2477 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 2476 2477 [2] (.prime 2503 [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (.exp 5 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.above)))) (.tooSmall)))) (.raise 2479 2503 [37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked200 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨113,2,false⟩] 787 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.exp 2 (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked201 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨173,1,false⟩] 227 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 229 [2] (.above) (.tooSmall)) (.raise 229 229 [] (.prime 233 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked202 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 179 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 181 [2] (.raise 219 223 [3, 2, 13, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 215 223 [5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 193 [2] (.raise 204 211 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked203 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 127 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨173,1,false⟩],227), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],179)]) ?_ (tree := (.prime 131 [2, 3, 2] (.raise 443 443 [] (.exp 1 (.above) (.prime 449 [2, 5, 2, 3, 2] (.above) (.tooSmall)))) (.prime 137 [2, 7, 2, 3, 2] (.raise 400 401 [2] (.exp 1 (.above) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 1 (.exp 4 (.tooSmall) (.above)) (.above)))) (.tooSmall)))) (.prime 139 [2] (.raise 346 347 [2] (.exp 4 (.tooSmall) (.raise 353 353 [] (.exp 1 (.above) (.prime 359 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 340 347 [2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 288 293 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 284 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 262 263 [2] (.exp 4 (.tooSmall) (.raise 265 269 [5, 2, 3, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 249 251 [3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 241 241 [] (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 179 [2, 5, 2, 3, 2] (.raise 227 227 [] (.assume 0)) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked201
    · exact checked202
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked204 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 107 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨113,2,false⟩],787), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],127)]) ?_ (tree := (.prime 109 [2] (.raise 1293 1297 [3, 2, 5, 2] (.exp 1 (.above) (.exp 2 (.exp 4 (.prime 1301 [2, 3, 2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)) (.prime 1301 [2, 3, 2] (.exp 1 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.exp 4 (.prime 1301 [2, 3, 2] (.exp 1 (.exp 5 (.exp 2 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)) (.raise 1299 1301 [3, 2] (.tooSmall)))))) (.prime 113 [2, 3, 2] (.raise 971 971 [] (.exp 4 (.exp 1 (.above) (.raise 973 977 [7, 2, 3, 2] (.tooSmall))) (.raise 1056 1061 [2, 7, 2, 3, 2] (.exp 1 (.above) (.prime 1063 [2] (.exp 5 (.tooSmall) (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.above))))) (.tooSmall)))))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 740 743 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 785 787 [5, 2] (.exp 1 (.above) (.assume 0))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked200
    · exact checked203
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked205 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩] 101 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨19,2,true⟩, ⟨103,2,true⟩],2473), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨103,4,false⟩],2473), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],107)]) ?_ (tree := (.prime 103 [2] (.raise 3223 3229 [11, 2, 3, 2, 7, 2] (.exp 4 (.exp 1 (.above) (.raise 3245 3251 [5, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 3254 3257 [2, 3, 2] (.exp 1 (.tooSmall) (.raise 3258 3259 [2] (.prime 3271 [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.above)) (.tooSmall)))))))) (.raise 4691 4691 [] (.exp 1 (.above) (.raise 4737 4751 [3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 47, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 4756 4759 [2, 67, 2] (.exp 1 (.tooSmall) (.raise 4765 4783 [5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.tooSmall))))) (.raise 4758 4759 [2] (.exp 2 (.exp 1 (.prime 4783 [2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.exp 4 (.above) (.above)) (.tooSmall)) (.raise 4768 4783 [2, 19, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.tooSmall))) (.raise 4777 4783 [17, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.raise 4787 4787 [] (.prime 4789 [2] (.above) (.prime 4793 [2, 3, 2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall)))))))))))))) (.prime 107 [2, 3, 2] (.raise 2455 2459 [5, 2, 3, 2] (.exp 1 (.above) (.raise 2468 2473 [2, 3, 2, 7, 2] (.exp 4 (.exp 2 (.tooSmall) (.assume 0)) (.assume 1))))) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked198
    · exact checked199
    · exact checked204
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked206 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨19,4,false⟩, ⟨103,4,false⟩] 3691 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.raise 3693 3697 [3, 2, 5, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked207 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,2,false⟩, ⟨19,4,false⟩, ⟨103,4,false⟩] 3701 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.raise 3704 3709 [2, 3, 2, 11, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked208 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨149,1,false⟩] 151 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 300 307 [2, 7, 2, 3, 2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked209 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 151 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 157 [2, 3, 2, 5, 2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 272 277 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 258 263 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 249 251 [3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 235 239 [5, 2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 226 227 [2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 221 223 [13, 2] (.exp 4 (.tooSmall) (.prime 227 [2, 3, 2] (.above) (.tooSmall)))) (.prime 193 [2] (.raise 209 211 [11, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 206 211 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 199 [2] (.raise 201 211 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.tooSmall)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked210 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 107 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨149,1,false⟩],151), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],151)]) ?_ (tree := (.prime 109 [2] (.raise 1566 1567 [2] (.exp 2 (.exp 4 (.prime 1571 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 1568 1571 [2, 3, 2] (.tooSmall))) (.raise 1568 1571 [2, 3, 2] (.exp 4 (.tooSmall) (.prime 1579 [2, 11, 2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 113 [2, 3, 2] (.raise 1117 1117 [] (.exp 4 (.prime 1123 [2, 3, 2, 19, 2] (.exp 2 (.exp 5 (.exp 3 (.tooSmall) (.above)) (.above)) (.above)) (.tooSmall)) (.raise 1232 1237 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 822 823 [2] (.exp 4 (.prime 827 [2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)) (.raise 878 881 [2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 471 479 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 423 431 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 363 367 [3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 370 373 [2, 7, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 356 359 [2, 3, 2] (.tooSmall)) (.prime 151 [2] (.assume 0) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked208
    · exact checked209
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked211 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨19,4,false⟩, ⟨101,2,true⟩] 15427 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.exp 3 (.tooSmall) (.raise 15510 15511 [2] (.prime 15527 [2, 3, 2, 5, 2, 59, 2, 3, 2, 11, 2, 19, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.raise 15512 15527 [2, 3, 2, 5, 2, 59, 2, 3, 2, 11, 2, 19, 2, 3, 2] (.exp 3 (.exp 1 (.tooSmall) (.raise 15532 15541 [2, 7, 2, 5, 2, 3, 2, 41, 2] (.tooSmall))) (.raise 15609 15619 [3, 2, 67, 2, 13, 2, 3, 2, 7, 2] (.exp 1 (.tooSmall) (.raise 15629 15629 [] (.prime 15641 [2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 1 (.exp 5 (.exp 3 (.exp 2 (.tooSmall) (.above)) (.above)) (.above)) (.above)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked212 : Closed 1093 [⟨3,6,true⟩, ⟨5,12,false⟩, ⟨1093,1,true⟩, ⟨19,4,true⟩, ⟨101,4,false⟩, ⟨15569,1,false⟩] 15581 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked213 : Closed 1093 [⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,1,true⟩, ⟨19,6,false⟩, ⟨101,3,false⟩] 15641 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.prime 15643 [2] (.exp 4 (.above) (.above)) (.tooSmall)) (.raise 15660 15661 [2] (.prime 15667 [2, 3, 2, 5, 2] (.exp 1 (.exp 4 (.above) (.above)) (.above)) (.prime 15671 [2, 3, 2] (.exp 1 (.tooSmall) (.exp 4 (.above) (.exp 1 (.above) (.above)))) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked214 : Closed 1093 [⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨101,3,false⟩] 15451 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,12,false⟩, ⟨1093,1,true⟩, ⟨19,4,true⟩, ⟨101,4,false⟩, ⟨15569,1,false⟩],15581), ([⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,1,true⟩, ⟨19,6,false⟩, ⟨101,3,false⟩],15641)]) ?_ (tree := (.exp 2 (.exp 1 (.exp 3 (.tooSmall) (.raise 15540 15541 [2] (.prime 15551 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.above) (.above)) (.tooSmall)))) (.raise 15542 15551 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.exp 1 (.tooSmall) (.raise 15562 15569 [2, 79, 2, 5, 2, 3, 2] (.prime 15581 [2, 23, 2, 3, 2, 5, 2, 37, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 4 (.above) (.exp 1 (.above) (.assume 0)))) (.tooSmall)))) (.raise 15640 15641 [2] (.assume 1))))) (.raise 15646 15647 [2] (.exp 1 (.exp 3 (.prime 15649 [2] (.exp 4 (.above) (.above)) (.tooSmall)) (.raise 15745 15749 [5, 2, 3, 2] (.tooSmall))) (.raise 15747 15749 [3, 2] (.exp 3 (.exp 1 (.prime 15761 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.above) (.exp 5 (.tooSmall) (.above))) (.tooSmall)) (.raise 15767 15767 [] (.prime 15773 [2, 13, 2, 3, 2] (.above) (.prime 15787 [2, 5, 2, 3, 2, 31, 2, 43, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.exp 4 (.above) (.exp 1 (.above) (.above)))) (.tooSmall))))) (.raise 15847 15859 [13, 2, 3, 2, 11, 2, 83, 2, 3, 2, 101, 2] (.exp 1 (.tooSmall) (.raise 15868 15877 [2, 7, 2, 59, 2, 3, 2, 5, 2] (.tooSmall)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked212
    · exact checked213
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked215 : Closed 1093 [⟨3,6,true⟩, ⟨5,9,true⟩, ⟨1093,2,false⟩, ⟨19,4,true⟩, ⟨103,4,false⟩, ⟨3881,1,false⟩] 3889 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked216 : Closed 1093 [⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,2,false⟩, ⟨19,6,false⟩, ⟨103,4,false⟩] 3889 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 3907 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked217 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨109,1,false⟩] 1151 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 1248 1249 [2] (.exp 1 (.above) (.raise 1251 1259 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked218 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨191,2,false⟩] 193 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 210 211 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked219 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 193 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 197 [2, 3, 2] (.raise 206 211 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 199 [2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked220 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 113 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨191,2,false⟩],193), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],193)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 829 829 [] (.exp 4 (.exp 1 (.above) (.raise 830 839 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 886 887 [2] (.exp 1 (.above) (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall)))))) (.prime 131 [2, 3, 2] (.raise 473 479 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 425 431 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 364 367 [2, 5, 2] (.exp 4 (.tooSmall) (.raise 372 373 [2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 357 359 [3, 2] (.tooSmall)) (.prime 151 [2] (.raise 300 307 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 273 277 [3, 2, 5, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 259 263 [7, 2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 249 251 [3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 235 239 [5, 2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 226 227 [2] (.prime 229 [2] (.exp 1 (.above) (.above)) (.tooSmall))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 222 223 [2] (.exp 4 (.tooSmall) (.prime 227 [2, 3, 2] (.above) (.tooSmall)))) (.prime 193 [2] (.assume 0) (.assume 1)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked218
    · exact checked219
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked221 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 107 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨109,1,false⟩],1151), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],113)]) ?_ (tree := (.prime 109 [2] (.raise 1592 1597 [2, 3, 2, 5, 2] (.exp 1 (.above) (.exp 2 (.exp 4 (.exp 1 (.prime 1601 [2, 3, 2] (.exp 3 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 1598 1601 [2, 3, 2] (.tooSmall))) (.raise 1599 1601 [3, 2] (.exp 1 (.tooSmall) (.prime 1607 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 5 (.tooSmall) (.above))) (.tooSmall))))) (.raise 1599 1601 [3, 2] (.exp 4 (.exp 1 (.tooSmall) (.prime 1607 [2, 7, 2, 3, 2] (.exp 3 (.exp 5 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.above) (.above))))) (.exp 5 (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.above))) (.tooSmall))) (.exp 1 (.prime 1607 [2, 7, 2, 3, 2] (.exp 3 (.exp 5 (.tooSmall) (.above)) (.above)) (.tooSmall)) (.raise 1602 1607 [2, 7, 2, 3, 2] (.tooSmall)))))))) (.prime 113 [2, 3, 2] (.raise 1130 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.assume 0)) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked217
    · exact checked220
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked222 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 103 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,9,true⟩, ⟨1093,2,false⟩, ⟨19,4,true⟩, ⟨103,4,false⟩, ⟨3881,1,false⟩],3889), ([⟨3,6,true⟩, ⟨5,9,false⟩, ⟨1093,2,false⟩, ⟨19,6,false⟩, ⟨103,4,false⟩],3889), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],107)]) ?_ (tree := (.prime 107 [2, 3, 2] (.raise 3819 3821 [3, 2] (.exp 1 (.above) (.raise 3849 3851 [3, 2] (.exp 4 (.exp 2 (.exp 1 (.exp 3 (.tooSmall) (.raise 3855 3863 [3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall))) (.raise 3855 3863 [3, 2, 7, 2, 17, 2, 3, 2] (.exp 3 (.tooSmall) (.prime 3877 [2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.above) (.above)))) (.tooSmall))))) (.raise 3861 3863 [3, 2] (.exp 1 (.exp 3 (.tooSmall) (.raise 3867 3877 [3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 3867 3877 [3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))))) (.raise 3863 3863 [] (.exp 2 (.exp 1 (.exp 3 (.prime 3877 [2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 3869 3877 [53, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 3869 3877 [53, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 3875 3877 [5, 2] (.exp 1 (.exp 3 (.tooSmall) (.raise 3881 3881 [] (.prime 3889 [2, 11, 2, 3, 2, 13, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.raise 3881 3881 [] (.exp 3 (.prime 3889 [2, 11, 2, 3, 2, 13, 2] (.exp 1 (.assume 0) (.above)) (.tooSmall)) (.raise 3887 3889 [13, 2] (.assume 1)))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked215
    · exact checked216
    · exact checked221
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked223 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 101 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,2,false⟩, ⟨19,4,false⟩, ⟨101,2,true⟩],15427), ([⟨3,6,true⟩, ⟨5,8,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩, ⟨101,3,false⟩],15451), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],103)]) ?_ (tree := (.prime 103 [2] (.raise 6067 6067 [] (.exp 4 (.exp 1 (.above) (.raise 6143 6143 [] (.exp 2 (.exp 1 (.exp 3 (.prime 6151 [2, 5, 2, 3, 2, 11, 2] (.above) (.tooSmall)) (.raise 6159 6163 [3, 2, 61, 2] (.tooSmall))) (.raise 6159 6163 [3, 2, 61, 2] (.exp 3 (.prime 6173 [2, 3, 2, 7, 2, 31, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 1 (.tooSmall) (.above))) (.tooSmall)) (.raise 6174 6197 [2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.tooSmall))))) (.raise 6175 6197 [5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 3 (.tooSmall) (.raise 6206 6211 [2, 3, 2, 7, 2] (.tooSmall)))))))) (.raise 14758 14759 [2] (.exp 1 (.above) (.raise 15218 15227 [2, 3, 2, 31, 2, 13, 2, 3, 2] (.exp 4 (.exp 2 (.exp 1 (.exp 3 (.tooSmall) (.raise 15312 15313 [2] (.tooSmall))) (.raise 15313 15313 [] (.exp 3 (.exp 1 (.prime 15319 [2, 3, 2, 17, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 15332 15349 [2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 67, 2, 3, 2, 103, 2] (.tooSmall))) (.raise 15408 15413 [2, 19, 2, 3, 2] (.exp 1 (.tooSmall) (.raise 15428 15439 [2, 3, 2, 13, 2, 11, 2, 3, 2, 43, 2] (.tooSmall))))))) (.raise 15414 15427 [2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2] (.assume 0))) (.raise 15444 15451 [2, 5, 2, 3, 2, 7, 2] (.assume 1)))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked211
    · exact checked214
    · exact checked222
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked224 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩] 101 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,true⟩, ⟨19,4,false⟩, ⟨103,4,false⟩],3691), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,2,false⟩, ⟨19,4,false⟩, ⟨103,4,false⟩],3701), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],107), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],101)]) ?_ (tree := (.exp 1 (.prime 103 [2] (.raise 5712 5717 [2, 29, 2, 3, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 5725 5737 [5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 5740 5741 [2] (.exp 3 (.tooSmall) (.raise 5753 5779 [11, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 29, 2, 23, 2, 3, 2, 53, 2] (.tooSmall))))) (.raise 12820 12821 [2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 12887 12889 [7, 2] (.tooSmall))) (.raise 12959 12959 [] (.exp 3 (.prime 12967 [2, 13, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 13027 13033 [7, 2, 3, 2, 83, 2] (.tooSmall))))) (.raise 12980 12983 [2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 13049 13049 [] (.prime 13063 [2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 37, 2] (.exp 4 (.above) (.above)) (.tooSmall)))) (.raise 13123 13127 [11, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 13192 13217 [2, 79, 2, 5, 2, 3, 2, 67, 2, 43, 2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 73, 2, 3, 2] (.tooSmall)))))))))) (.prime 107 [2, 3, 2] (.raise 3675 3677 [3, 2] (.exp 4 (.exp 2 (.exp 3 (.tooSmall) (.raise 3681 3691 [3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (.tooSmall))) (.raise 3686 3691 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.raise 3692 3697 [2, 3, 2, 5, 2] (.tooSmall))))) (.raise 3688 3691 [2, 7, 2] (.exp 2 (.assume 0) (.raise 3699 3701 [3, 2] (.assume 1)))))) (.assume 2))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked206
    · exact checked207
    · exact checked210
    · exact checked223
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked225 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨19,2,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨109,1,false⟩],967), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],113), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],101), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],101)]) ?_ (tree := (.raise 98 101 [2, 3, 2] (.exp 3 (.exp 1 (.prime 103 [2] (.raise 3120 3121 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 3129 3137 [3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall))) (.raise 4476 4481 [2, 11, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 4493 4493 [] (.prime 4507 [2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.raise 4496 4507 [2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 4513 4513 [] (.prime 4517 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))))))) (.prime 107 [2, 3, 2] (.raise 2395 2399 [5, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 2400 2411 [2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.tooSmall))) (.raise 2400 2411 [2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.tooSmall)))) (.prime 109 [2] (.raise 1276 1277 [2] (.exp 2 (.exp 4 (.tooSmall) (.prime 1279 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.exp 4 (.prime 1279 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 1278 1279 [2] (.tooSmall))))) (.prime 113 [2, 3, 2] (.raise 961 967 [31, 2, 3, 2, 5, 2] (.assume 0)) (.assume 1))))) (.assume 2)) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked195
    · exact checked197
    · exact checked205
    · exact checked224
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked226 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨23,2,true⟩, ⟨61,3,false⟩, ⟨313,1,false⟩] 317 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked227 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨23,2,true⟩] 89 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 117 127 [3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 106 107 [2] (.exp 4 (.tooSmall) (.prime 109 [2] (.above) (.tooSmall)))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked228 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨23,2,true⟩] 67 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨23,2,true⟩],89)]) ?_ (tree := (.exp 1 (.prime 71 [2, 3, 2] (.raise 213 223 [3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 73 [2] (.raise 180 181 [2] (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))) (.prime 79 [2, 3, 2, 7, 2] (.raise 163 163 [] (.exp 4 (.prime 167 [2, 3, 2] (.above) (.tooSmall)) (.raise 169 173 [13, 2, 3, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 143 149 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 131 131 [] (.prime 137 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.assume 0)))))) (.prime 71 [2, 3, 2] (.raise 214 223 [2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 73 [2] (.raise 181 181 [] (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 79 [2, 3, 2, 7, 2] (.raise 164 167 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 169 173 [13, 2, 3, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 143 149 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 132 137 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 117 127 [3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 106 107 [2] (.exp 4 (.tooSmall) (.prime 109 [2] (.above) (.tooSmall)))) (.tooSmall)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked227
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked229 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 67 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 71 [2, 3, 2] (.raise 217 223 [7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 73 [2] (.raise 183 191 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 166 167 [2] (.exp 4 (.tooSmall) (.raise 171 173 [3, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 145 149 [5, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 133 137 [7, 2, 3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 118 127 [2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 107 107 [] (.exp 4 (.prime 109 [2] (.above) (.tooSmall)) (.raise 108 109 [2] (.tooSmall)))) (.prime 103 [2] (.exp 4 (.tooSmall) (.prime 107 [2, 3, 2] (.above) (.tooSmall))) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked230 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 67 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 71 [2, 3, 2] (.raise 217 223 [7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 73 [2] (.raise 183 191 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 166 167 [2] (.exp 4 (.tooSmall) (.raise 171 173 [3, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 145 149 [5, 2, 3, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 133 137 [7, 2, 3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 118 127 [2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 107 107 [] (.exp 4 (.prime 109 [2] (.above) (.tooSmall)) (.raise 108 109 [2] (.tooSmall)))) (.prime 103 [2] (.exp 4 (.tooSmall) (.prime 107 [2, 3, 2] (.above) (.tooSmall))) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked231 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩] 53 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],67), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],67)]) ?_ (tree := (.prime 59 [2, 5, 2, 3, 2] (.raise 1052 1061 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.exp 1 (.tooSmall) (.raise 1064 1069 [2, 3, 2, 11, 2] (.tooSmall))) (.raise 1664 1667 [2, 3, 2] (.exp 1 (.exp 4 (.tooSmall) (.raise 1682 1693 [2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall))) (.raise 1692 1693 [2] (.exp 4 (.exp 1 (.above) (.raise 1698 1699 [2] (.exp 2 (.exp 1 (.prime 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 1700 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 1701 1709 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall))))) (.raise 1712 1721 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 1 (.above) (.exp 2 (.tooSmall) (.exp 1 (.prime 1723 [2] (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)) (.prime 1723 [2] (.exp 5 (.exp 3 (.exp 4 (.above) (.above)) (.above)) (.above)) (.tooSmall)))))))))))) (.prime 61 [2] (.raise 392 397 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 321 331 [3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) (.exp 1 (.assume 0) (.assume 1)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked229
    · exact checked230
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked232 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨29,1,true⟩, ⟨61,2,false⟩, ⟨73,1,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked233 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨43,2,false⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked234 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨43,2,true⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked235 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨43,4,false⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 182 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked236 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩] 47 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 53 [2, 7, 2, 3, 2] (.raise 132 137 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 97 97 [] (.exp 4 (.exp 1 (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.raise 100 101 [2] (.tooSmall)))) (.prime 61 [2] (.raise 84 89 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 78 79 [2] (.exp 4 (.tooSmall) (.raise 80 83 [2, 3, 2] (.tooSmall)))) (.exp 1 (.prime 71 [2, 3, 2] (.prime 73 [2] (.above) (.tooSmall)) (.tooSmall)) (.prime 71 [2, 3, 2] (.prime 73 [2] (.above) (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked237 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩] 37 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨43,2,false⟩],181), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨43,2,true⟩],181), ([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩, ⟨43,4,false⟩],181), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩],47)]) ?_ (tree := (.prime 41 [2, 3, 2] (.raise 421 421 [] (.exp 4 (.exp 1 (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 423 431 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 601 601 [] (.exp 4 (.exp 1 (.prime 607 [2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 604 607 [2, 5, 2] (.tooSmall))) (.raise 608 613 [2, 3, 2, 13, 2] (.exp 1 (.tooSmall) (.exp 1 (.above) (.prime 617 [2, 3, 2] (.exp 5 (.tooSmall) (.exp 2 (.exp 1 (.exp 4 (.above) (.above)) (.exp 4 (.above) (.above))) (.above))) (.tooSmall))))))))) (.prime 43 [2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 229 229 [] (.exp 1 (.exp 4 (.prime 233 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 230 233 [2, 3, 2] (.tooSmall))) (.raise 230 233 [2, 3, 2] (.tooSmall)))))) (.prime 47 [2, 3, 2] (.raise 181 181 [] (.exp 1 (.assume 0) (.exp 4 (.assume 1) (.assume 2)))) (.assume 3))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked233
    · exact checked234
    · exact checked235
    · exact checked236
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked238 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩, ⟨53,1,false⟩] 59 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 97 97 [] (.exp 4 (.exp 1 (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 101 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.raise 100 101 [2] (.exp 1 (.tooSmall) (.prime 103 [2] (.exp 5 (.tooSmall) (.exp 4 (.exp 1 (.above) (.exp 3 (.above) (.above))) (.above))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked239 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩] 67 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.prime 71 [2, 3, 2] (.raise 72 73 [2] (.tooSmall)) (.tooSmall)) (.prime 71 [2, 3, 2] (.raise 72 73 [2] (.tooSmall)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked240 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,2,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,2,true⟩],37), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩, ⟨53,1,false⟩],59), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,3,false⟩],67)]) ?_ (tree := (.exp 3 (.assume 0) (.prime 41 [2, 3, 2] (.raise 428 431 [2, 3, 2] (.exp 4 (.exp 1 (.tooSmall) (.exp 1 (.above) (.prime 433 [2] (.exp 3 (.above) (.above)) (.tooSmall)))) (.raise 615 617 [3, 2] (.exp 4 (.exp 1 (.tooSmall) (.raise 619 619 [] (.exp 1 (.above) (.raise 620 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall))))) (.raise 623 631 [7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)))))) (.prime 43 [2] (.raise 204 211 [2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 231 233 [3, 2] (.exp 1 (.tooSmall) (.exp 4 (.tooSmall) (.prime 239 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 1 (.above) (.above))) (.tooSmall))))))) (.prime 47 [2, 3, 2] (.raise 182 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 133 137 [7, 2, 3, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.assume 1) (.prime 61 [2] (.raise 84 89 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 78 79 [2] (.exp 4 (.exp 1 (.tooSmall) (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.raise 80 83 [2, 3, 2] (.tooSmall)))) (.assume 2)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked237
    · exact checked238
    · exact checked239
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked241 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,1,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨29,1,true⟩, ⟨61,2,false⟩, ⟨73,1,false⟩],79), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,2,false⟩],37)]) ?_ (tree := (.raise 33 37 [3, 2, 5, 2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 284 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 355 359 [5, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.exp 1 (.above) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.above) (.tooSmall)))))))) (.prime 43 [2] (.raise 164 167 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 181 181 [] (.exp 1 (.exp 4 (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.raise 182 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall))) (.raise 182 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))))) (.prime 47 [2, 3, 2] (.raise 150 151 [2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 115 127 [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 87 89 [3, 2] (.exp 4 (.tooSmall) (.raise 90 97 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 61 [2] (.raise 76 79 [2, 7, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 72 73 [2] (.exp 4 (.tooSmall) (.exp 1 (.prime 79 [2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.assume 0) (.tooSmall))))) (.tooSmall)))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked232
    · exact checked240
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked242 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨31,4,false⟩, ⟨37,1,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 216 223 [2, 7, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.raise 255 257 [3, 2] (.exp 4 (.tooSmall) (.exp 1 (.tooSmall) (.prime 263 [2, 7, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked243 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨31,4,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [2] (.raise 139 139 [] (.exp 4 (.exp 1 (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.raise 151 151 [] (.exp 1 (.exp 4 (.prime 157 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.exp 4 (.prime 157 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.above) (.tooSmall))))))) (.prime 47 [2, 3, 2] (.raise 128 131 [2, 3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 102 103 [2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 79 79 [] (.exp 4 (.exp 1 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.raise 82 83 [2] (.tooSmall)))) (.prime 61 [2] (.raise 70 71 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.exp 4 (.exp 1 (.tooSmall) (.prime 71 [2, 3, 2] (.above) (.tooSmall))) (.raise 68 71 [2, 3, 2] (.tooSmall))) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked244 : Closed 1093 [⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨37,1,true⟩, ⟨41,2,true⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [2, 3, 2] (.exp 1 (.above) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked245 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨37,2,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [2] (.raise 79 79 [] (.exp 4 (.exp 3 (.exp 1 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.exp 1 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.prime 83 [2, 3, 2] (.above) (.tooSmall)))) (.raise 83 83 [] (.exp 3 (.exp 1 (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)))) (.exp 1 (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.exp 4 (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall)))))))) (.prime 47 [2, 3, 2] (.raise 76 79 [2, 7, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 66 67 [2] (.tooSmall)) (.exp 3 (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked246 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,7,false⟩, ⟨1093,1,false⟩, ⟨37,1,true⟩, ⟨41,2,true⟩],79), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨37,2,false⟩],41)]) ?_ (tree := (.prime 41 [2, 3, 2] (.exp 3 (.prime 43 [2] (.raise 75 79 [3, 2, 7, 2] (.exp 4 (.tooSmall) (.exp 1 (.exp 4 (.tooSmall) (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.exp 4 (.assume 0) (.prime 83 [2, 3, 2] (.above) (.tooSmall)))))) (.prime 47 [2, 3, 2] (.raise 72 73 [2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.tooSmall)))) (.assume 1)) (.prime 43 [2] (.exp 3 (.prime 47 [2, 3, 2] (.raise 61 61 [] (.prime 67 [2, 3, 2, 5, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 53 [2, 7, 2, 3, 2] (.raise 54 59 [2, 5, 2, 3, 2] (.tooSmall)) (.tooSmall))) (.prime 47 [2, 3, 2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 56 59 [2, 3, 2] (.tooSmall)) (.tooSmall)))) (.prime 47 [2, 3, 2] (.prime 53 [2, 7, 2, 3, 2] (.prime 59 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.exp 1 (.tooSmall) (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.exp 5 (.tooSmall) (.above)))))) (.tooSmall)) (.tooSmall)) (.tooSmall))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked244
    · exact checked245
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked247 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨29,1,false⟩],31), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨31,4,false⟩, ⟨37,1,false⟩],41), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨31,4,false⟩],41), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩],37)]) ?_ (tree := (.prime 31 [2] (.assume 0) (.prime 37 [2, 3, 2, 5, 2] (.exp 3 (.prime 41 [2, 3, 2] (.raise 214 223 [2, 5, 2, 7, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.raise 253 257 [11, 2, 3, 2] (.tooSmall)))) (.prime 43 [2] (.raise 138 139 [2] (.exp 4 (.tooSmall) (.raise 150 151 [2] (.exp 1 (.exp 4 (.tooSmall) (.prime 157 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 4 (.above) (.exp 5 (.tooSmall) (.above)))) (.tooSmall))) (.exp 4 (.tooSmall) (.prime 157 [2, 3, 2, 5, 2] (.above) (.tooSmall))))))) (.prime 47 [2, 3, 2] (.raise 128 131 [2, 3, 2] (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 102 103 [2] (.tooSmall)) (.prime 59 [2, 5, 2, 3, 2] (.raise 79 79 [] (.exp 4 (.exp 1 (.prime 83 [2, 3, 2] (.above) (.tooSmall)) (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.raise 81 83 [3, 2] (.tooSmall)))) (.prime 61 [2] (.raise 70 71 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 68 71 [2, 3, 2] (.tooSmall))) (.tooSmall)))))))) (.prime 41 [2, 3, 2] (.assume 1) (.assume 2))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked241
    · exact checked242
    · exact checked243
    · exact checked246
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked248 : Closed 1093 [⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨17,1,false⟩],19), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨19,2,false⟩],23), ([⟨3,6,true⟩, ⟨5,6,true⟩, ⟨1093,1,false⟩, ⟨23,2,true⟩, ⟨61,3,false⟩, ⟨313,1,false⟩],317), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨23,2,true⟩],67), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩, ⟨23,4,false⟩],53), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩],29)]) ?_ (tree := (.prime 19 [2] (.assume 0) (.prime 23 [2, 3, 2] (.assume 1) (.prime 29 [2, 5, 2, 3, 2] (.raise 51 53 [3, 2] (.exp 3 (.prime 59 [2, 5, 2, 3, 2] (.raise 969 971 [3, 2] (.exp 4 (.exp 1 (.tooSmall) (.raise 978 983 [2, 11, 2, 3, 2] (.tooSmall))) (.raise 1464 1471 [2, 5, 2, 3, 2, 13, 2] (.exp 1 (.exp 4 (.tooSmall) (.raise 1478 1481 [2, 3, 2] (.tooSmall))) (.raise 1486 1487 [2] (.exp 4 (.exp 1 (.above) (.raise 1491 1493 [3, 2] (.exp 2 (.tooSmall) (.prime 1499 [2, 5, 2, 3, 2] (.exp 1 (.exp 5 (.tooSmall) (.above)) (.exp 5 (.exp 1 (.tooSmall) (.above)) (.above))) (.tooSmall))))) (.raise 1501 1511 [19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))))))) (.prime 61 [2] (.raise 380 383 [2, 3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 289 293 [17, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 313 313 [] (.exp 1 (.exp 4 (.prime 317 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)) (.prime 317 [2, 3, 2] (.assume 2) (.tooSmall))) (.raise 314 317 [2, 3, 2] (.tooSmall)))))) (.assume 3)))) (.assume 4))) (.assume 5))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked194
    · exact checked225
    · exact checked226
    · exact checked228
    · exact checked231
    · exact checked247
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked249 : Closed 1093 [⟨3,6,true⟩, ⟨5,5,false⟩, ⟨1093,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨17,1,false⟩],19), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],131), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],101), ([⟨3,6,true⟩, ⟨5,5,true⟩, ⟨1093,1,false⟩],23), ([⟨3,6,true⟩, ⟨5,6,false⟩, ⟨1093,1,false⟩],17)]) ?_ (tree := (.exp 1 (.prime 19 [2] (.assume 0) (.prime 23 [2, 3, 2] (.raise 98 101 [2, 3, 2] (.exp 3 (.prime 103 [2] (.raise 2691 2693 [3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 2697 2699 [3, 2] (.tooSmall))) (.raise 3642 3643 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 3653 3659 [13, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 3654 3659 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 3666 3671 [2, 19, 2, 3, 2] (.tooSmall)))))))) (.prime 107 [2, 3, 2] (.raise 2134 2137 [2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.prime 2141 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.raise 2138 2141 [2, 3, 2] (.exp 2 (.tooSmall) (.raise 2142 2143 [2] (.tooSmall)))))) (.prime 109 [2] (.raise 1198 1201 [2, 11, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 916 919 [2, 7, 2] (.exp 4 (.tooSmall) (.raise 992 997 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 708 709 [2] (.exp 4 (.tooSmall) (.raise 749 751 [7, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 431 431 [] (.prime 433 [2] (.above) (.tooSmall))) (.assume 1))))))) (.assume 2))) (.assume 3))) (.assume 4))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked90
    · exact checked91
    · exact checked96
    · exact checked111
    · exact checked248
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked250 : Closed 1093 [⟨3,6,true⟩, ⟨5,3,false⟩, ⟨1093,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨17,1,false⟩],139), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩, ⟨109,1,true⟩],743), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,2,true⟩],113), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩, ⟨19,4,false⟩],97), ([⟨3,6,true⟩, ⟨5,4,true⟩, ⟨1093,1,false⟩],23), ([⟨3,6,true⟩, ⟨5,5,false⟩, ⟨1093,1,false⟩],17)]) ?_ (tree := (.exp 1 (.above) (.exp 1 (.prime 19 [2] (.raise 138 139 [2] (.assume 0)) (.prime 23 [2, 3, 2] (.raise 95 97 [5, 2] (.exp 3 (.prime 101 [2, 3, 2] (.raise 4474 4481 [2, 5, 2, 11, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 4491 4493 [3, 2] (.tooSmall))) (.raise 8452 8461 [2, 79, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 8512 8513 [2] (.tooSmall))) (.raise 8530 8537 [2, 19, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 8591 8597 [11, 2, 13, 2, 3, 2] (.tooSmall)))))))) (.prime 103 [2] (.raise 1593 1597 [3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 1884 1889 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.raise 1891 1901 [31, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))))))) (.prime 107 [2, 3, 2] (.raise 1380 1381 [2] (.exp 4 (.exp 2 (.tooSmall) (.prime 1399 [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.raise 1382 1399 [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 109 [2] (.raise 917 919 [7, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 742 743 [2] (.exp 4 (.assume 1) (.raise 791 797 [7, 2, 13, 2, 3, 2] (.tooSmall)))) (.assume 2)))))) (.assume 3))) (.assume 4))) (.assume 5)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked50
    · exact checked51
    · exact checked53
    · exact checked56
    · exact checked67
    · exact checked249
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_six : Closed 1093 [⟨3,6,true⟩, ⟨5,2,false⟩, ⟨1093,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩, ⟨109,2,false⟩],173), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,1,true⟩],113), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩, ⟨17,2,false⟩],67), ([⟨3,6,true⟩, ⟨5,2,true⟩, ⟨1093,1,false⟩],19), ([⟨3,6,true⟩, ⟨5,3,false⟩, ⟨1093,1,false⟩],17)]) ?_ (tree := (.exp 1 (.prime 19 [2] (.raise 67 67 [] (.exp 3 (.prime 71 [2, 3, 2] (.above) (.prime 73 [2] (.raise 1293 1297 [3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 1298 1301 [2, 3, 2] (.tooSmall)))) (.prime 79 [2, 3, 2, 7, 2] (.raise 741 743 [3, 2] (.exp 4 (.tooSmall) (.raise 859 859 [] (.exp 4 (.prime 863 [2, 3, 2] (.above) (.tooSmall)) (.raise 861 863 [3, 2] (.tooSmall)))))) (.prime 83 [2, 3, 2] (.raise 451 457 [11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 353 353 [] (.prime 359 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 264 269 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 273 277 [3, 2, 5, 2] (.tooSmall)))) (.prime 101 [2, 3, 2] (.raise 213 223 [3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 103 [2] (.raise 196 197 [2] (.exp 4 (.tooSmall) (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 107 [2, 3, 2] (.raise 192 193 [2] (.tooSmall)) (.prime 109 [2] (.raise 180 181 [2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 172 173 [2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1)))))))))))) (.assume 2))) (.assume 3)) (.assume 4))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked1
    · exact checked2
    · exact checked9
    · exact checked23
    · exact checked250
  · decide +kernel

private theorem six_excluded {n : ℕ} (odd : Odd n) (card : n.primeFactors.card = 6)
    (no7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 6) (e5 : 2 ≤ n.factorization 5)
    (d1093 : 1093 ∣ n) (no11 : ¬ 11 ∣ n) (no13 : ¬ 13 ∣ n) (perf : Nat.Perfect n) :
    False := by
  have d3 := (Nat.prime_three.dvd_iff_one_le_factorization perf.2.ne').mpr (by omega)
  have p5 : Nat.Prime 5 := by decide
  have d5 := (p5.dvd_iff_one_le_factorization perf.2.ne').mpr (by omega)
  have p1093 : Nat.Prime 1093 := by norm_num
  have m3 := member_of_dvd perf Nat.prime_three d3
  have m5 := member_of_dvd perf p5 d5
  have m1093 := member_of_dvd perf p1093 d1093
  have pos1093 := exponent_pos_of_dvd perf p1093 d1093
  apply upper_model perf odd card _ _ _ _ _ checked_six
  · decide
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m1093
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, e3.ge, fun _ => e3, valid_exp perf odd m3⟩
    · exact ⟨by decide, e5, by simp, valid_exp perf odd m5⟩
    · exact ⟨by decide, pos1093, by simp, valid_exp perf odd m1093⟩
  · decide
  · intro p hp hnew
    have h := lower_floor odd no7 hp (fun h => hnew (by simp [h])) (fun h => hnew (by simp [h]))
    have d := Nat.dvd_of_mem_primeFactors hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hn11 : p ≠ 11 := fun h => no11 (h ▸ d)
    have hn13 : p ≠ 13 := fun h => no13 (h ▸ d)
    have hn15 : p ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ pp)
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    omega

end SixPrimeGeneral

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1.H2 := by
  intro n odd card no7 e3 e5 d1093 no11 no13 perf
  exact SixPrimeGeneral.six_excluded odd card no7 e3 e5 d1093 no11 no13 perf
