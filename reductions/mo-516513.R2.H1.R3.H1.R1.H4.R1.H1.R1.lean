import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace SixPrimeBounds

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
    (r.prime = 5 ∨ Even (f r.prime))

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
  p.Prime ∧ p % 2 = 1 ∧ p ≠ skip ∧ lo ≤ p ∧ 2 ≤ f p ∧ Even (f p)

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
    (hne : p ≠ 5) (he : e % 2 = 0)
    (same : Closed skip (rs ++ ⟨p,e,true⟩ :: ts) lo)
    (higher : Closed skip (rs ++ ⟨p,e+2,false⟩ :: ts) lo) :
    Closed skip (rs ++ ⟨p,e,false⟩ :: ts) lo := by
  intro f ps m
  have hr := m.rows ⟨p,e,false⟩ (by simp)
  obtain ⟨hp, hle, _, hev⟩ := hr
  have hf : Even (f p) := hev.resolve_left hne
  rcases eq_or_ne (f p) e with eq | ne
  · apply same f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, hle, fun _ => eq, Or.inr hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
  · apply higher f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · have hex : e+2 ≤ f p := by
          obtain ⟨k, hk⟩ := hf
          change e ≤ f p at hle
          omega
        exact ⟨hp, hex, by simp, Or.inr hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value

private theorem split_prime {rs : List Row} {skip lo next : ℕ} {ds : List ℕ}
    (hg : gap skip (lo+1) next ds = true)
    (hit : Closed skip (rs ++ [⟨lo,2,false⟩]) next)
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
        · exact ⟨hp.two_le, he, by simp, Or.inr even⟩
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
        decide (r.fixed = false ∧ r.prime ≠ 5 ∧ r.exp % 2 = 0) &&
        check skip hyp same (rs.take i ++ {r with fixed := true} :: rs.drop (i+1)) p &&
        check skip hyp higher (rs.take i ++ {r with exp := r.exp+2} :: rs.drop (i+1)) p
      else false
  | .prime next ds hit miss, rs, p =>
      gap skip (p+1) next ds && check skip hyp hit (rs ++ [⟨p,2,false⟩]) next &&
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
      simp only [Bool.and_eq_true, decide_eq_true_eq] at verified
      obtain ⟨⟨⟨fix, ne, even⟩, hs⟩, hh⟩ := verified
      have shape : rs.take i ++ rs[i] :: rs.drop (i+1) = rs := by
        have hd : rs.drop i = rs[i] :: rs.drop (i+1) := List.drop_eq_getElem_cons h
        rw [← hd, List.take_append_drop]
      have splitResult := split_exp (rs := rs.take i) (ts := rs.drop (i+1)) ne even
        (ihs hs) (ihh (by simpa [fix] using hh))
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

private theorem geom_parity {p : ℕ} (po : p % 2 = 1) (k : ℕ) :
    (∑ i ∈ range k, p^i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, po, one_pow]
    omega

private theorem even_except_five {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (e5 : n.factorization 5 = 1) (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    Even (n.factorization p) := by
  have h5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 5)
      perf.2.ne').mpr (by omega), perf.2.ne'⟩
  have pn2 : p ≠ 2 := by
    intro h
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    rw [h] at hdiv
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hdiv)
  have po := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two pn2)
  by_contra he
  have hw := geom_parity po (n.factorization p+1)
  rw [Nat.even_iff] at he
  have hd : 2 ∣ geom p (n.factorization p) := by
    unfold geom
    omega
  have hr : p ∈ n.primeFactors.erase 5 := mem_erase.mpr ⟨hne, hp⟩
  have hh := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hr)
  have h2 : ∏ r ∈ n.primeFactors, geom r (n.factorization r) = 2*n :=
    (sigma_geom perf.2.ne').symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf)
  rw [← Finset.mul_prod_erase n.primeFactors _ h5, e5] at h2
  have h6 : geom 5 1 = 6 := by decide +kernel
  rw [h6] at h2
  obtain ⟨t, ht⟩ := hh
  rw [ht] at h2
  have hn := Nat.odd_iff.mp odd
  omega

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

set_option maxRecDepth 1000 in
private theorem checked1 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩, ⟨409,2,false⟩] 419 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1552 1553 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked2 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩, ⟨643,2,false⟩] 647 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 651 653 [3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked3 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩] 523 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩, ⟨643,2,false⟩],647)]) ?_ (tree := (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 849 853 [3, 2, 23, 2] (.tooSmall)) (.prime 547 [2, 3, 2, 5, 2] (.raise 805 809 [5, 2, 3, 2] (.tooSmall)) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 792 797 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 772 773 [2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 761 761 [] (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 571 [2] (.raise 750 751 [2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 747 751 [3, 2, 7, 2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 737 739 [11, 2] (.tooSmall)) (.prime 593 [2, 19, 2, 3, 2] (.raise 721 727 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 712 719 [2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 601 [2] (.raise 703 709 [19, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 607 [2, 3, 2, 5, 2] (.raise 701 701 [] (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 613 [2, 3, 2, 13, 2] (.raise 693 701 [3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 685 691 [5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 619 [2] (.raise 680 683 [2, 3, 2] (.tooSmall)) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 678 683 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 664 673 [2, 5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 643 [2] (.raise 653 653 [] (.prime 659 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 647 [2, 3, 2] (.assume 0) (.tooSmall))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked2
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked4 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩] 419 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩],523)]) ?_ (tree := (.prime 421 [2] (.raise 1423 1423 [] (.prime 1427 [2, 3, 2] (.above) (.tooSmall))) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 1400 1409 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 433 [2] (.raise 1300 1301 [2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 1282 1283 [2] (.tooSmall)) (.prime 443 [2, 3, 2] (.raise 1232 1237 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 1201 1201 [] (.prime 1213 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 1159 1163 [19, 2, 3, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 1109 1109 [] (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 463 [2] (.raise 1086 1087 [2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 1075 1087 [5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 1054 1061 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 998 1009 [2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 964 967 [2, 5, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 949 953 [13, 2, 3, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 921 929 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 907 907 [] (.prime 911 [2, 3, 2] (.above) (.tooSmall))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 888 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 523 [2] (.raise 854 857 [2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked3
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked5 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,6,false⟩, ⟨349,2,false⟩, ⟨51673,2,false⟩] 51679 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked6 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,6,false⟩, ⟨349,2,false⟩] 51679 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 51683 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 51691 [2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.above)) (.prime 51713 [2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 149, 2, 3, 2, 29, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked7 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨367,2,false⟩, ⟨6229,2,false⟩] 6247 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked8 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨419,2,false⟩, ⟨2003,2,false⟩] 2011 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked9 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨541,2,false⟩] 547 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 962 967 [2, 3, 2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked10 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨653,2,false⟩] 659 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 737 739 [11, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked11 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩] 659 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 661 [2] (.raise 729 733 [3, 2, 17, 2] (.tooSmall)) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.raise 727 727 [] (.prime 733 [2, 3, 2, 17, 2] (.above) (.tooSmall))) (.prime 677 [2, 3, 2] (.raise 713 719 [23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 683 [2, 7, 2, 3, 2] (.raise 709 709 [] (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 702 709 [2, 19, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked12 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩] 547 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨653,2,false⟩],659), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩],659)]) ?_ (tree := (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 944 947 [2, 3, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 915 919 [3, 2, 7, 2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 900 907 [2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 571 [2] (.raise 885 887 [3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 880 881 [2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 866 877 [2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 593 [2, 19, 2, 3, 2] (.raise 844 853 [2, 5, 2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 832 839 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 601 [2] (.raise 821 821 [] (.prime 823 [2] (.above) (.tooSmall))) (.prime 607 [2, 3, 2, 5, 2] (.raise 817 821 [19, 2, 3, 2] (.tooSmall)) (.prime 613 [2, 3, 2, 13, 2] (.raise 806 809 [2, 3, 2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 796 797 [2] (.tooSmall)) (.prime 619 [2] (.raise 789 797 [3, 2, 7, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 786 787 [2] (.tooSmall)) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 767 769 [13, 2] (.tooSmall)) (.prime 643 [2] (.raise 753 757 [3, 2, 5, 2] (.tooSmall)) (.prime 647 [2, 3, 2] (.raise 750 751 [2] (.prime 757 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 653 [2, 11, 2, 3, 2] (.raise 745 751 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 659 [2, 5, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked10
    · exact checked11
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked13 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩] 421 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨541,2,false⟩],547), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩],547)]) ?_ (tree := (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 1955 1973 [5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 433 [2] (.raise 1765 1777 [5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 1732 1733 [2] (.prime 1741 [2, 5, 2, 3, 2, 37, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 443 [2, 3, 2] (.raise 1642 1657 [2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 1588 1597 [2, 7, 2, 37, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 1516 1523 [2, 37, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 1431 1433 [3, 2] (.tooSmall)) (.prime 463 [2] (.raise 1393 1399 [7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 1375 1381 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 1341 1361 [3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 1251 1259 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 1199 1201 [11, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 1175 1181 [5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 1132 1151 [2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 1112 1117 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1084 1087 [2, 5, 2] (.tooSmall)) (.prime 523 [2] (.raise 1033 1033 [] (.prime 1039 [2, 3, 2, 17, 2] (.above) (.tooSmall))) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 1025 1031 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 547 [2, 3, 2, 5, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked9
    · exact checked12
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked14 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩] 373 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨419,2,false⟩, ⟨2003,2,false⟩],2011), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩],421)]) ?_ (tree := (.prime 379 [2, 3, 2, 13, 2] (.raise 4879 4889 [7, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.prime 4903 [2, 67, 2, 3, 2, 5, 2, 59, 2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 383 [2, 3, 2] (.raise 4040 4049 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.prime 4051 [2] (.exp 3 (.tooSmall) (.above)) (.prime 4057 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 389 [2, 5, 2, 3, 2] (.raise 3635 3637 [5, 2] (.prime 3643 [2, 3, 2, 11, 2] (.exp 3 (.tooSmall) (.above)) (.prime 3659 [2, 3, 2, 7, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 3170 3181 [2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 2722 2729 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 2547 2549 [3, 2] (.prime 2551 [2] (.exp 3 (.tooSmall) (.above)) (.prime 2557 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 2265 2267 [3, 2] (.prime 2269 [2] (.exp 3 (.tooSmall) (.above)) (.prime 2273 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 421 [2] (.raise 2000 2003 [2, 3, 2] (.prime 2011 [2, 5, 2, 3, 2, 7, 2] (.assume 0) (.tooSmall))) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked8
    · exact checked13
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked15 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩] 353 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩, ⟨367,2,false⟩, ⟨6229,2,false⟩],6247), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩],373)]) ?_ (tree := (.prime 359 [2, 5, 2, 3, 2] (.raise 19001 19001 [] (.exp 3 (.prime 19009 [2, 31, 2, 3, 2, 83, 2] (.above) (.prime 19013 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.raise 19258 19259 [2] (.prime 19267 [2, 11, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 19273 [2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 9989 10007 [7, 2, 97, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2] (.prime 10009 [2] (.exp 3 (.tooSmall) (.above)) (.prime 10037 [2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 79, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 10039 [2] (.exp 3 (.tooSmall) (.above)) (.prime 10061 [2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 89, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 10067 [2, 29, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))))))) (.prime 373 [2, 3, 2, 7, 2] (.raise 6211 6211 [] (.prime 6217 [2, 3, 2, 5, 2] (.above) (.prime 6221 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 6229 [2, 7, 2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.above)) (.prime 6247 [2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3, 2, 5, 2] (.assume 0) (.tooSmall)))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked7
    · exact checked14
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked16 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩] 331 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,6,false⟩, ⟨349,2,false⟩, ⟨51673,2,false⟩],51679), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,6,false⟩, ⟨349,2,false⟩],51679), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩],353)]) ?_ (tree := (.raise 346 347 [2] (.prime 349 [2] (.raise 285124 285139 [2, 5, 2, 239, 2, 3, 2, 7, 2, 19, 2, 3, 2, 389, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 287083 287087 [37, 2, 3, 2] (.tooSmall))) (.raise 356457 356467 [3, 2, 19, 2, 7, 2, 3, 2, 5, 2] (.exp 4 (.exp 3 (.tooSmall) (.raise 356766 356803 [2, 197, 2, 3, 2, 43, 2, 59, 2, 3, 2, 47, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 61, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall))) (.raise 359524 359539 [2, 5, 2, 7, 2, 3, 2, 151, 2, 17, 2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.raise 359838 359851 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))))))) (.prime 353 [2, 3, 2] (.raise 49827 49831 [3, 2, 13, 2] (.exp 3 (.prime 49843 [2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.above)) (.prime 49853 [2, 3, 2, 7, 2, 79, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 49871 [2, 5, 2, 3, 2, 73, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 49877 [2, 53, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 49891 [2, 31, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 51633 51637 [3, 2, 5, 2] (.prime 51647 [2, 3, 2, 113, 2, 43, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 51659 [2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 51673 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 163, 2] (.exp 4 (.tooSmall) (.above)) (.prime 51679 [2, 3, 2, 31, 2] (.assume 0) (.assume 1)))))))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked5
    · exact checked6
    · exact checked15
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked17 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨17,2,true⟩, ⟨383,2,false⟩] 44053 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 44059 [2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.prime 44071 [2, 3, 2, 139, 2, 5, 2, 3, 2, 127, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked18 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨419,2,false⟩] 4003 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 4007 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4013 [2, 19, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4019 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4021 [2] (.exp 2 (.tooSmall) (.above)) (.prime 4027 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4049 [2, 3, 2, 29, 2, 37, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked19 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨439,2,false⟩, ⟨2791,2,false⟩] 2797 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked20 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨439,2,false⟩] 2797 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 2801 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2803 [2] (.exp 2 (.tooSmall) (.above)) (.prime 2819 [2, 3, 2, 7, 2, 53, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked21 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨467,2,false⟩] 2027 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 2029 [2] (.exp 2 (.tooSmall) (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.above)))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked22 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨541,2,false⟩] 547 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1266 1277 [2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked23 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 709 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 814 821 [2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.raise 801 809 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 733 [2, 3, 2, 17, 2] (.raise 792 797 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 739 [2, 3, 2, 11, 2] (.raise 785 787 [5, 2] (.tooSmall)) (.prime 743 [2, 3, 2] (.raise 778 787 [2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.raise 773 773 [] (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 757 [2, 3, 2, 5, 2] (.raise 765 769 [3, 2, 13, 2] (.tooSmall)) (.prime 761 [2, 3, 2] (.tooSmall) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked24 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 617 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],709)]) ?_ (tree := (.prime 619 [2] (.raise 983 983 [] (.prime 991 [2, 5, 2, 3, 2, 23, 2] (.above) (.tooSmall))) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 978 983 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 949 953 [13, 2, 3, 2] (.tooSmall)) (.prime 643 [2] (.raise 927 929 [3, 2] (.prime 937 [2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 647 [2, 3, 2] (.raise 923 929 [13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 653 [2, 11, 2, 3, 2] (.raise 915 919 [3, 2, 7, 2] (.tooSmall)) (.prime 659 [2, 5, 2, 3, 2] (.raise 903 907 [3, 2, 5, 2] (.tooSmall)) (.prime 661 [2] (.raise 892 907 [2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.raise 888 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 677 [2, 3, 2] (.raise 867 877 [3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 683 [2, 7, 2, 3, 2] (.raise 861 863 [3, 2] (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 851 853 [23, 2] (.prime 857 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 839 839 [] (.prime 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.above) (.tooSmall))) (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.raise 825 827 [3, 2] (.prime 829 [2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked23
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked25 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 547 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],617)]) ?_ (tree := (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 1235 1237 [5, 2] (.prime 1249 [2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 563 [2, 13, 2, 3, 2] (.raise 1186 1187 [2] (.prime 1193 [2, 29, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 569 [2, 5, 2, 3, 2] (.raise 1160 1163 [2, 3, 2] (.prime 1171 [2, 5, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 571 [2] (.raise 1135 1151 [5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 1127 1129 [7, 2] (.prime 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 1105 1109 [5, 2, 3, 2] (.tooSmall)) (.prime 593 [2, 19, 2, 3, 2] (.raise 1070 1087 [2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 1050 1051 [2] (.prime 1061 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 601 [2] (.raise 1032 1033 [2] (.prime 1039 [2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 607 [2, 3, 2, 5, 2] (.raise 1026 1031 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 613 [2, 3, 2, 13, 2] (.raise 1009 1009 [] (.prime 1013 [2, 3, 2] (.above) (.tooSmall))) (.prime 617 [2, 3, 2] (.raise 993 997 [3, 2, 5, 2] (.tooSmall)) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked24
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked26 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 479 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨541,2,false⟩],547), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],547)]) ?_ (tree := (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 1818 1823 [2, 17, 2, 3, 2] (.prime 1831 [2, 5, 2, 3, 2, 31, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 491 [2, 3, 2] (.raise 1712 1721 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 1664 1667 [2, 3, 2] (.prime 1669 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1693 [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 503 [2, 3, 2] (.raise 1578 1579 [2] (.prime 1583 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 1597 [2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 509 [2, 5, 2, 3, 2] (.raise 1539 1543 [3, 2, 23, 2] (.prime 1549 [2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1485 1487 [3, 2] (.prime 1489 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1493 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 523 [2] (.raise 1392 1399 [2, 7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 1378 1381 [2, 7, 2] (.prime 1399 [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 547 [2, 3, 2, 5, 2] (.assume 0) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked22
    · exact checked25
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked27 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 443 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨467,2,false⟩],2027), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],479)]) ?_ (tree := (.prime 449 [2, 5, 2, 3, 2] (.raise 2632 2633 [2] (.prime 2647 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2657 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 2438 2441 [2, 3, 2] (.prime 2447 [2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2459 [2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 2226 2237 [2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.prime 2239 [2] (.exp 2 (.tooSmall) (.above)) (.prime 2243 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 463 [2] (.raise 2136 2137 [2] (.prime 2141 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2143 [2] (.exp 2 (.tooSmall) (.above)) (.prime 2153 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))))) (.prime 467 [2, 3, 2] (.raise 2094 2099 [2, 5, 2, 3, 2] (.prime 2111 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 2015 2017 [5, 2] (.prime 2027 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.assume 0))) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked21
    · exact checked26
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked28 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 421 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨439,2,false⟩, ⟨2791,2,false⟩],2797), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨439,2,false⟩],2797), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],443)]) ?_ (tree := (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 3822 3823 [2] (.prime 3833 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3847 [2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3851 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3853 [2] (.exp 2 (.tooSmall) (.above)) (.prime 3863 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))))))) (.prime 433 [2] (.raise 3156 3163 [2, 7, 2, 3, 2, 29, 2] (.prime 3167 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3169 [2] (.exp 2 (.tooSmall) (.above)) (.prime 3181 [2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3187 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 439 [2, 3, 2, 19, 2] (.raise 3052 3061 [2, 43, 2, 5, 2, 3, 2, 7, 2] (.prime 3067 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3079 [2, 3, 2, 37, 2, 7, 2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 2783 2789 [11, 2, 5, 2, 3, 2] (.prime 2791 [2] (.exp 2 (.tooSmall) (.above)) (.prime 2797 [2, 3, 2, 5, 2] (.assume 0) (.assume 1)))) (.assume 2)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked19
    · exact checked20
    · exact checked27
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked29 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩] 389 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩, ⟨419,2,false⟩],4003), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],421)]) ?_ (tree := (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 15202 15217 [2, 23, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 15846 15859 [2, 13, 2, 3, 2, 11, 2, 83, 2, 3, 2, 101, 2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 8495 8501 [5, 2, 29, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 8693 8693 [] (.prime 8699 [2, 5, 2, 3, 2] (.above) (.tooSmall))))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 6998 7001 [2, 3, 2] (.exp 2 (.tooSmall) (.raise 7131 7151 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 5214 5227 [2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2] (.prime 5231 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 5233 [2] (.exp 2 (.tooSmall) (.above)) (.prime 5237 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 5261 [2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 5273 [2, 19, 2, 3, 2, 23, 2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 5279 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 5281 [2] (.exp 2 (.tooSmall) (.above)) (.prime 5297 [2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 67, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))))))))) (.prime 421 [2] (.raise 3995 4001 [5, 2, 7, 2, 3, 2] (.prime 4003 [2] (.exp 2 (.tooSmall) (.above)) (.assume 0))) (.assume 1))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked18
    · exact checked28
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked30 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨17,6,false⟩, ⟨421,2,false⟩] 18047 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 18049 [2] (.exp 2 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 18059 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked31 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨17,4,false⟩, ⟨433,2,false⟩, ⟨8017,2,false⟩] 8039 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked32 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨17,4,false⟩, ⟨433,2,false⟩] 8039 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 8053 [2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 83, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8059 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8069 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked33 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨17,4,false⟩, ⟨433,2,false⟩] 8191 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 8209 [2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 13, 2, 3, 2, 29, 2] (.exp 3 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 8219 [2, 3, 2, 43, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8221 [2] (.exp 3 (.tooSmall) (.above)) (.prime 8231 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8233 [2] (.exp 3 (.tooSmall) (.above)) (.prime 8237 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8243 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked34 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨17,4,false⟩, ⟨443,2,false⟩, ⟨5669,2,false⟩] 5683 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked35 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨467,2,false⟩] 3413 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 3433 [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 47, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 3449 [2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3457 [2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked36 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨503,2,false⟩, ⟨2239,2,false⟩] 2243 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked37 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨503,2,false⟩] 2243 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 2251 [2, 5, 2, 3, 2, 13, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2267 [2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked38 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨557,2,false⟩] 1571 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1579 [2, 11, 2, 3, 2, 19, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked39 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨653,2,false⟩] 1109 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked40 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨811,2,false⟩] 821 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 831 839 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked41 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 821 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 823 [2] (.prime 827 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked42 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 727 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨811,2,false⟩],821), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],821)]) ?_ (tree := (.prime 733 [2, 3, 2, 17, 2] (.raise 943 947 [23, 2, 3, 2] (.tooSmall)) (.prime 739 [2, 3, 2, 11, 2] (.raise 933 937 [3, 2, 5, 2] (.tooSmall)) (.prime 743 [2, 3, 2] (.raise 924 929 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.raise 917 919 [7, 2] (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 757 [2, 3, 2, 5, 2] (.raise 905 907 [5, 2] (.prime 911 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 761 [2, 3, 2] (.raise 897 907 [3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.raise 891 907 [3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 773 [2, 3, 2] (.raise 881 881 [] (.prime 883 [2] (.above) (.prime 887 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.raise 875 877 [5, 2] (.prime 881 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 858 859 [2] (.prime 863 [2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 846 853 [2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 811 [2] (.raise 833 839 [7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked40
    · exact checked41
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked43 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 659 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],727)]) ?_ (tree := (.prime 661 [2] (.raise 1089 1091 [3, 2] (.prime 1093 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1097 [2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.raise 1084 1087 [2, 5, 2] (.prime 1091 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 677 [2, 3, 2] (.raise 1053 1061 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 683 [2, 7, 2, 3, 2] (.raise 1043 1049 [7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 1029 1031 [3, 2] (.prime 1033 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1039 [2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 1011 1013 [3, 2] (.prime 1019 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.raise 991 991 [] (.prime 997 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 975 977 [3, 2] (.prime 983 [2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.raise 957 967 [3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.assume 0))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked42
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked44 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 601 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨653,2,false⟩],1109), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],659)]) ?_ (tree := (.prime 607 [2, 3, 2, 5, 2] (.raise 1296 1297 [2] (.prime 1301 [2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 1303 [2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 613 [2, 3, 2, 13, 2] (.raise 1269 1277 [3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 1243 1249 [11, 2, 3, 2, 29, 2] (.prime 1259 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))) (.prime 619 [2] (.raise 1227 1229 [3, 2] (.prime 1231 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1237 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 1219 1223 [23, 2, 3, 2] (.prime 1229 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 1175 1181 [5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 643 [2] (.raise 1142 1151 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 647 [2, 3, 2] (.raise 1136 1151 [2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 653 [2, 11, 2, 3, 2] (.raise 1123 1123 [] (.prime 1129 [2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 659 [2, 5, 2, 3, 2] (.raise 1106 1109 [2, 3, 2] (.assume 0)) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked39
    · exact checked43
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked45 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 563 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],601)]) ?_ (tree := (.prime 569 [2, 5, 2, 3, 2] (.raise 1517 1523 [37, 2, 7, 2, 3, 2] (.prime 1531 [2, 5, 2, 3, 2, 11, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 571 [2] (.raise 1475 1481 [5, 2, 7, 2, 3, 2] (.prime 1483 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1487 [2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 577 [2, 3, 2, 5, 2] (.raise 1462 1471 [2, 7, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 1424 1427 [2, 3, 2] (.prime 1429 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1433 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 593 [2, 19, 2, 3, 2] (.raise 1366 1367 [2] (.prime 1373 [2, 37, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 1381 [2, 5, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 599 [2, 5, 2, 3, 2] (.raise 1335 1361 [3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 601 [2] (.raise 1305 1307 [3, 2] (.prime 1319 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.assume 0))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked44
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked46 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 509 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨557,2,false⟩],1571), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],563)]) ?_ (tree := (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 2126 2129 [2, 3, 2] (.prime 2131 [2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 2137 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2141 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2143 [2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))))) (.prime 523 [2] (.raise 1939 1949 [7, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.prime 1951 [2] (.exp 2 (.tooSmall) (.above)) (.prime 1973 [2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 1912 1913 [2] (.prime 1931 [2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 547 [2, 3, 2, 5, 2] (.raise 1704 1709 [2, 5, 2, 3, 2] (.prime 1721 [2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 1647 1657 [3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 1563 1567 [3, 2, 5, 2] (.prime 1571 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.assume 0))) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked38
    · exact checked45
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked47 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 479 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨503,2,false⟩, ⟨2239,2,false⟩],2243), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨503,2,false⟩],2243), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],509)]) ?_ (tree := (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 2881 2887 [43, 2, 3, 2, 5, 2] (.prime 2897 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 2903 [2, 13, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2909 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2917 [2, 41, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))))) (.prime 491 [2, 3, 2] (.raise 2622 2633 [2, 43, 2, 3, 2, 37, 2, 11, 2, 3, 2] (.prime 2647 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 2511 2521 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.prime 2531 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2539 [2, 17, 2, 3, 2, 43, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 503 [2, 3, 2] (.raise 2321 2333 [11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2] (.prime 2339 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 2341 [2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) (.prime 509 [2, 5, 2, 3, 2] (.raise 2238 2239 [2] (.prime 2243 [2, 3, 2] (.assume 0) (.assume 1))) (.assume 2))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked36
    · exact checked37
    · exact checked46
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked48 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 461 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩, ⟨467,2,false⟩],3413), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],479)]) ?_ (tree := (.prime 463 [2] (.raise 3768 3769 [2] (.prime 3779 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 3793 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above)))) (.above)) (.prime 3797 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3803 [2, 29, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3821 [2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))))))) (.prime 467 [2, 3, 2] (.raise 3640 3643 [2, 11, 2] (.prime 3659 [2, 3, 2, 7, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 3671 [2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3673 [2] (.exp 2 (.tooSmall) (.above)) (.prime 3677 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 3691 [2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))))) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 3410 3413 [2, 3, 2] (.assume 0)) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked35
    · exact checked47
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked49 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 449 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],461)]) ?_ (tree := (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 4825 4831 [5, 2, 3, 2, 11, 2] (.prime 4861 [2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.exp 2 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 4871 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4877 [2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4889 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4903 [2, 67, 2, 3, 2, 5, 2, 59, 2, 3, 2, 13, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 4909 [2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))))))) (.prime 461 [2, 3, 2] (.raise 4059 4073 [3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2] (.prime 4079 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4091 [2, 7, 2, 3, 2, 5, 2, 61, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4093 [2] (.exp 2 (.tooSmall) (.above)) (.prime 4099 [2, 3, 2, 17, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4111 [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4127 [2, 3, 2, 5, 2, 23, 2, 3, 2, 13, 2, 7, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))))))) (.assume 0)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked48
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked50 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 439 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨17,4,false⟩, ⟨443,2,false⟩, ⟨5669,2,false⟩],5683), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],449)]) ?_ (tree := (.prime 443 [2, 3, 2] (.raise 6393 6397 [3, 2, 5, 2] (.exp 2 (.prime 6421 [2, 3, 2, 37, 2, 19, 2, 3, 2, 43, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.prime 6427 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.raise 6504 6521 [2, 5, 2, 3, 2, 23, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.prime 6529 [2, 11, 2, 3, 2, 61, 2] (.exp 3 (.tooSmall) (.above)) (.prime 6547 [2, 3, 2, 47, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 449 [2, 5, 2, 3, 2] (.raise 5649 5651 [3, 2] (.exp 2 (.prime 5653 [2] (.exp 3 (.tooSmall) (.above)) (.prime 5657 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5659 [2] (.exp 3 (.tooSmall) (.above)) (.prime 5669 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5683 [2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.assume 0) (.tooSmall)))))) (.raise 5735 5737 [5, 2] (.prime 5741 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5743 [2] (.exp 3 (.tooSmall) (.above)) (.prime 5749 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5779 [2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 29, 2, 23, 2, 3, 2, 53, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked34
    · exact checked49
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked51 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 431 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨17,4,false⟩, ⟨433,2,false⟩, ⟨8017,2,false⟩],8039), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨17,4,false⟩, ⟨433,2,false⟩],8039), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨17,4,false⟩, ⟨433,2,false⟩],8191), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],439)]) ?_ (tree := (.prime 433 [2] (.raise 8769 8779 [3, 2, 7, 2, 31, 2, 3, 2, 67, 2] (.exp 2 (.prime 8783 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8803 [2, 5, 2, 3, 2, 11, 2, 59, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8807 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8819 [2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 8821 [2] (.exp 3 (.tooSmall) (.above)) (.prime 8831 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))))) (.raise 8979 8999 [3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 89, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.prime 9001 [2] (.exp 3 (.tooSmall) (.above)) (.prime 9007 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.prime 9011 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 9013 [2] (.exp 3 (.tooSmall) (.above)) (.prime 9029 [2, 3, 2, 71, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 9041 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))))))) (.prime 439 [2, 3, 2, 19, 2] (.raise 8014 8017 [2, 5, 2] (.exp 2 (.prime 8039 [2, 3, 2, 13, 2, 71, 2, 3, 2, 23, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.assume 0) (.assume 1)) (.raise 8190 8191 [2] (.assume 2)))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked31
    · exact checked32
    · exact checked33
    · exact checked50
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked52 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 419 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨17,6,false⟩, ⟨421,2,false⟩],18047), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],431)]) ?_ (tree := (.prime 421 [2] (.raise 21080 21089 [2, 3, 2, 29, 2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 21397 21397 [] (.prime 21401 [2, 3, 2] (.above) (.prime 21407 [2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.raise 22341 22343 [3, 2] (.exp 3 (.prime 22349 [2, 5, 2, 3, 2] (.exp 2 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 22367 [2, 7, 2, 3, 2, 5, 2, 79, 2, 3, 2, 59, 2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.raise 22697 22697 [] (.prime 22699 [2] (.above) (.prime 22709 [2, 3, 2, 73, 2, 5, 2, 3, 2] (.exp 2 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 22717 [2, 13, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))))))))) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 17006 17011 [2, 3, 2, 73, 2] (.exp 2 (.exp 3 (.tooSmall) (.raise 17211 17231 [3, 2, 7, 2, 5, 2, 3, 2, 67, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 17817 17827 [3, 2, 103, 2, 71, 2, 3, 2, 5, 2] (.exp 3 (.prime 17837 [2, 3, 2, 11, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall)) (.raise 18043 18043 [] (.prime 18047 [2, 3, 2] (.above) (.assume 0))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked30
    · exact checked51
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked53 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,false⟩] 331 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨17,2,true⟩, ⟨383,2,false⟩],44053), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,true⟩],389), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],419)]) ?_ (tree := (.raise 379 379 [] (.exp 3 (.prime 383 [2, 3, 2] (.above) (.prime 389 [2, 5, 2, 3, 2] (.raise 39359 39359 [] (.exp 2 (.prime 39367 [2, 7, 2, 3, 2, 5, 2] (.above) (.prime 39371 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 39373 [2] (.exp 4 (.tooSmall) (.above)) (.prime 39383 [2, 3, 2, 13, 2, 53, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 39397 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 43995 43997 [3, 2] (.prime 44017 [2, 23, 2, 3, 2, 79, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 44021 [2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 44027 [2, 7, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 44029 [2] (.exp 4 (.tooSmall) (.above)) (.prime 44041 [2, 3, 2, 11, 2, 5, 2, 3, 2, 47, 2] (.exp 4 (.tooSmall) (.above)) (.prime 44053 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.assume 0)))))))))) (.assume 1))) (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked17
    · exact checked29
    · exact checked52
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked54 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨17,2,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩, ⟨409,2,false⟩],419), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,2,true⟩],419), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨17,4,false⟩],331), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨17,2,false⟩],331)]) ?_ (tree := (.raise 323 331 [17, 2, 5, 2, 3, 2, 7, 2] (.exp 2 (.exp 3 (.prime 337 [2, 3, 2, 5, 2] (.raise 15003 15013 [3, 2, 5, 2, 43, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 8292 8293 [2] (.prime 8297 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 349 [2] (.raise 4846 4861 [2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 4486 4493 [2, 7, 2, 67, 2, 3, 2] (.tooSmall)) (.prime 359 [2, 5, 2, 3, 2] (.raise 3914 3917 [2, 3, 2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 3301 3301 [] (.prime 3307 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 373 [2, 3, 2, 7, 2] (.raise 2748 2749 [2] (.prime 2753 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 379 [2, 3, 2, 13, 2] (.raise 2452 2459 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 383 [2, 3, 2] (.raise 2220 2221 [2] (.prime 2237 [2, 3, 2, 5, 2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 389 [2, 5, 2, 3, 2] (.raise 2092 2099 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 1929 1931 [3, 2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 1753 1753 [] (.prime 1759 [2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 1679 1693 [23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))) (.assume 2)) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked1
    · exact checked4
    · exact checked16
    · exact checked53
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked55 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,4,false⟩, ⟨109,2,false⟩] 4357 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 4363 [2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked56 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩, ⟨163,2,false⟩, ⟨293,2,false⟩] 307 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked57 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩, ⟨197,2,false⟩] 223 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 227 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 229 [2] (.exp 3 (.tooSmall) (.above)) (.prime 233 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked58 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩] 199 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 220 223 [2, 13, 2] (.prime 227 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 229 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked59 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩] 167 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩, ⟨197,2,false⟩],223), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩],199)]) ?_ (tree := (.prime 173 [2, 13, 2, 3, 2] (.raise 279 281 [3, 2] (.prime 283 [2] (.exp 3 (.tooSmall) (.above)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 179 [2, 5, 2, 3, 2] (.raise 264 269 [2, 5, 2, 3, 2] (.prime 271 [2] (.exp 3 (.tooSmall) (.above)) (.prime 277 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 181 [2] (.raise 251 251 [] (.prime 257 [2, 11, 2, 3, 2] (.above) (.prime 263 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 247 251 [13, 2, 3, 2] (.prime 257 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 193 [2] (.raise 230 233 [2, 3, 2] (.prime 239 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 197 [2, 3, 2] (.raise 227 227 [] (.prime 229 [2] (.above) (.prime 233 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 239 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 199 [2] (.raise 222 223 [2] (.assume 0)) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked57
    · exact checked58
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked60 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩] 113 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩, ⟨163,2,false⟩, ⟨293,2,false⟩],307), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩],167)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 1421 1423 [7, 2] (.exp 3 (.tooSmall) (.raise 1791 1801 [3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 593 593 [] (.exp 3 (.prime 599 [2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 649 653 [11, 2, 3, 2] (.tooSmall)))) (.prime 137 [2, 7, 2, 3, 2] (.raise 518 521 [2, 3, 2] (.exp 3 (.tooSmall) (.raise 560 563 [2, 3, 2] (.tooSmall)))) (.prime 139 [2] (.raise 441 443 [3, 2] (.exp 3 (.tooSmall) (.raise 471 479 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 422 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 449 449 [] (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))))) (.prime 151 [2] (.raise 350 353 [2, 3, 2] (.exp 3 (.tooSmall) (.raise 369 373 [3, 2, 7, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 339 347 [3, 2, 11, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 357 359 [3, 2] (.tooSmall)))) (.prime 163 [2, 3, 2, 7, 2] (.raise 312 313 [2] (.prime 317 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 291 293 [3, 2] (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.assume 0) (.tooSmall))) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked56
    · exact checked59
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked61 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨19,4,false⟩, ⟨113,2,false⟩] 9547 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 9551 [2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9587 [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked62 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨19,4,false⟩, ⟨113,2,false⟩] 9461 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨19,4,false⟩, ⟨113,2,false⟩],9547)]) ?_ (tree := (.prime 9463 [2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9467 [2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9473 [2, 17, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9479 [2, 5, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9491 [2, 19, 2, 3, 2, 5, 2, 53, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9497 [2, 11, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9511 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 37, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9521 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9533 [2, 89, 2, 3, 2, 7, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9539 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9547 [2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked61
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked63 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨19,4,false⟩, ⟨113,2,false⟩] 9739 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 9743 [2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9749 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9767 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 43, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9769 [2] (.exp 4 (.tooSmall) (.above)) (.prime 9781 [2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9787 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9791 [2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9803 [2, 7, 2, 3, 2, 97, 2, 41, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 9811 [2, 5, 2, 3, 2, 17, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked64 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩, ⟨113,2,false⟩] 127 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,true⟩, ⟨19,4,false⟩, ⟨113,2,false⟩],9461), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,6,false⟩, ⟨19,4,false⟩, ⟨113,2,false⟩],9739)]) ?_ (tree := (.raise 3982 3989 [2, 7, 2, 5, 2, 3, 2] (.exp 3 (.prime 4001 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 4003 [2] (.exp 2 (.tooSmall) (.above)) (.prime 4007 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4013 [2, 19, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4019 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4021 [2] (.exp 2 (.tooSmall) (.above)) (.prime 4027 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.prime 4049 [2, 3, 2, 29, 2, 37, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))))))))) (.raise 9456 9461 [2, 7, 2, 3, 2] (.exp 2 (.assume 0) (.raise 9701 9719 [89, 2, 31, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.prime 9721 [2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9733 [2, 3, 2, 5, 2, 71, 2, 3, 2, 37, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 9739 [2, 3, 2, 7, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked62
    · exact checked63
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked65 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,true⟩, ⟨139,2,false⟩] 521 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 523 [2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked66 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩, ⟨179,2,false⟩] 293 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked67 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 278 281 [2, 3, 2] (.prime 283 [2] (.exp 3 (.tooSmall) (.above)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 193 [2] (.raise 257 257 [] (.prime 263 [2, 7, 2, 3, 2] (.above) (.prime 269 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 197 [2, 3, 2] (.raise 254 257 [2, 3, 2] (.prime 263 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 269 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 199 [2] (.raise 247 251 [13, 2, 3, 2] (.prime 257 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 244 251 [2, 5, 2, 13, 2, 3, 2] (.prime 257 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 228 229 [2] (.prime 233 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 239 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked68 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩] 149 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩, ⟨179,2,false⟩],293), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩],181)]) ?_ (tree := (.prime 151 [2] (.raise 416 419 [2, 3, 2] (.exp 3 (.tooSmall) (.raise 442 443 [2] (.prime 449 [2, 5, 2, 3, 2] (.exp 2 (.exp 3 (.tooSmall) (.exp 4 (.exp 5 (.tooSmall) (.above)) (.above))) (.above)) (.tooSmall))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 401 401 [] (.exp 3 (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.above) (.tooSmall)) (.raise 426 431 [2, 7, 2, 3, 2] (.tooSmall)))) (.prime 163 [2, 3, 2, 7, 2] (.raise 364 367 [2, 5, 2] (.exp 3 (.tooSmall) (.raise 384 389 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 335 337 [5, 2] (.exp 3 (.tooSmall) (.raise 352 353 [2] (.tooSmall)))) (.prime 173 [2, 13, 2, 3, 2] (.raise 319 331 [11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.raise 335 337 [5, 2] (.tooSmall)))) (.prime 179 [2, 5, 2, 3, 2] (.raise 299 307 [13, 2, 7, 2, 3, 2, 5, 2] (.prime 311 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 313 [2] (.exp 3 (.tooSmall) (.above)) (.prime 317 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 181 [2] (.raise 283 283 [] (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.above) (.assume 0))) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked66
    · exact checked67
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked69 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩] 109 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩, ⟨113,2,false⟩],127), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,true⟩, ⟨139,2,false⟩],521), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩],149)]) ?_ (tree := (.prime 113 [2, 3, 2] (.above) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.assume 0) (.prime 131 [2, 3, 2] (.raise 810 811 [2] (.exp 3 (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)) (.raise 918 919 [2] (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.above)) (.tooSmall))))) (.prime 137 [2, 7, 2, 3, 2] (.raise 677 677 [] (.exp 3 (.prime 683 [2, 7, 2, 3, 2] (.above) (.tooSmall)) (.raise 751 751 [] (.prime 757 [2, 3, 2, 5, 2] (.above) (.tooSmall))))) (.prime 139 [2] (.raise 551 557 [19, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 599 599 [] (.prime 601 [2] (.above) (.prime 607 [2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.exp 3 (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.exp 5 (.tooSmall) (.above)))) (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)))) (.tooSmall)))))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 521 521 [] (.exp 3 (.assume 1) (.raise 564 569 [2, 5, 2, 3, 2] (.tooSmall)))) (.assume 2)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked64
    · exact checked65
    · exact checked68
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked70 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨19,2,false⟩] 107 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,4,false⟩, ⟨109,2,false⟩],4357), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨19,2,false⟩],113), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨19,2,false⟩],109)]) ?_ (tree := (.exp 2 (.prime 109 [2] (.raise 4925 4931 [5, 2, 13, 2, 3, 2] (.exp 3 (.prime 4933 [2] (.exp 4 (.tooSmall) (.above)) (.prime 4937 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 4943 [2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 4951 [2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.raise 17342 17351 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.raise 17464 17467 [2, 5, 2] (.tooSmall))) (.raise 17591 17597 [7, 2, 73, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 17716 17729 [2, 7, 2, 13, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)))))))) (.prime 113 [2, 3, 2] (.raise 2659 2659 [] (.exp 3 (.prime 2663 [2, 3, 2] (.above) (.prime 2671 [2, 5, 2, 3, 2, 17, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.raise 4335 4337 [3, 2] (.prime 4339 [2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 4349 [2, 3, 2, 43, 2, 5, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 4357 [2, 19, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.assume 0))))))) (.assume 1))) (.raise 109 109 [] (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked55
    · exact checked60
    · exact checked69
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked71 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨23,4,false⟩, ⟨59,2,false⟩] 659 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 661 [2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked72 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨23,2,false⟩, ⟨79,2,false⟩, ⟨157,2,false⟩] 163 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked73 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨23,2,false⟩] 83 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 89 [2, 5, 2, 3, 2] (.raise 142 149 [2, 11, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 152 157 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 127 127 [] (.exp 2 (.prime 131 [2, 3, 2] (.above) (.tooSmall)) (.raise 135 137 [3, 2] (.prime 139 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 101 [2, 3, 2] (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 103 [2] (.raise 109 109 [] (.exp 2 (.prime 113 [2, 3, 2] (.above) (.tooSmall)) (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.exp 2 (.prime 107 [2, 3, 2] (.prime 109 [2] (.above) (.tooSmall)) (.tooSmall)) (.prime 107 [2, 3, 2] (.raise 112 113 [2] (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 109 [2] (.prime 113 [2, 3, 2] (.exp 3 (.tooSmall) (.exp 2 (.tooSmall) (.exp 4 (.tooSmall) (.exp 5 (.tooSmall) (.exp 3 (.tooSmall) (.above)))))) (.tooSmall)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked74 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨23,2,false⟩] 61 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨23,2,false⟩, ⟨79,2,false⟩, ⟨157,2,false⟩],163), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨23,2,false⟩],83)]) ?_ (tree := (.prime 67 [2, 3, 2, 5, 2] (.raise 382 383 [2] (.exp 2 (.prime 389 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.raise 462 463 [2] (.prime 467 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))))) (.prime 71 [2, 3, 2] (.raise 243 251 [3, 2, 5, 2, 13, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 273 277 [3, 2, 5, 2] (.prime 281 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 73 [2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 2 (.tooSmall) (.raise 222 223 [2] (.prime 227 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 79 [2, 3, 2, 7, 2] (.raise 187 191 [11, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 204 211 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 156 157 [2] (.exp 2 (.prime 163 [2, 3, 2, 7, 2] (.assume 0) (.tooSmall)) (.raise 168 173 [2, 13, 2, 3, 2] (.tooSmall)))) (.assume 1))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked72
    · exact checked73
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked75 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨29,2,true⟩, ⟨37,2,false⟩, ⟨929,2,false⟩] 937 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked76 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨29,2,false⟩, ⟨37,2,false⟩] 937 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 941 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 947 [2, 23, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 953 [2, 13, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 967 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.prime 971 [2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 977 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 983 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked77 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨29,4,false⟩, ⟨37,2,false⟩] 1723 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1733 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1741 [2, 5, 2, 3, 2, 37, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1747 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1753 [2, 3, 2, 17, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1759 [2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1777 [2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked78 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨29,2,false⟩, ⟨37,2,false⟩] 1597 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨29,4,false⟩, ⟨37,2,false⟩],1723)]) ?_ (tree := (.exp 3 (.prime 1601 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1607 [2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1609 [2] (.exp 4 (.tooSmall) (.above)) (.prime 1613 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1619 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1621 [2] (.exp 4 (.tooSmall) (.above)) (.prime 1627 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1637 [2, 3, 2, 7, 2, 23, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1657 [2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))))))))) (.raise 1694 1697 [2, 3, 2] (.prime 1699 [2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 1721 [2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1723 [2] (.exp 4 (.tooSmall) (.above)) (.assume 0)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked77
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked79 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨29,2,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨29,2,true⟩, ⟨37,2,false⟩, ⟨929,2,false⟩],937), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,true⟩, ⟨29,2,false⟩, ⟨37,2,false⟩],937), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨29,2,false⟩, ⟨37,2,false⟩],1597)]) ?_ (tree := (.raise 35 37 [5, 2] (.prime 41 [2, 3, 2] (.raise 923 929 [13, 2, 5, 2, 3, 2] (.exp 2 (.prime 937 [2, 7, 2, 3, 2, 5, 2] (.exp 3 (.assume 0) (.above)) (.assume 1)) (.raise 1584 1597 [2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2] (.assume 2)))) (.prime 43 [2] (.raise 264 269 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 300 307 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 47 [2, 3, 2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 2 (.tooSmall) (.raise 223 223 [] (.prime 227 [2, 3, 2] (.above) (.tooSmall))))) (.prime 53 [2, 7, 2, 3, 2] (.raise 144 149 [2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 154 157 [2, 5, 2] (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 106 107 [2] (.exp 2 (.prime 109 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 111 113 [3, 2] (.tooSmall)))) (.prime 61 [2] (.raise 88 89 [2] (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 67 [2, 3, 2, 5, 2] (.raise 84 89 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 71 [2, 3, 2] (.raise 74 79 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 73 [2] (.prime 79 [2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)) (.tooSmall)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked75
    · exact checked76
    · exact checked78
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked80 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨31,2,false⟩, ⟨61,2,false⟩] 71 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 73 [2] (.exp 2 (.tooSmall) (.above)) (.prime 79 [2, 3, 2, 7, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked81 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨31,2,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨31,2,false⟩, ⟨61,2,false⟩],71)]) ?_ (tree := (.prime 41 [2, 3, 2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 342 347 [2, 7, 2, 3, 2] (.prime 349 [2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 353 [2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above)))) (.tooSmall)))))) (.prime 43 [2] (.raise 164 167 [2, 3, 2] (.exp 2 (.tooSmall) (.raise 178 179 [2] (.prime 181 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 47 [2, 3, 2] (.raise 138 139 [2] (.exp 2 (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)) (.raise 147 149 [3, 2] (.tooSmall)))) (.prime 53 [2, 7, 2, 3, 2] (.raise 108 109 [2] (.exp 2 (.tooSmall) (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 85 89 [5, 2, 3, 2] (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 61 [2] (.raise 73 73 [] (.prime 79 [2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 67 [2, 3, 2, 5, 2] (.raise 70 71 [2] (.assume 0)) (.tooSmall))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked80
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked82 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨37,2,true⟩, ⟨47,2,true⟩, ⟨71,2,false⟩] 73 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.tooSmall) (.exp 5 (.tooSmall) (.above)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked83 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨29,2,false⟩],31), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨31,2,false⟩],37), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨37,2,true⟩, ⟨47,2,true⟩, ⟨71,2,false⟩],73)]) ?_ (tree := (.prime 31 [2] (.assume 0) (.prime 37 [2, 3, 2, 5, 2] (.assume 1) (.prime 41 [2, 3, 2] (.prime 43 [2] (.raise 87 89 [3, 2] (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 47 [2, 3, 2] (.raise 79 79 [] (.prime 83 [2, 3, 2] (.above) (.tooSmall))) (.prime 53 [2, 7, 2, 3, 2] (.raise 68 71 [2, 3, 2] (.prime 73 [2] (.exp 2 (.tooSmall) (.exp 3 (.exp 4 (.assume 2) (.above)) (.above))) (.tooSmall))) (.prime 59 [2, 5, 2, 3, 2] (.prime 61 [2] (.exp 2 (.exp 3 (.exp 4 (.exp 5 (.tooSmall) (.above)) (.above)) (.above)) (.above)) (.tooSmall)) (.tooSmall))))) (.prime 43 [2] (.prime 47 [2, 3, 2] (.raise 65 67 [5, 2] (.prime 71 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 53 [2, 7, 2, 3, 2] (.raise 58 59 [2] (.prime 61 [2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.tooSmall))) (.prime 47 [2, 3, 2] (.prime 53 [2, 7, 2, 3, 2] (.raise 54 59 [2, 5, 2, 3, 2] (.tooSmall)) (.tooSmall)) (.tooSmall))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked79
    · exact checked81
    · exact checked82
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_case_13 : Closed 13 [⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨17,2,false⟩],19), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨19,2,false⟩],107), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,4,false⟩, ⟨23,4,false⟩, ⟨59,2,false⟩],659), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨23,2,false⟩],61), ([⟨3,2,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩],29)]) ?_ (tree := (.raise 16 17 [2] (.prime 19 [2] (.assume 0) (.prime 23 [2, 3, 2] (.raise 104 107 [2, 3, 2] (.assume 1)) (.prime 29 [2, 5, 2, 3, 2] (.raise 52 53 [2] (.prime 59 [2, 5, 2, 3, 2] (.raise 9770 9781 [2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (.exp 2 (.exp 3 (.exp 4 (.tooSmall) (.raise 10455 10457 [3, 2] (.tooSmall))) (.raise 49211 49211 [] (.exp 4 (.exp 3 (.prime 49223 [2, 29, 2, 3, 2, 7, 2, 83, 2, 3, 2] (.above) (.tooSmall)) (.raise 49590 49597 [2, 101, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 73497 73517 [3, 2, 67, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 74345 74353 [5, 2, 7, 2, 3, 2, 149, 2] (.prime 74357 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 74363 [2, 23, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))))))) (.above))) (.prime 61 [2] (.raise 487 487 [] (.exp 2 (.prime 491 [2, 3, 2] (.above) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.prime 503 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 509 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.raise 624 631 [2, 5, 2, 3, 2, 17, 2] (.exp 3 (.tooSmall) (.raise 658 659 [2] (.assume 2)))))) (.assume 3)))) (.assume 4)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked54
    · exact checked70
    · exact checked71
    · exact checked74
    · exact checked83
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked85 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,2,true⟩, ⟨163,2,false⟩] 239 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 241 [2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked86 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,2,true⟩] 167 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 173 [2, 13, 2, 3, 2] (.raise 231 233 [3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 220 223 [2, 13, 2] (.tooSmall)) (.prime 181 [2] (.raise 211 211 [] (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 208 211 [2, 11, 2] (.tooSmall)) (.prime 193 [2] (.raise 196 197 [2] (.tooSmall)) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked87 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,6,false⟩, ⟨109,2,false⟩, ⟨2659,2,false⟩] 2663 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked88 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,4,false⟩] 191 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 193 [2] (.raise 230 233 [2, 3, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 227 227 [] (.prime 229 [2] (.above) (.tooSmall))) (.prime 199 [2] (.raise 222 223 [2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 219 223 [3, 2, 13, 2] (.tooSmall)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked89 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,4,false⟩] 113 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,4,false⟩],191)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 1408 1409 [2] (.prime 1423 [2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 131 [2, 3, 2] (.raise 590 593 [2, 3, 2] (.prime 599 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 137 [2, 7, 2, 3, 2] (.raise 516 521 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 440 443 [2, 3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 420 421 [2] (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 151 [2] (.raise 349 349 [] (.prime 353 [2, 3, 2] (.above) (.tooSmall))) (.prime 157 [2, 3, 2, 5, 2] (.raise 338 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 312 313 [2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 290 293 [2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 278 281 [2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 263 263 [] (.prime 269 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 181 [2] (.raise 250 251 [2] (.prime 257 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 246 251 [2, 13, 2, 3, 2] (.tooSmall)) (.assume 0))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked88
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked90 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,4,false⟩] 97 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,6,false⟩, ⟨109,2,false⟩, ⟨2659,2,false⟩],2663), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,4,false⟩],113)]) ?_ (tree := (.raise 104 107 [2, 3, 2] (.prime 109 [2] (.raise 4770 4783 [2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.exp 3 (.prime 4787 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 4789 [2] (.exp 4 (.tooSmall) (.above)) (.prime 4793 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.raise 4914 4919 [2, 5, 2, 3, 2] (.prime 4931 [2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 4933 [2] (.exp 4 (.tooSmall) (.above)) (.prime 4937 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))))) (.prime 113 [2, 3, 2] (.raise 2613 2617 [3, 2, 5, 2] (.prime 2621 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 2633 [2, 43, 2, 3, 2, 37, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 2647 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.prime 2657 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 2659 [2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.prime 2663 [2, 3, 2] (.exp 3 (.tooSmall) (.assume 0)) (.tooSmall)))))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked87
    · exact checked89
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked91 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,4,false⟩, ⟨41,2,true⟩] 5443 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 5449 [2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5471 [2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5477 [2, 13, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5479 [2] (.exp 3 (.tooSmall) (.above)) (.prime 5483 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5501 [2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5503 [2] (.exp 3 (.tooSmall) (.above)) (.prime 5507 [2, 3, 2] (.exp 3 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked92 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,2,false⟩, ⟨41,2,false⟩] 1571 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,4,false⟩, ⟨41,2,true⟩],5443)]) ?_ (tree := (.exp 3 (.prime 1579 [2, 11, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1583 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1597 [2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1601 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1607 [2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 5422 5431 [2, 11, 2, 5, 2, 3, 2, 61, 2] (.exp 4 (.prime 5437 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5441 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5443 [2] (.exp 3 (.tooSmall) (.above)) (.assume 0)))) (.raise 5885 5897 [5, 2, 7, 2, 3, 2, 43, 2, 71, 2, 3, 2] (.prime 5903 [2, 17, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5923 [2, 5, 2, 3, 2, 19, 2, 23, 2, 3, 2, 5, 2, 61, 2, 3, 2, 31, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5927 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5939 [2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5953 [2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2] (.exp 3 (.tooSmall) (.above)) (.prime 5981 [2, 3, 2, 7, 2, 59, 2, 3, 2, 67, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked91
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked93 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,2,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [2, 3, 2] (.prime 89 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.exp 5 (.tooSmall) (.above))))) (.tooSmall)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked94 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,2,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,2,false⟩, ⟨41,2,false⟩],1571), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,2,false⟩],79)]) ?_ (tree := (.raise 40 41 [2] (.prime 43 [2] (.raise 1570 1571 [2] (.assume 0)) (.prime 47 [2, 3, 2] (.raise 556 557 [2] (.exp 3 (.prime 563 [2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 744 751 [2, 5, 2, 3, 2, 7, 2] (.prime 757 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.prime 53 [2, 7, 2, 3, 2] (.raise 262 263 [2] (.exp 3 (.prime 269 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 297 307 [3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 159 163 [3, 2, 7, 2] (.exp 3 (.tooSmall) (.raise 172 173 [2] (.tooSmall)))) (.prime 61 [2] (.raise 122 127 [2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.raise 129 131 [3, 2] (.tooSmall)))) (.prime 67 [2, 3, 2, 5, 2] (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 71 [2, 3, 2] (.raise 97 97 [] (.prime 101 [2, 3, 2] (.above) (.prime 103 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 73 [2] (.raise 90 97 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 87 89 [3, 2] (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked92
    · exact checked93
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked95 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨29,2,false⟩, ⟨109,2,false⟩] 113 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked96 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨17,2,false⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [2, 3, 2, 5, 2] (.raise 85 89 [5, 2, 3, 2] (.tooSmall)) (.prime 41 [2, 3, 2] (.raise 58 59 [2] (.prime 61 [2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 43 [2] (.raise 50 53 [2, 3, 2] (.tooSmall)) (.prime 47 [2, 3, 2] (.raise 48 53 [2, 7, 2, 3, 2] (.tooSmall)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked97 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨13,2,false⟩],17), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨17,4,false⟩, ⟨29,2,false⟩, ⟨109,2,false⟩],113), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨17,2,false⟩],31)]) ?_ (tree := (.prime 17 [2, 3, 2] (.assume 0) (.prime 19 [2] (.raise 22 23 [2] (.prime 29 [2, 5, 2, 3, 2] (.raise 8936 8941 [2, 3, 2, 7, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 33479 33479 [] (.exp 4 (.prime 33487 [2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 33653 33679 [73, 2, 5, 2, 3, 2, 97, 2, 41, 2, 3, 2, 5, 2, 131, 2, 3, 2, 11, 2, 151, 2, 3, 2, 7, 2] (.tooSmall))))) (.above))) (.prime 31 [2] (.raise 106 107 [2] (.prime 109 [2] (.exp 3 (.tooSmall) (.above)) (.prime 113 [2, 3, 2] (.exp 3 (.tooSmall) (.assume 1)) (.tooSmall)))) (.assume 2)))) (.prime 23 [2, 3, 2] (.prime 29 [2, 5, 2, 3, 2] (.raise 151 151 [] (.prime 157 [2, 3, 2, 5, 2] (.above) (.prime 163 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall)))) (.prime 31 [2] (.raise 63 67 [3, 2, 5, 2] (.tooSmall)) (.prime 37 [2, 3, 2, 5, 2] (.raise 55 59 [5, 2, 3, 2] (.tooSmall)) (.prime 41 [2, 3, 2] (.raise 42 43 [2] (.prime 47 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.tooSmall))))) (.prime 29 [2, 5, 2, 3, 2] (.prime 31 [2] (.raise 39 41 [3, 2] (.tooSmall)) (.prime 37 [2, 3, 2, 5, 2] (.tooSmall) (.tooSmall))) (.tooSmall)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked94
    · exact checked95
    · exact checked96
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_case_1093 : Closed 1093 [⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,2,true⟩, ⟨163,2,false⟩],239), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,2,true⟩],167), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩, ⟨11,4,false⟩],97), ([⟨3,6,true⟩, ⟨5,1,true⟩, ⟨1093,2,false⟩],13)]) ?_ (tree := (.prime 13 [2] (.raise 97 97 [] (.exp 3 (.prime 101 [2, 3, 2] (.above) (.prime 103 [2] (.raise 2534 2539 [2, 3, 2, 43, 2] (.prime 2543 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 107 [2, 3, 2] (.raise 1699 1699 [] (.prime 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 109 [2] (.raise 1047 1049 [3, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 886 887 [2] (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 687 691 [3, 2, 13, 2] (.tooSmall)) (.prime 131 [2, 3, 2] (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 373 373 [] (.prime 379 [2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 139 [2] (.raise 331 331 [] (.prime 337 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 320 331 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 151 [2] (.raise 277 277 [] (.prime 281 [2, 3, 2] (.above) (.tooSmall))) (.prime 157 [2, 3, 2, 5, 2] (.raise 270 271 [2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 253 257 [11, 2, 3, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 239 239 [] (.assume 0)) (.assume 1))))))))))))))) (.assume 2))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked85
    · exact checked86
    · exact checked90
    · exact checked97
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_eleven_4 : Closed 3221 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,4,true⟩, ⟨3221,2,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 72 73 [2] (.prime 79 [2, 3, 2, 7, 2] (.raise 12658 12659 [2] (.exp 4 (.tooSmall) (.raise 13084 13093 [2, 5, 2, 23, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 83 [2, 3, 2] (.raise 883 883 [] (.prime 887 [2, 3, 2] (.above) (.tooSmall))) (.prime 89 [2, 5, 2, 3, 2] (.raise 571 571 [] (.prime 577 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 389 389 [] (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 101 [2, 3, 2] (.raise 285 293 [3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 103 [2] (.raise 255 257 [3, 2] (.tooSmall)) (.prime 107 [2, 3, 2] (.raise 243 251 [3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 109 [2] (.raise 223 223 [] (.prime 227 [2, 3, 2] (.above) (.tooSmall))) (.prime 113 [2, 3, 2] (.raise 215 223 [5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 201 211 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 131 [2, 3, 2] (.raise 168 173 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 161 163 [7, 2] (.tooSmall)) (.prime 139 [2] (.raise 153 157 [3, 2, 5, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 150 151 [2] (.tooSmall)) (.tooSmall))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_eleven_6 : Closed 43 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,6,true⟩, ⟨43,2,false⟩, ⟨45319,2,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.above)) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_eleven_10 : Closed 15797 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,10,true⟩, ⟨15797,2,false⟩, ⟨1806113,2,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 71 71 [] (.prime 73 [2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_eleven_12 : Closed 1093 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,12,true⟩, ⟨1093,2,false⟩, ⟨3158528101,2,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 75 79 [3, 2, 7, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked103 : Closed 13 [⟨3,8,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨757,2,false⟩, ⟨59,2,false⟩] 137 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.tooSmall) (.raise 144 149 [2, 5, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked104 : Closed 13 [⟨3,8,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨757,2,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [2, 3, 2, 5, 2] (.raise 125 127 [5, 2] (.exp 2 (.tooSmall) (.raise 133 137 [7, 2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 106 107 [2] (.exp 2 (.tooSmall) (.raise 111 113 [3, 2] (.tooSmall)))) (.prime 73 [2] (.raise 97 97 [] (.prime 101 [2, 3, 2] (.above) (.prime 103 [2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))) (.prime 79 [2, 3, 2, 7, 2] (.raise 93 97 [3, 2, 5, 2] (.prime 101 [2, 3, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall))) (.prime 83 [2, 3, 2] (.raise 85 89 [5, 2, 3, 2] (.tooSmall)) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_more_three_8 : Closed 13 [⟨3,8,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨757,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,8,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨757,2,false⟩, ⟨59,2,false⟩],137), ([⟨3,8,true⟩, ⟨5,1,true⟩, ⟨13,2,false⟩, ⟨757,2,false⟩],61)]) ?_ (tree := (.raise 41 41 [] (.prime 43 [2] (.above) (.prime 47 [2, 3, 2] (.raise 1016 1019 [2, 3, 2] (.exp 2 (.prime 1021 [2] (.exp 4 (.tooSmall) (.above)) (.prime 1031 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.raise 1881 1889 [3, 2, 7, 2, 5, 2, 3, 2] (.prime 1901 [2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 1907 [2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1913 [2, 23, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1931 [2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1933 [2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.prime 1949 [2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))))))))) (.prime 53 [2, 7, 2, 3, 2] (.raise 333 337 [3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 392 397 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 183 191 [3, 2, 5, 2, 11, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 61 [2] (.raise 135 137 [3, 2] (.assume 0)) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked103
    · exact checked104
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked106 : Closed 23 [⟨3,10,true⟩, ⟨5,1,true⟩, ⟨23,2,true⟩, ⟨3851,2,false⟩, ⟨17,4,false⟩] 8893 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 8923 [2, 3, 2, 7, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 59, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_more_three_10 : Closed 23 [⟨3,10,true⟩, ⟨5,1,true⟩, ⟨23,2,false⟩, ⟨3851,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,10,true⟩, ⟨5,1,true⟩, ⟨23,2,true⟩, ⟨3851,2,false⟩, ⟨17,4,false⟩],8893)]) ?_ (tree := (.raise 16 17 [2] (.prime 19 [2] (.raise 3166 3167 [2] (.exp 4 (.exp 2 (.tooSmall) (.raise 4277 4283 [7, 2, 11, 2, 3, 2] (.tooSmall))) (.raise 8852 8861 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 2 (.prime 8863 [2] (.exp 4 (.tooSmall) (.above)) (.prime 8867 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 8887 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 83, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 8893 [2, 3, 2, 17, 2] (.exp 4 (.tooSmall) (.above)) (.assume 0))))) (.raise 32332 32341 [2, 7, 2, 5, 2, 3, 2, 73, 2] (.exp 4 (.exp 2 (.tooSmall) (.raise 32495 32497 [5, 2] (.tooSmall))) (.raise 33082 33083 [2] (.exp 2 (.prime 33091 [2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 33253 33287 [11, 2, 3, 2, 7, 2, 79, 2, 3, 2, 29, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 107, 2, 3, 2, 23, 2, 83, 2, 3, 2] (.tooSmall)))))))))) (.prime 29 [2, 3, 2, 0, 2, 5, 2, 3, 2] (.raise 147 149 [3, 2] (.prime 151 [2] (.exp 4 (.exp 2 (.tooSmall) (.above)) (.above)) (.prime 157 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.exp 2 (.tooSmall) (.above))) (.tooSmall)))) (.prime 31 [2] (.raise 39 41 [3, 2] (.tooSmall)) (.prime 37 [2, 3, 2, 5, 2] (.tooSmall) (.tooSmall))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked106
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked108 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,2,true⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked109 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,true⟩, ⟨101,2,false⟩] 9431 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 9433 [2] (.exp 4 (.tooSmall) (.above)) (.prime 9437 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9439 [2] (.exp 4 (.tooSmall) (.above)) (.prime 9461 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9463 [2] (.exp 4 (.tooSmall) (.above)) (.prime 9467 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9473 [2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked110 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩, ⟨107,2,false⟩, ⟨1511,2,false⟩] 1523 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked111 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩, ⟨167,2,false⟩] 173 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 247 251 [13, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked112 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩] 173 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 179 [2, 5, 2, 3, 2] (.raise 235 239 [5, 2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 225 227 [3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 221 223 [13, 2] (.tooSmall)) (.prime 193 [2] (.raise 208 211 [2, 11, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 206 211 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 199 [2] (.raise 201 211 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked113 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩] 109 := by
  refine check_sound (hyp := [([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩, ⟨167,2,false⟩],173), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩],173)]) ?_ (tree := (.prime 113 [2, 3, 2] (.raise 1190 1193 [2, 3, 2] (.prime 1201 [2, 5, 2, 3, 2, 11, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 856 857 [2] (.prime 859 [2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 863 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 465 467 [3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 418 419 [2] (.prime 421 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 139 [2] (.raise 366 367 [2] (.prime 373 [2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 353 353 [] (.prime 359 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 151 [2] (.raise 301 307 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 293 293 [] (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 163 [2, 3, 2, 7, 2] (.raise 273 277 [3, 2, 5, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 256 257 [2] (.prime 263 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.assume 0) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked111
    · exact checked112
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked114 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩] 103 := by
  refine check_sound (hyp := [([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩, ⟨107,2,false⟩, ⟨1511,2,false⟩],1523), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩],109)]) ?_ (tree := (.prime 107 [2, 3, 2] (.raise 3326 3329 [2, 3, 2] (.prime 3331 [2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 3343 [2, 3, 2, 5, 2, 47, 2, 3, 2, 13, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.prime 3347 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 3359 [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 3361 [2] (.exp 3 (.tooSmall) (.above)) (.prime 3371 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 3373 [2] (.exp 3 (.tooSmall) (.above)) (.prime 3389 [2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 3391 [2] (.exp 3 (.tooSmall) (.above)) (.prime 3407 [2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 41, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 3413 [2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above)))) (.tooSmall))))))))))))) (.prime 109 [2] (.raise 1499 1499 [] (.prime 1511 [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.prime 1523 [2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2] (.assume 0) (.tooSmall)))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked110
    · exact checked113
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked115 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩] 97 := by
  refine check_sound (hyp := [([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,true⟩, ⟨101,2,false⟩],9431), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩],103)]) ?_ (tree := (.raise 99 101 [3, 2] (.prime 103 [2] (.raise 9385 9391 [5, 2, 3, 2, 41, 2] (.exp 3 (.prime 9397 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9403 [2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9413 [2, 3, 2, 23, 2, 97, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9419 [2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 9421 [2] (.exp 4 (.tooSmall) (.above)) (.prime 9431 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.assume 0))))))) (.raise 9960 9967 [2, 7, 2, 3, 2, 5, 2] (.prime 9973 [2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.above)) (.prime 10007 [2, 3, 2, 11, 2, 17, 2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 97, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 10009 [2] (.exp 4 (.tooSmall) (.above)) (.prime 10037 [2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 79, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 10039 [2] (.exp 4 (.tooSmall) (.above)) (.prime 10061 [2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 89, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 10067 [2, 29, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked109
    · exact checked114
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked116 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,2,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,2,true⟩],181), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,4,false⟩],97)]) ?_ (tree := (.raise 93 97 [3, 2, 5, 2] (.exp 3 (.prime 101 [2, 3, 2] (.raise 2275 2281 [5, 2, 3, 2, 43, 2] (.tooSmall)) (.prime 103 [2] (.raise 1174 1181 [2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 107 [2, 3, 2] (.raise 956 967 [2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 109 [2] (.raise 708 709 [2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 631 631 [] (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 523 523 [] (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 131 [2, 3, 2] (.raise 345 347 [3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 319 331 [11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 139 [2] (.raise 288 293 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 279 281 [3, 2] (.tooSmall)) (.prime 151 [2] (.raise 246 251 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 241 241 [] (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 163 [2, 3, 2, 7, 2] (.raise 227 227 [] (.prime 229 [2] (.above) (.tooSmall))) (.prime 167 [2, 3, 2] (.raise 215 223 [5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 209 211 [11, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 200 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 181 [2] (.raise 192 193 [2] (.tooSmall)) (.assume 0)))))))))))))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked108
    · exact checked115
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked117 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨13,2,false⟩] 53 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 59 [2, 5, 2, 3, 2] (.raise 149 149 [] (.exp 3 (.prime 151 [2] (.above) (.tooSmall)) (.raise 159 163 [3, 2, 7, 2] (.tooSmall)))) (.prime 61 [2] (.raise 115 127 [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 108 109 [2] (.exp 3 (.tooSmall) (.raise 114 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 93 97 [3, 2, 5, 2] (.prime 101 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 73 [2] (.raise 86 89 [2, 3, 2] (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 79 [2, 3, 2, 7, 2] (.raise 83 83 [] (.prime 89 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked118 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨13,2,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨13,2,false⟩],53)]) ?_ (tree := (.raise 39 41 [3, 2] (.prime 43 [2] (.raise 914 919 [2, 3, 2, 7, 2] (.exp 3 (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 1558 1559 [2] (.prime 1567 [2, 7, 2, 3, 2, 5, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 1571 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1579 [2, 11, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1583 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1597 [2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1601 [2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.prime 1607 [2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 3 (.tooSmall) (.above))) (.tooSmall))))))))))) (.prime 47 [2, 3, 2] (.raise 444 449 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 555 557 [3, 2] (.prime 563 [2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.prime 53 [2, 7, 2, 3, 2] (.raise 234 239 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 262 263 [2] (.tooSmall)))) (.assume 0)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked117
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked119 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨17,2,true⟩, ⟨23,2,false⟩] 1759 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 2052 2053 [2] (.prime 2063 [2, 3, 2, 11, 2, 29, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked120 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨17,4,false⟩, ⟨23,2,false⟩] 2729 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.prime 2731 [2] (.above) (.prime 2741 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.raise 3517 3517 [] (.prime 3527 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.above) (.prime 3529 [2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_more_three_12 : Closed 797161 [⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨11,2,false⟩],13), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨13,2,false⟩],17), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨17,2,true⟩, ⟨23,2,false⟩],1759), ([⟨3,12,true⟩, ⟨5,1,true⟩, ⟨797161,2,false⟩, ⟨17,4,false⟩, ⟨23,2,false⟩],2729)]) ?_ (tree := (.prime 13 [2] (.assume 0) (.prime 17 [2, 3, 2] (.assume 1) (.prime 19 [2] (.raise 22 23 [2] (.prime 29 [2, 5, 2, 3, 2] (.raise 1757 1759 [7, 2] (.exp 3 (.assume 2) (.raise 2729 2729 [] (.assume 3)))) (.prime 31 [2] (.raise 101 101 [] (.prime 103 [2] (.above) (.prime 107 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 37 [2, 3, 2, 5, 2] (.raise 82 83 [2] (.prime 89 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 41 [2, 3, 2] (.raise 57 59 [3, 2] (.tooSmall)) (.prime 43 [2] (.raise 49 53 [7, 2, 3, 2] (.tooSmall)) (.prime 47 [2, 3, 2] (.prime 53 [2, 7, 2, 3, 2] (.above) (.tooSmall)) (.tooSmall)))))))) (.prime 23 [2, 3, 2] (.prime 29 [2, 5, 2, 3, 2] (.raise 141 149 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 31 [2] (.raise 61 61 [] (.prime 67 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 37 [2, 3, 2, 5, 2] (.raise 54 59 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 41 [2, 3, 2] (.raise 42 43 [2] (.tooSmall)) (.tooSmall))))) (.prime 29 [2, 5, 2, 3, 2] (.prime 31 [2] (.raise 39 41 [3, 2] (.tooSmall)) (.prime 37 [2, 3, 2, 5, 2] (.tooSmall) (.tooSmall))) (.tooSmall))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked116
    · exact checked118
    · exact checked119
    · exact checked120
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked122 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩, ⟨2677,2,false⟩] 2683 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 103314 103319 [2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked123 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩, ⟨2963,2,false⟩] 21859 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 21863 [2, 3, 2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked124 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩, ⟨5023,2,false⟩] 5039 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 5429 5431 [61, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked125 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 5039 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 5051 [2, 71, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 5410 5413 [2, 7, 2] (.tooSmall)) (.prime 5059 [2, 31, 2, 3, 2, 13, 2] (.raise 5397 5399 [3, 2] (.tooSmall)) (.prime 5077 [2, 3, 2, 61, 2, 5, 2, 3, 2, 37, 2, 11, 2, 3, 2, 5, 2] (.raise 5388 5393 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 5081 [2, 3, 2] (.raise 5367 5381 [3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 5087 [2, 13, 2, 3, 2] (.raise 5363 5381 [31, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 5099 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 5356 5381 [2, 11, 2, 23, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 5101 [2] (.raise 5343 5347 [3, 2, 5, 2] (.tooSmall)) (.prime 5107 [2, 3, 2, 5, 2] (.raise 5341 5347 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 5113 [2, 3, 2, 19, 2] (.raise 5334 5347 [2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 5119 [2, 3, 2, 7, 2] (.raise 5328 5333 [2, 73, 2, 3, 2] (.tooSmall)) (.prime 5147 [2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.raise 5321 5323 [17, 2] (.tooSmall)) (.prime 5153 [2, 19, 2, 3, 2] (.raise 5291 5297 [11, 2, 67, 2, 3, 2] (.tooSmall)) (.prime 5167 [2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2] (.raise 5285 5297 [5, 2, 17, 2, 3, 2, 11, 2, 67, 2, 3, 2] (.tooSmall)) (.prime 5171 [2, 3, 2] (.raise 5270 5273 [2, 3, 2] (.tooSmall)) (.prime 5179 [2, 7, 2, 3, 2, 31, 2] (.raise 5266 5273 [2, 23, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 5189 [2, 3, 2, 71, 2, 5, 2, 3, 2] (.raise 5258 5261 [2, 3, 2] (.tooSmall)) (.prime 5197 [2, 29, 2, 3, 2, 5, 2] (.raise 5247 5261 [3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 5209 [2, 3, 2, 7, 2, 11, 2, 3, 2, 41, 2] (.raise 5239 5261 [13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 5227 [2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2] (.prime 5231 [2, 3, 2] (.above) (.tooSmall)) (.tooSmall))))))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked126 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 4909 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩, ⟨5023,2,false⟩],5039), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],5039)]) ?_ (tree := (.prime 4919 [2, 3, 2, 17, 2, 5, 2, 3, 2] (.raise 5569 5569 [] (.prime 5573 [2, 3, 2] (.above) (.tooSmall))) (.prime 4931 [2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 5556 5557 [2] (.tooSmall)) (.prime 4933 [2] (.raise 5541 5557 [3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4937 [2, 3, 2] (.raise 5538 5557 [2, 29, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4943 [2, 11, 2, 3, 2] (.raise 5533 5557 [11, 2, 3, 2, 7, 2, 29, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4951 [2, 5, 2, 3, 2, 7, 2] (.raise 5526 5527 [2] (.tooSmall)) (.prime 4957 [2, 3, 2, 5, 2] (.raise 5516 5519 [2, 3, 2] (.tooSmall)) (.prime 4967 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 5508 5519 [2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4969 [2] (.raise 5496 5501 [2, 23, 2, 3, 2] (.tooSmall)) (.prime 4973 [2, 3, 2] (.raise 5493 5501 [3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 4987 [2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2] (.raise 5489 5501 [11, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 4993 [2, 3, 2, 7, 2] (.raise 5472 5477 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 4999 [2, 3, 2, 19, 2] (.raise 5464 5471 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 5003 [2, 3, 2] (.raise 5457 5471 [3, 2, 53, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 5009 [2, 5, 2, 3, 2] (.raise 5453 5471 [7, 2, 5, 2, 3, 2, 53, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 5011 [2] (.raise 5445 5449 [3, 2, 13, 2] (.tooSmall)) (.prime 5021 [2, 3, 2, 5, 2, 29, 2, 3, 2] (.raise 5443 5443 [] (.prime 5449 [2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 5023 [2] (.raise 5431 5431 [] (.prime 5437 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 5039 [2, 3, 2, 11, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked124
    · exact checked125
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked127 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 4721 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],4909)]) ?_ (tree := (.prime 4723 [2] (.raise 5832 5839 [2, 19, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4729 [2, 3, 2, 29, 2] (.raise 5829 5839 [3, 2, 7, 2, 19, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4733 [2, 3, 2] (.raise 5820 5821 [2] (.tooSmall)) (.prime 4751 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 47, 2, 3, 2] (.raise 5814 5821 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 4759 [2, 7, 2, 3, 2, 67, 2] (.raise 5787 5791 [3, 2, 7, 2] (.tooSmall)) (.prime 4783 [2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.raise 5775 5779 [3, 2, 53, 2] (.tooSmall)) (.prime 4787 [2, 3, 2] (.raise 5740 5741 [2] (.tooSmall)) (.prime 4789 [2] (.raise 5735 5737 [5, 2] (.tooSmall)) (.prime 4793 [2, 3, 2] (.raise 5732 5737 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 4799 [2, 5, 2, 3, 2] (.raise 5726 5737 [2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4801 [2] (.raise 5717 5717 [] (.prime 5737 [2, 7, 2, 3, 2, 59, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 4813 [2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2] (.raise 5715 5717 [3, 2] (.tooSmall)) (.prime 4817 [2, 3, 2] (.raise 5698 5701 [2, 41, 2] (.tooSmall)) (.prime 4831 [2, 61, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 5692 5693 [2] (.tooSmall)) (.prime 4861 [2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.raise 5673 5683 [3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4871 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.raise 5632 5639 [2, 43, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4877 [2, 11, 2, 3, 2] (.raise 5618 5623 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 4889 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.raise 5611 5623 [31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4903 [2, 67, 2, 3, 2, 5, 2, 59, 2, 3, 2, 13, 2] (.raise 5595 5623 [3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4909 [2, 3, 2, 7, 2] (.raise 5577 5581 [3, 2, 7, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked126
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked128 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 4549 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],4721)]) ?_ (tree := (.prime 4561 [2, 3, 2, 29, 2, 5, 2, 3, 2, 47, 2] (.raise 6118 6121 [2, 29, 2] (.tooSmall)) (.prime 4567 [2, 3, 2, 5, 2] (.raise 6097 6101 [7, 2, 3, 2] (.tooSmall)) (.prime 4583 [2, 3, 2, 7, 2, 17, 2, 3, 2, 23, 2, 19, 2, 3, 2] (.raise 6086 6089 [2, 3, 2] (.tooSmall)) (.prime 4591 [2, 5, 2, 3, 2, 13, 2] (.raise 6058 6067 [2, 73, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4597 [2, 3, 2, 5, 2] (.raise 6044 6047 [2, 3, 2] (.tooSmall)) (.prime 4603 [2, 3, 2, 43, 2] (.raise 6033 6037 [3, 2, 5, 2] (.tooSmall)) (.prime 4621 [2, 3, 2, 17, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2] (.raise 6023 6029 [19, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4637 [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 41, 2, 3, 2] (.raise 5993 6007 [13, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4639 [2] (.raise 5966 5981 [2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.tooSmall)) (.prime 4643 [2, 3, 2] (.raise 5963 5981 [67, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.tooSmall)) (.prime 4649 [2, 5, 2, 3, 2] (.raise 5956 5981 [2, 7, 2, 59, 2, 3, 2, 67, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.tooSmall)) (.prime 4651 [2] (.raise 5946 5953 [2, 19, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 4657 [2, 3, 2, 5, 2] (.raise 5943 5953 [3, 2, 5, 2, 19, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 4663 [2, 3, 2, 59, 2] (.raise 5933 5939 [17, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4673 [2, 3, 2, 13, 2, 7, 2, 3, 2] (.raise 5923 5923 [] (.prime 5927 [2, 3, 2] (.above) (.tooSmall))) (.prime 4679 [2, 5, 2, 3, 2] (.raise 5907 5923 [3, 2, 19, 2, 23, 2, 3, 2, 5, 2, 61, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 4691 [2, 31, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.raise 5898 5903 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 4703 [2, 13, 2, 3, 2, 7, 2, 37, 2, 3, 2] (.raise 5879 5879 [] (.prime 5881 [2] (.above) (.tooSmall))) (.prime 4721 [2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 53, 2, 3, 2] (.raise 5860 5861 [2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked127
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked129 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 4373 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],4549)]) ?_ (tree := (.prime 4391 [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.raise 6468 6469 [2] (.tooSmall)) (.prime 4397 [2, 23, 2, 3, 2] (.raise 6429 6449 [3, 2, 59, 2, 7, 2, 3, 2, 41, 2, 47, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4409 [2, 53, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 6417 6421 [3, 2, 7, 2] (.tooSmall)) (.prime 4421 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 6391 6397 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4423 [2] (.raise 6366 6367 [2] (.tooSmall)) (.prime 4441 [2, 3, 2, 19, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2] (.raise 6362 6367 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 4447 [2, 3, 2, 5, 2] (.raise 6325 6329 [5, 2, 3, 2] (.tooSmall)) (.prime 4451 [2, 3, 2] (.raise 6313 6317 [59, 2, 3, 2] (.tooSmall)) (.prime 4457 [2, 61, 2, 3, 2] (.raise 6305 6311 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4463 [2, 7, 2, 3, 2] (.raise 6293 6299 [7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4481 [2, 5, 2, 3, 2, 41, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 6281 6287 [11, 2, 61, 2, 3, 2] (.tooSmall)) (.prime 4483 [2] (.raise 6246 6247 [2] (.tooSmall)) (.prime 4493 [2, 3, 2, 7, 2, 67, 2, 3, 2] (.raise 6242 6247 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 4507 [2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (.raise 6222 6229 [2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4513 [2, 3, 2, 13, 2] (.raise 6196 6197 [2] (.tooSmall)) (.prime 4517 [2, 3, 2] (.raise 6184 6197 [2, 5, 2, 23, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 4519 [2] (.raise 6177 6197 [3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 4523 [2, 3, 2] (.raise 6173 6173 [] (.prime 6197 [2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.prime 4547 [2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 6166 6173 [2, 7, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 4549 [2] (.raise 6122 6131 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked128
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked130 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 4219 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],4373)]) ?_ (tree := (.prime 4229 [2, 3, 2, 41, 2, 5, 2, 3, 2] (.raise 6838 6841 [2, 7, 2] (.tooSmall)) (.prime 4231 [2] (.raise 6811 6823 [7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 4241 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 6806 6823 [2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 4243 [2] (.raise 6781 6781 [] (.prime 6791 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.prime 4253 [2, 3, 2, 31, 2, 7, 2, 3, 2] (.raise 6775 6779 [5, 2, 3, 2] (.tooSmall)) (.prime 4259 [2, 5, 2, 3, 2] (.raise 6750 6761 [2, 43, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 4261 [2] (.raise 6735 6737 [3, 2] (.tooSmall)) (.prime 4271 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 6730 6733 [2, 53, 2] (.tooSmall)) (.prime 4273 [2] (.raise 6705 6709 [3, 2, 19, 2] (.tooSmall)) (.prime 4283 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 6700 6701 [2] (.tooSmall)) (.prime 4289 [2, 5, 2, 3, 2] (.raise 6676 6679 [2, 11, 2] (.tooSmall)) (.prime 4297 [2, 7, 2, 3, 2, 5, 2] (.raise 6661 6661 [] (.prime 6673 [2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 4327 [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.raise 6642 6653 [2, 7, 2, 3, 2, 17, 2, 61, 2, 3, 2] (.tooSmall)) (.prime 4337 [2, 3, 2, 61, 2, 7, 2, 3, 2] (.raise 6572 6577 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 4339 [2] (.raise 6549 6551 [3, 2] (.tooSmall)) (.prime 4349 [2, 3, 2, 43, 2, 5, 2, 3, 2] (.raise 6544 6547 [2, 5, 2] (.tooSmall)) (.prime 4357 [2, 19, 2, 3, 2, 5, 2] (.raise 6522 6529 [2, 11, 2, 3, 2, 61, 2] (.tooSmall)) (.prime 4363 [2, 3, 2, 7, 2] (.raise 6504 6521 [2, 5, 2, 3, 2, 23, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4373 [2, 3, 2, 11, 2, 17, 2, 3, 2] (.raise 6490 6491 [2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked129
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked131 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 4049 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],4219)]) ?_ (tree := (.prime 4051 [2] (.raise 7337 7349 [11, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4057 [2, 3, 2, 5, 2] (.raise 7330 7331 [2] (.tooSmall)) (.prime 4073 [2, 3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 7311 7321 [3, 2, 71, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4079 [2, 5, 2, 3, 2] (.raise 7259 7283 [7, 2, 53, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 4091 [2, 7, 2, 3, 2, 5, 2, 61, 2, 3, 2] (.raise 7240 7243 [2, 13, 2] (.tooSmall)) (.prime 4093 [2] (.raise 7203 7207 [3, 2, 5, 2] (.tooSmall)) (.prime 4099 [2, 3, 2, 17, 2] (.raise 7197 7207 [3, 2, 23, 2, 19, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4111 [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.raise 7178 7187 [2, 3, 2, 43, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 4127 [2, 3, 2, 5, 2, 23, 2, 3, 2, 13, 2, 7, 2, 3, 2] (.raise 7142 7151 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4129 [2] (.raise 7094 7103 [2, 3, 2, 47, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 4133 [2, 3, 2] (.raise 7088 7103 [2, 3, 2, 7, 2, 41, 2, 3, 2, 47, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 4139 [2, 5, 2, 3, 2] (.raise 7076 7079 [2, 3, 2] (.tooSmall)) (.prime 4153 [2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2] (.raise 7059 7069 [3, 2, 23, 2, 7, 2, 3, 2, 37, 2] (.tooSmall)) (.prime 4157 [2, 3, 2] (.raise 7018 7019 [2] (.tooSmall)) (.prime 4159 [2] (.raise 7007 7013 [7, 2, 43, 2, 3, 2] (.tooSmall)) (.prime 4177 [2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2] (.raise 7001 7001 [] (.prime 7013 [2, 47, 2, 3, 2, 7, 2, 43, 2, 3, 2] (.above) (.tooSmall))) (.prime 4201 [2, 3, 2, 37, 2, 47, 2, 3, 2, 53, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.raise 6951 6959 [3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4211 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 6885 6899 [3, 2, 71, 2, 83, 2, 3, 2, 61, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4217 [2, 11, 2, 3, 2] (.raise 6859 6863 [19, 2, 3, 2] (.tooSmall)) (.prime 4219 [2] (.raise 6843 6857 [3, 2, 5, 2, 41, 2, 3, 2, 13, 2, 7, 2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked130
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked132 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 3881 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],4049)]) ?_ (tree := (.prime 3889 [2, 11, 2, 3, 2, 13, 2] (.raise 7962 7963 [2] (.tooSmall)) (.prime 3907 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.raise 7928 7933 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 3911 [2, 3, 2] (.raise 7854 7867 [2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3917 [2, 7, 2, 3, 2] (.raise 7838 7841 [2, 3, 2] (.tooSmall)) (.prime 3919 [2] (.raise 7814 7817 [2, 3, 2] (.tooSmall)) (.prime 3923 [2, 3, 2] (.raise 7806 7817 [2, 37, 2, 3, 2, 73, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 3929 [2, 5, 2, 3, 2] (.raise 7790 7793 [2, 3, 2] (.tooSmall)) (.prime 3931 [2] (.raise 7767 7789 [3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 43, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 3943 [2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2] (.raise 7759 7759 [] (.prime 7789 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 43, 2, 3, 2, 13, 2] (.above) (.tooSmall))) (.prime 3947 [2, 3, 2] (.raise 7713 7717 [3, 2, 5, 2] (.tooSmall)) (.prime 3967 [2, 11, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 17, 2, 3, 2, 5, 2] (.raise 7697 7699 [43, 2] (.tooSmall)) (.prime 3989 [2, 3, 2, 11, 2, 29, 2, 3, 2, 41, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 7623 7639 [3, 2, 5, 2, 29, 2, 3, 2, 13, 2, 17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4001 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 7543 7547 [19, 2, 3, 2] (.tooSmall)) (.prime 4003 [2] (.raise 7500 7507 [2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4007 [2, 3, 2] (.raise 7493 7499 [59, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4013 [2, 19, 2, 3, 2] (.raise 7479 7481 [3, 2] (.tooSmall)) (.prime 4019 [2, 5, 2, 3, 2] (.raise 7458 7459 [2] (.tooSmall)) (.prime 4021 [2] (.raise 7438 7451 [2, 43, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 4027 [2, 3, 2, 5, 2] (.raise 7431 7433 [3, 2] (.tooSmall)) (.prime 4049 [2, 3, 2, 29, 2, 37, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 7410 7411 [2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked131
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked133 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 3719 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],3881)]) ?_ (tree := (.prime 3727 [2, 61, 2, 3, 2, 5, 2] (.raise 8743 8747 [7, 2, 3, 2] (.tooSmall)) (.prime 3733 [2, 3, 2, 7, 2] (.raise 8699 8699 [] (.prime 8707 [2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3739 [2, 3, 2, 37, 2] (.raise 8667 8669 [3, 2] (.tooSmall)) (.prime 3761 [2, 3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 8634 8641 [2, 5, 2, 3, 2, 53, 2] (.tooSmall)) (.prime 3767 [2, 53, 2, 3, 2] (.raise 8519 8521 [7, 2] (.tooSmall)) (.prime 3769 [2] (.raise 8489 8501 [13, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 3779 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 8479 8501 [61, 2, 3, 2, 17, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 3793 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2] (.raise 8428 8429 [2] (.tooSmall)) (.prime 3797 [2, 3, 2] (.raise 8360 8363 [2, 3, 2] (.tooSmall)) (.prime 3803 [2, 29, 2, 3, 2] (.raise 8340 8353 [2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3821 [2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 8311 8311 [] (.prime 8317 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3823 [2] (.raise 8227 8231 [19, 2, 3, 2] (.tooSmall)) (.prime 3833 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.raise 8217 8219 [3, 2] (.tooSmall)) (.prime 3847 [2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2] (.raise 8172 8179 [2, 11, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 3851 [2, 3, 2] (.raise 8109 8111 [3, 2] (.tooSmall)) (.prime 3853 [2] (.raise 8091 8093 [3, 2] (.tooSmall)) (.prime 3863 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 8082 8087 [2, 59, 2, 3, 2] (.tooSmall)) (.prime 3877 [2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.raise 8038 8039 [2] (.tooSmall)) (.prime 3881 [2, 3, 2] (.raise 7978 7993 [2, 79, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked132
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked134 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 3571 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],3719)]) ?_ (tree := (.prime 3581 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 9687 9689 [3, 2] (.tooSmall)) (.prime 3583 [2] (.raise 9614 9619 [2, 3, 2, 59, 2] (.tooSmall)) (.prime 3593 [2, 3, 2, 17, 2, 37, 2, 3, 2] (.raise 9600 9601 [2] (.tooSmall)) (.prime 3607 [2, 5, 2, 3, 2, 59, 2, 13, 2, 3, 2, 5, 2] (.raise 9529 9533 [13, 2, 3, 2] (.tooSmall)) (.prime 3613 [2, 3, 2, 23, 2] (.raise 9432 9433 [2] (.tooSmall)) (.prime 3617 [2, 3, 2] (.raise 9391 9391 [] (.prime 9397 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3623 [2, 7, 2, 3, 2] (.raise 9364 9371 [2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 3631 [2, 5, 2, 3, 2, 19, 2] (.raise 9324 9337 [2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3637 [2, 3, 2, 5, 2] (.raise 9272 9277 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 3643 [2, 3, 2, 11, 2] (.raise 9233 9239 [7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3659 [2, 3, 2, 7, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 9194 9199 [2, 3, 2, 17, 2] (.tooSmall)) (.prime 3671 [2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 9094 9103 [2, 5, 2, 11, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 3673 [2] (.raise 9020 9029 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3677 [2, 3, 2] (.raise 9008 9011 [2, 3, 2] (.tooSmall)) (.prime 3691 [2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (.raise 8984 8999 [2, 3, 2, 11, 2, 89, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3697 [2, 3, 2, 5, 2] (.raise 8902 8923 [2, 29, 2, 5, 2, 3, 2, 59, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 3701 [2, 3, 2] (.raise 8867 8867 [] (.prime 8887 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 83, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3709 [2, 7, 2, 3, 2, 11, 2] (.raise 8844 8849 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 3719 [2, 3, 2, 47, 2, 5, 2, 3, 2] (.raise 8799 8803 [3, 2, 13, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked133
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked135 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 3433 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],3571)]) ?_ (tree := (.prime 3449 [2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 10873 10883 [83, 2, 3, 2, 73, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 3457 [2, 7, 2, 3, 2, 5, 2] (.raise 10716 10723 [2, 7, 2, 3, 2, 71, 2] (.tooSmall)) (.prime 3461 [2, 3, 2] (.raise 10639 10639 [] (.prime 10651 [2, 3, 2, 29, 2, 5, 2, 3, 2, 23, 2] (.above) (.tooSmall))) (.prime 3463 [2] (.raise 10602 10607 [2, 23, 2, 3, 2] (.tooSmall)) (.prime 3467 [2, 3, 2] (.raise 10583 10589 [19, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3469 [2] (.raise 10546 10559 [2, 53, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3491 [2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 10527 10529 [3, 2] (.tooSmall)) (.prime 3499 [2, 7, 2, 3, 2, 13, 2] (.raise 10330 10331 [2] (.tooSmall)) (.prime 3511 [2, 3, 2, 31, 2, 5, 2, 3, 2, 11, 2] (.raise 10260 10267 [2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3517 [2, 3, 2, 5, 2] (.raise 10158 10159 [2] (.tooSmall)) (.prime 3527 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 10108 10111 [2, 11, 2] (.tooSmall)) (.prime 3529 [2] (.raise 10027 10037 [37, 2, 3, 2, 7, 2, 79, 2, 3, 2] (.tooSmall)) (.prime 3533 [2, 3, 2] (.raise 10011 10037 [3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 79, 2, 3, 2] (.tooSmall)) (.prime 3539 [2, 5, 2, 3, 2] (.raise 9978 10007 [2, 17, 2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 97, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3541 [2] (.raise 9931 9931 [] (.prime 9941 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.above) (.tooSmall))) (.prime 3547 [2, 3, 2, 5, 2] (.raise 9915 9923 [3, 2, 47, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3557 [2, 3, 2, 53, 2, 11, 2, 3, 2] (.raise 9868 9871 [2, 71, 2] (.tooSmall)) (.prime 3559 [2] (.raise 9792 9803 [2, 7, 2, 3, 2, 97, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 3571 [2, 3, 2, 7, 2, 5, 2, 3, 2, 43, 2] (.raise 9777 9781 [3, 2, 7, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked134
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked136 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 3301 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],3433)]) ?_ (tree := (.prime 3307 [2, 3, 2, 5, 2] (.raise 12451 12451 [] (.prime 12457 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3313 [2, 3, 2, 7, 2] (.raise 12366 12373 [2, 83, 2, 3, 2, 89, 2] (.tooSmall)) (.prime 3319 [2, 3, 2, 31, 2] (.raise 12283 12289 [71, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 3323 [2, 3, 2] (.raise 12201 12203 [3, 2] (.tooSmall)) (.prime 3329 [2, 5, 2, 3, 2] (.raise 12147 12149 [3, 2] (.tooSmall)) (.prime 3331 [2] (.raise 12068 12071 [2, 3, 2] (.tooSmall)) (.prime 3343 [2, 3, 2, 5, 2, 47, 2, 3, 2, 13, 2] (.raise 12041 12041 [] (.prime 12043 [2] (.above) (.tooSmall))) (.prime 3347 [2, 3, 2] (.raise 11887 11887 [] (.prime 11897 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 3359 [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 11837 11839 [7, 2] (.tooSmall)) (.prime 3361 [2] (.raise 11689 11689 [] (.prime 11699 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 3371 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 11665 11677 [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3373 [2] (.raise 11546 11549 [2, 3, 2] (.tooSmall)) (.prime 3389 [2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.raise 11523 11527 [3, 2, 5, 2] (.tooSmall)) (.prime 3391 [2] (.raise 11340 11351 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3407 [2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 41, 2, 3, 2] (.raise 11317 11317 [] (.prime 11321 [2, 3, 2] (.above) (.tooSmall))) (.prime 3413 [2, 7, 2, 3, 2] (.raise 11143 11149 [11, 2, 3, 2, 71, 2] (.tooSmall)) (.prime 3433 [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 47, 2] (.raise 11079 11083 [3, 2, 7, 2] (.tooSmall)) (.assume 0))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked135
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked137 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 3121 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],3301)]) ?_ (tree := (.prime 3137 [2, 3, 2, 5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.raise 15913 15913 [] (.prime 15919 [2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 3163 [2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.raise 15510 15511 [2] (.tooSmall)) (.prime 3167 [2, 3, 2] (.raise 14904 14923 [2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 43, 2] (.tooSmall)) (.prime 3169 [2] (.raise 14816 14821 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 3181 [2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2] (.raise 14772 14779 [2, 11, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3187 [2, 3, 2, 5, 2] (.raise 14517 14519 [3, 2] (.tooSmall)) (.prime 3191 [2, 3, 2] (.raise 14393 14401 [37, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3203 [2, 31, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.raise 14312 14321 [2, 3, 2, 5, 2, 103, 2, 3, 2] (.tooSmall)) (.prime 3209 [2, 5, 2, 3, 2] (.raise 14075 14081 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3217 [2, 13, 2, 3, 2, 5, 2] (.raise 13961 13963 [23, 2] (.tooSmall)) (.prime 3221 [2, 3, 2] (.raise 13811 13829 [7, 2, 19, 2, 3, 2, 41, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3229 [2, 11, 2, 3, 2, 7, 2] (.raise 13738 13751 [2, 11, 2, 7, 2, 3, 2, 5, 2, 59, 2, 3, 2] (.tooSmall)) (.prime 3251 [2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 13594 13597 [2, 5, 2] (.tooSmall)) (.prime 3253 [2] (.raise 13218 13219 [2] (.tooSmall)) (.prime 3257 [2, 3, 2] (.raise 13185 13187 [3, 2] (.tooSmall)) (.prime 3259 [2] (.raise 13119 13121 [3, 2] (.tooSmall)) (.prime 3271 [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 13087 13093 [23, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 3299 [2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.raise 12897 12899 [3, 2] (.tooSmall)) (.prime 3301 [2] (.raise 12479 12479 [] (.prime 12487 [2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked136
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked138 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 2969 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],3121)]) ?_ (tree := (.prime 2971 [2] (.raise 21537 21557 [3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2999 [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2] (.raise 21433 21433 [] (.prime 21467 [2, 3, 2, 13, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 89, 2, 19, 2, 3, 2, 5, 2, 43, 2, 3, 2, 11, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 3001 [2] (.raise 20080 20089 [2, 43, 2, 7, 2, 3, 2, 53, 2] (.tooSmall)) (.prime 3011 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.raise 19991 19991 [] (.prime 19993 [2] (.above) (.tooSmall))) (.prime 3019 [2, 23, 2, 3, 2, 7, 2] (.raise 19558 19559 [2] (.tooSmall)) (.prime 3023 [2, 3, 2] (.raise 19227 19231 [3, 2, 7, 2] (.tooSmall)) (.prime 3037 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 19066 19069 [2, 23, 2] (.tooSmall)) (.prime 3041 [2, 3, 2] (.raise 18527 18539 [97, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3049 [2, 17, 2, 3, 2, 11, 2] (.raise 18380 18397 [2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3061 [2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2] (.raise 18093 18097 [3, 2, 5, 2] (.tooSmall)) (.prime 3067 [2, 3, 2, 5, 2] (.raise 17681 17681 [] (.prime 17683 [2] (.above) (.tooSmall))) (.prime 3079 [2, 3, 2, 37, 2, 7, 2, 3, 2, 17, 2] (.raise 17483 17483 [] (.prime 17489 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 3083 [2, 3, 2] (.raise 17103 17107 [3, 2, 5, 2] (.tooSmall)) (.prime 3089 [2, 5, 2, 3, 2] (.raise 16981 16981 [] (.prime 16987 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3109 [2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] (.raise 16801 16811 [53, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3119 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 16233 16249 [3, 2, 5, 2, 13, 2, 3, 2, 109, 2, 37, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3121 [2] (.raise 15966 15971 [2, 7, 2, 3, 2] (.tooSmall)) (.assume 0))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked137
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked139 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 2803 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩, ⟨2963,2,false⟩],21859), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],2969)]) ?_ (tree := (.prime 2819 [2, 3, 2, 7, 2, 53, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.raise 37768 37781 [2, 179, 2, 107, 2, 3, 2, 5, 2, 37, 2, 3, 2] (.tooSmall)) (.prime 2833 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] (.raise 35084 35089 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 2837 [2, 3, 2] (.raise 33051 33053 [3, 2] (.tooSmall)) (.prime 2843 [2, 17, 2, 3, 2] (.raise 32516 32531 [2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 2851 [2, 5, 2, 3, 2, 7, 2] (.raise 31748 31751 [2, 3, 2] (.tooSmall)) (.prime 2857 [2, 3, 2, 5, 2] (.raise 30783 30803 [3, 2, 5, 2, 17, 2, 3, 2, 41, 2, 7, 2, 3, 2, 13, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 2861 [2, 3, 2] (.raise 30100 30103 [2, 31, 2] (.tooSmall)) (.prime 2879 [2, 7, 2, 3, 2, 47, 2, 19, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 29663 29663 [] (.prime 29669 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 2887 [2, 43, 2, 3, 2, 5, 2] (.raise 27856 27883 [2, 89, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 29, 2, 47, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 2897 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 27129 27143 [3, 2, 13, 2, 43, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2903 [2, 13, 2, 3, 2] (.raise 26276 26293 [2, 3, 2, 11, 2, 41, 2, 3, 2, 5, 2, 97, 2, 3, 2, 61, 2] (.tooSmall)) (.prime 2909 [2, 5, 2, 3, 2] (.raise 25793 25793 [] (.prime 25799 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 2917 [2, 41, 2, 3, 2, 5, 2] (.raise 25328 25339 [2, 3, 2, 73, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 2927 [2, 3, 2, 23, 2, 37, 2, 3, 2] (.raise 24737 24749 [29, 2, 11, 2, 3, 2, 109, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2939 [2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 24041 24043 [29, 2] (.tooSmall)) (.prime 2953 [2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 23260 23269 [2, 7, 2, 43, 2, 3, 2, 53, 2] (.tooSmall)) (.prime 2957 [2, 3, 2] (.raise 22419 22433 [3, 2, 7, 2, 17, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 2963 [2, 11, 2, 3, 2] (.raise 22191 22193 [3, 2] (.tooSmall)) (.prime 2969 [2, 5, 2, 3, 2] (.raise 21859 21859 [] (.assume 0)) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked123
    · exact checked138
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked140 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩] 2683 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],2803)]) ?_ (tree := (.prime 2687 [2, 3, 2] (.raise 95103 95107 [3, 2, 5, 2] (.tooSmall)) (.prime 2689 [2] (.raise 90334 90353 [2, 5, 2, 13, 2, 3, 2, 61, 2, 11, 2, 3, 2, 167, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2693 [2, 3, 2] (.raise 88130 88169 [2, 3, 2, 31, 2, 5, 2, 3, 2, 53, 2, 19, 2, 3, 2, 5, 2, 181, 2, 3, 2, 7, 2, 13, 2, 3, 2, 199, 2, 23, 2, 3, 2, 131, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2699 [2, 5, 2, 3, 2] (.raise 84037 84047 [19, 2, 3, 2, 31, 2, 229, 2, 3, 2] (.tooSmall)) (.prime 2707 [2, 37, 2, 3, 2, 5, 2] (.raise 78584 78593 [2, 3, 2, 89, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2711 [2, 3, 2] (.raise 72355 72367 [5, 2, 3, 2, 7, 2, 269, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2713 [2] (.raise 69609 69623 [3, 2, 151, 2, 67, 2, 3, 2, 43, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 2719 [2, 3, 2, 11, 2] (.raise 68316 68329 [2, 53, 2, 3, 2, 11, 2, 17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 2729 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 64718 64747 [2, 3, 2, 61, 2, 59, 2, 3, 2, 13, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 41, 2, 101, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2731 [2] (.raise 59525 59539 [5, 2, 13, 2, 3, 2, 59, 2, 37, 2, 3, 2, 29, 2] (.tooSmall)) (.prime 2741 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 58588 58601 [2, 41, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2749 [2, 13, 2, 3, 2, 41, 2] (.raise 54334 54347 [2, 5, 2, 67, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 2753 [2, 3, 2] (.raise 51370 51383 [2, 47, 2, 7, 2, 3, 2, 83, 2, 191, 2, 3, 2] (.tooSmall)) (.prime 2767 [2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2] (.raise 50011 50021 [13, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 2777 [2, 3, 2, 17, 2, 47, 2, 3, 2] (.raise 45800 45817 [2, 3, 2, 163, 2, 5, 2, 3, 2, 19, 2, 61, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2789 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 43223 43223 [] (.prime 43237 [2, 5, 2, 3, 2, 139, 2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 2791 [2] (.raise 40509 40519 [3, 2, 17, 2, 11, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 2797 [2, 3, 2, 5, 2] (.raise 40092 40093 [2] (.tooSmall)) (.prime 2801 [2, 3, 2] (.raise 38893 38903 [19, 2, 3, 2, 97, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2803 [2] (.raise 38135 38149 [5, 2, 11, 2, 3, 2, 43, 2, 7, 2, 3, 2, 37, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked139
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked141 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨2647,2,false⟩] 347993 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 348001 [2, 5, 2, 3, 2, 43, 2] (.exp 3 (.tooSmall) (.above)) (.prime 348011 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 348017 [2, 23, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 348031 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked142 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨2707,2,false⟩] 2711 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 88885 88897 [5, 2, 3, 2, 103, 2, 11, 2, 3, 2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked143 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨3001,2,false⟩] 3011 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 21073 21089 [13, 2, 3, 2, 7, 2, 107, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked144 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨3181,2,false⟩] 3187 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 15079 15083 [17, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked145 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨3929,2,false⟩] 3931 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 7925 7927 [5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked146 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨4093,2,false⟩] 4099 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 7332 7333 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked147 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨4787,2,false⟩] 4789 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 5820 5821 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked148 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 5101 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 5107 [2, 3, 2, 5, 2] (.raise 5415 5417 [3, 2] (.tooSmall)) (.prime 5113 [2, 3, 2, 19, 2] (.raise 5408 5413 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 5119 [2, 3, 2, 7, 2] (.raise 5402 5407 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 5147 [2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.raise 5395 5399 [5, 2, 3, 2] (.tooSmall)) (.prime 5153 [2, 19, 2, 3, 2] (.raise 5364 5381 [2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 5167 [2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2] (.raise 5358 5381 [2, 23, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 5171 [2, 3, 2] (.raise 5343 5347 [3, 2, 5, 2] (.tooSmall)) (.prime 5179 [2, 7, 2, 3, 2, 31, 2] (.raise 5338 5347 [2, 19, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 5189 [2, 3, 2, 71, 2, 5, 2, 3, 2] (.raise 5330 5333 [2, 3, 2] (.tooSmall)) (.prime 5197 [2, 29, 2, 3, 2, 5, 2] (.raise 5319 5323 [3, 2, 17, 2] (.tooSmall)) (.prime 5209 [2, 3, 2, 7, 2, 11, 2, 3, 2, 41, 2] (.raise 5311 5323 [47, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 5227 [2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2] (.raise 5298 5303 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 5231 [2, 3, 2] (.raise 5280 5281 [2] (.tooSmall)) (.prime 5233 [2] (.raise 5276 5279 [2, 3, 2] (.tooSmall)) (.prime 5237 [2, 3, 2] (.raise 5274 5279 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 5261 [2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 5270 5273 [2, 3, 2] (.tooSmall)) (.tooSmall)))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked149 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 4957 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],5101)]) ?_ (tree := (.prime 4967 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 5587 5591 [37, 2, 3, 2] (.tooSmall)) (.prime 4969 [2] (.raise 5575 5581 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4973 [2, 3, 2] (.raise 5572 5573 [2] (.tooSmall)) (.prime 4987 [2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2] (.raise 5567 5569 [19, 2] (.tooSmall)) (.prime 4993 [2, 3, 2, 7, 2] (.raise 5550 5557 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4999 [2, 3, 2, 19, 2] (.raise 5542 5557 [2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 5003 [2, 3, 2] (.raise 5535 5557 [3, 2, 7, 2, 29, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 5009 [2, 5, 2, 3, 2] (.raise 5530 5531 [2] (.tooSmall)) (.prime 5011 [2] (.raise 5523 5527 [3, 2, 5, 2] (.tooSmall)) (.prime 5021 [2, 3, 2, 5, 2, 29, 2, 3, 2] (.raise 5520 5521 [2] (.tooSmall)) (.prime 5023 [2] (.raise 5508 5519 [2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 5039 [2, 3, 2, 11, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 5506 5507 [2] (.tooSmall)) (.prime 5051 [2, 71, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 5487 5501 [3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 5059 [2, 31, 2, 3, 2, 13, 2] (.raise 5473 5477 [13, 2, 3, 2] (.tooSmall)) (.prime 5077 [2, 3, 2, 61, 2, 5, 2, 3, 2, 37, 2, 11, 2, 3, 2, 5, 2] (.raise 5463 5471 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 5081 [2, 3, 2] (.raise 5442 5443 [2] (.tooSmall)) (.prime 5087 [2, 13, 2, 3, 2] (.raise 5438 5441 [2, 3, 2] (.tooSmall)) (.prime 5099 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 5431 5431 [] (.prime 5437 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 5101 [2] (.raise 5417 5417 [] (.prime 5419 [2] (.above) (.tooSmall))) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked148
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked150 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 4789 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],4957)]) ?_ (tree := (.prime 4793 [2, 3, 2] (.raise 5817 5821 [3, 2, 11, 2] (.tooSmall)) (.prime 4799 [2, 5, 2, 3, 2] (.raise 5812 5813 [2] (.tooSmall)) (.prime 4801 [2] (.raise 5803 5807 [7, 2, 3, 2] (.tooSmall)) (.prime 4813 [2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2] (.raise 5800 5801 [2] (.tooSmall)) (.prime 4817 [2, 3, 2] (.raise 5782 5783 [2] (.tooSmall)) (.prime 4831 [2, 61, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 5777 5779 [53, 2] (.tooSmall)) (.prime 4861 [2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.raise 5757 5779 [3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 29, 2, 23, 2, 3, 2, 53, 2] (.tooSmall)) (.prime 4871 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.raise 5715 5717 [3, 2] (.tooSmall)) (.prime 4877 [2, 11, 2, 3, 2] (.raise 5701 5701 [] (.prime 5711 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 4889 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.raise 5693 5693 [] (.prime 5701 [2, 5, 2, 3, 2, 41, 2] (.above) (.tooSmall))) (.prime 4903 [2, 67, 2, 3, 2, 5, 2, 59, 2, 3, 2, 13, 2] (.raise 5676 5683 [2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4909 [2, 3, 2, 7, 2] (.raise 5658 5659 [2] (.tooSmall)) (.prime 4919 [2, 3, 2, 17, 2, 5, 2, 3, 2] (.raise 5650 5651 [2] (.tooSmall)) (.prime 4931 [2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 5636 5639 [2, 3, 2] (.tooSmall)) (.prime 4933 [2] (.raise 5621 5623 [7, 2] (.tooSmall)) (.prime 4937 [2, 3, 2] (.raise 5618 5623 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 4943 [2, 11, 2, 3, 2] (.raise 5613 5623 [3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4951 [2, 5, 2, 3, 2, 7, 2] (.raise 5605 5623 [5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4957 [2, 3, 2, 5, 2] (.raise 5595 5623 [3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked149
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked151 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 4603 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨4787,2,false⟩],4789), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],4789)]) ?_ (tree := (.prime 4621 [2, 3, 2, 17, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2] (.raise 6118 6121 [2, 29, 2] (.tooSmall)) (.prime 4637 [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 41, 2, 3, 2] (.raise 6086 6089 [2, 3, 2] (.tooSmall)) (.prime 4639 [2] (.raise 6059 6067 [73, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4643 [2, 3, 2] (.raise 6055 6067 [5, 2, 3, 2, 73, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4649 [2, 5, 2, 3, 2] (.raise 6049 6053 [23, 2, 3, 2] (.tooSmall)) (.prime 4651 [2] (.raise 6038 6043 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 4657 [2, 3, 2, 5, 2] (.raise 6035 6037 [5, 2] (.tooSmall)) (.prime 4663 [2, 3, 2, 59, 2] (.raise 6025 6029 [5, 2, 3, 2] (.tooSmall)) (.prime 4673 [2, 3, 2, 13, 2, 7, 2, 3, 2] (.raise 6015 6029 [3, 2, 11, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4679 [2, 5, 2, 3, 2] (.raise 5998 6007 [2, 7, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4691 [2, 31, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.raise 5988 6007 [2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4703 [2, 13, 2, 3, 2, 7, 2, 37, 2, 3, 2] (.raise 5969 5981 [47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.tooSmall)) (.prime 4721 [2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 53, 2, 3, 2] (.raise 5950 5953 [2, 11, 2] (.tooSmall)) (.prime 4723 [2] (.raise 5921 5923 [31, 2] (.tooSmall)) (.prime 4729 [2, 3, 2, 29, 2] (.raise 5918 5923 [2, 3, 2, 31, 2] (.tooSmall)) (.prime 4733 [2, 3, 2] (.raise 5908 5923 [2, 19, 2, 23, 2, 3, 2, 5, 2, 61, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 4751 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 47, 2, 3, 2] (.raise 5902 5903 [2] (.tooSmall)) (.prime 4759 [2, 7, 2, 3, 2, 67, 2] (.raise 5875 5879 [5, 2, 3, 2] (.tooSmall)) (.prime 4783 [2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.raise 5862 5867 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 4787 [2, 3, 2] (.raise 5826 5827 [2] (.tooSmall)) (.prime 4789 [2] (.assume 0) (.assume 1))))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked147
    · exact checked150
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked152 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 4441 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],4603)]) ?_ (tree := (.prime 4447 [2, 3, 2, 5, 2] (.raise 6430 6449 [2, 59, 2, 7, 2, 3, 2, 41, 2, 47, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4451 [2, 3, 2] (.raise 6417 6421 [3, 2, 7, 2] (.tooSmall)) (.prime 4457 [2, 61, 2, 3, 2] (.raise 6409 6421 [13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4463 [2, 7, 2, 3, 2] (.raise 6396 6397 [2] (.tooSmall)) (.prime 4481 [2, 5, 2, 3, 2, 41, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 6384 6389 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 4483 [2] (.raise 6348 6353 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 4493 [2, 3, 2, 7, 2, 67, 2, 3, 2] (.raise 6344 6353 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4507 [2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (.raise 6324 6329 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 4513 [2, 3, 2, 13, 2] (.raise 6296 6299 [2, 3, 2] (.tooSmall)) (.prime 4517 [2, 3, 2] (.raise 6284 6287 [2, 3, 2] (.tooSmall)) (.prime 4519 [2] (.raise 6277 6277 [] (.prime 6287 [2, 3, 2, 11, 2, 61, 2, 3, 2] (.above) (.tooSmall))) (.prime 4523 [2, 3, 2] (.raise 6273 6277 [3, 2, 5, 2] (.tooSmall)) (.prime 4547 [2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 6265 6269 [5, 2, 3, 2] (.tooSmall)) (.prime 4549 [2] (.raise 6220 6221 [2] (.tooSmall)) (.prime 4561 [2, 3, 2, 29, 2, 5, 2, 3, 2, 47, 2] (.raise 6216 6217 [2] (.tooSmall)) (.prime 4567 [2, 3, 2, 5, 2] (.raise 6194 6197 [2, 3, 2] (.tooSmall)) (.prime 4583 [2, 3, 2, 7, 2, 17, 2, 3, 2, 23, 2, 19, 2, 3, 2] (.raise 6183 6197 [3, 2, 5, 2, 23, 2, 3, 2, 41, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 4591 [2, 5, 2, 3, 2, 13, 2] (.raise 6153 6163 [3, 2, 5, 2, 47, 2, 3, 2, 61, 2] (.tooSmall)) (.prime 4597 [2, 3, 2, 5, 2] (.raise 6139 6143 [7, 2, 3, 2] (.tooSmall)) (.prime 4603 [2, 3, 2, 43, 2] (.raise 6128 6131 [2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked151
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked153 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 4259 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],4441)]) ?_ (tree := (.prime 4261 [2] (.raise 6854 6857 [2, 3, 2] (.tooSmall)) (.prime 4271 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 6849 6857 [3, 2, 13, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4273 [2] (.raise 6823 6823 [] (.prime 6827 [2, 3, 2] (.above) (.tooSmall))) (.prime 4283 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 6818 6823 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 4289 [2, 5, 2, 3, 2] (.raise 6792 6793 [2] (.tooSmall)) (.prime 4297 [2, 7, 2, 3, 2, 5, 2] (.raise 6777 6779 [3, 2] (.tooSmall)) (.prime 4327 [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.raise 6757 6761 [29, 2, 3, 2] (.tooSmall)) (.prime 4337 [2, 3, 2, 61, 2, 7, 2, 3, 2] (.raise 6685 6689 [5, 2, 3, 2] (.tooSmall)) (.prime 4339 [2] (.raise 6661 6661 [] (.prime 6673 [2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 4349 [2, 3, 2, 43, 2, 5, 2, 3, 2] (.raise 6656 6659 [2, 3, 2] (.tooSmall)) (.prime 4357 [2, 19, 2, 3, 2, 5, 2] (.raise 6633 6637 [3, 2, 5, 2] (.tooSmall)) (.prime 4363 [2, 3, 2, 7, 2] (.raise 6614 6619 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 4373 [2, 3, 2, 11, 2, 17, 2, 3, 2] (.raise 6600 6607 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4391 [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.raise 6578 6581 [2, 3, 2] (.tooSmall)) (.prime 4397 [2, 23, 2, 3, 2] (.raise 6537 6547 [3, 2, 13, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4409 [2, 53, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 6524 6529 [2, 3, 2, 61, 2] (.tooSmall)) (.prime 4421 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 6498 6521 [2, 67, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4423 [2] (.raise 6472 6473 [2] (.tooSmall)) (.prime 4441 [2, 3, 2, 19, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2] (.raise 6468 6469 [2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked152
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked154 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 4099 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],4259)]) ?_ (tree := (.prime 4111 [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.raise 7313 7321 [71, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4127 [2, 3, 2, 5, 2, 23, 2, 3, 2, 13, 2, 7, 2, 3, 2] (.raise 7275 7283 [3, 2, 19, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 4129 [2] (.raise 7226 7229 [2, 3, 2] (.tooSmall)) (.prime 4133 [2, 3, 2] (.raise 7220 7229 [2, 3, 2, 31, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4139 [2, 5, 2, 3, 2] (.raise 7207 7207 [] (.prime 7211 [2, 3, 2] (.above) (.tooSmall))) (.prime 4153 [2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2] (.raise 7189 7193 [7, 2, 3, 2] (.tooSmall)) (.prime 4157 [2, 3, 2] (.raise 7147 7151 [7, 2, 3, 2] (.tooSmall)) (.prime 4159 [2] (.raise 7135 7151 [5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4177 [2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2] (.raise 7130 7151 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 4201 [2, 3, 2, 37, 2, 47, 2, 3, 2, 53, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.raise 7077 7079 [3, 2] (.tooSmall)) (.prime 4211 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 7009 7013 [43, 2, 3, 2] (.tooSmall)) (.prime 4217 [2, 11, 2, 3, 2] (.raise 6982 6983 [2] (.tooSmall)) (.prime 4219 [2] (.raise 6965 6967 [5, 2] (.tooSmall)) (.prime 4229 [2, 3, 2, 41, 2, 5, 2, 3, 2] (.raise 6960 6961 [2] (.tooSmall)) (.prime 4231 [2] (.raise 6933 6947 [3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2] (.tooSmall)) (.prime 4241 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 6927 6947 [3, 2, 13, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2] (.tooSmall)) (.prime 4243 [2] (.raise 6901 6907 [67, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4253 [2, 3, 2, 31, 2, 7, 2, 3, 2] (.raise 6896 6899 [2, 3, 2] (.tooSmall)) (.prime 4259 [2, 5, 2, 3, 2] (.raise 6869 6869 [] (.prime 6871 [2] (.above) (.tooSmall))) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked153
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked155 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3931 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨4093,2,false⟩],4099), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],4099)]) ?_ (tree := (.prime 3943 [2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2] (.raise 7917 7919 [3, 2] (.tooSmall)) (.prime 3947 [2, 3, 2] (.raise 7869 7873 [3, 2, 17, 2] (.tooSmall)) (.prime 3967 [2, 11, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 17, 2, 3, 2, 5, 2] (.raise 7853 7853 [] (.prime 7867 [2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 3989 [2, 3, 2, 11, 2, 29, 2, 3, 2, 41, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 7775 7789 [5, 2, 7, 2, 3, 2, 31, 2, 43, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 4001 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 7692 7699 [2, 7, 2, 3, 2, 43, 2] (.tooSmall)) (.prime 4003 [2] (.raise 7647 7649 [3, 2] (.tooSmall)) (.prime 4007 [2, 3, 2] (.raise 7640 7643 [2, 3, 2] (.tooSmall)) (.prime 4013 [2, 19, 2, 3, 2] (.raise 7626 7639 [2, 29, 2, 3, 2, 13, 2, 17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 4019 [2, 5, 2, 3, 2] (.raise 7604 7607 [2, 3, 2] (.tooSmall)) (.prime 4021 [2] (.raise 7583 7583 [] (.prime 7589 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 4027 [2, 3, 2, 5, 2] (.raise 7575 7577 [3, 2] (.tooSmall)) (.prime 4049 [2, 3, 2, 29, 2, 37, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 7554 7559 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 4051 [2] (.raise 7478 7481 [2, 3, 2] (.tooSmall)) (.prime 4057 [2, 3, 2, 5, 2] (.raise 7471 7477 [31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 4073 [2, 3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 7451 7451 [] (.prime 7457 [2, 29, 2, 3, 2] (.above) (.tooSmall))) (.prime 4079 [2, 5, 2, 3, 2] (.raise 7397 7411 [13, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 4091 [2, 7, 2, 3, 2, 5, 2, 61, 2, 3, 2] (.raise 7378 7393 [2, 47, 2, 11, 2, 3, 2, 5, 2, 83, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 4093 [2] (.raise 7339 7349 [41, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 4099 [2, 3, 2, 17, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked146
    · exact checked154
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked156 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3793 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨3929,2,false⟩],3931), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3931)]) ?_ (tree := (.prime 3797 [2, 3, 2] (.raise 8543 8543 [] (.prime 8563 [2, 5, 2, 3, 2, 83, 2, 17, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 3803 [2, 29, 2, 3, 2] (.raise 8523 8527 [3, 2, 5, 2] (.tooSmall)) (.prime 3821 [2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 8493 8501 [3, 2, 5, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 3823 [2] (.raise 8404 8419 [2, 5, 2, 7, 2, 3, 2, 13, 2, 47, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 3833 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.raise 8395 8419 [5, 2, 3, 2, 37, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 47, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 3847 [2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2] (.raise 8347 8353 [17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3851 [2, 3, 2] (.raise 8281 8287 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3853 [2] (.raise 8263 8263 [] (.prime 8269 [2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 3863 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 8254 8263 [2, 5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 3877 [2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2] (.raise 8208 8209 [2] (.tooSmall)) (.prime 3881 [2, 3, 2] (.raise 8146 8147 [2] (.tooSmall)) (.prime 3889 [2, 11, 2, 3, 2, 13, 2] (.raise 8128 8147 [2, 11, 2, 47, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 3907 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.raise 8093 8093 [] (.prime 8101 [2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 3911 [2, 3, 2] (.raise 8016 8017 [2] (.tooSmall)) (.prime 3917 [2, 7, 2, 3, 2] (.raise 7999 8009 [19, 2, 3, 2, 53, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3919 [2] (.raise 7974 7993 [2, 5, 2, 3, 2, 79, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2] (.tooSmall)) (.prime 3923 [2, 3, 2] (.raise 7966 7993 [2, 31, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 79, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2] (.tooSmall)) (.prime 3929 [2, 5, 2, 3, 2] (.raise 7950 7951 [2] (.tooSmall)) (.prime 3931 [2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked145
    · exact checked155
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked157 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3623 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3793)]) ?_ (tree := (.prime 3631 [2, 5, 2, 3, 2, 19, 2] (.raise 9553 9587 [41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3637 [2, 3, 2, 5, 2] (.raise 9498 9511 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 37, 2] (.tooSmall)) (.prime 3643 [2, 3, 2, 11, 2] (.raise 9457 9461 [7, 2, 3, 2] (.tooSmall)) (.prime 3659 [2, 3, 2, 7, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 9417 9419 [3, 2] (.tooSmall)) (.prime 3671 [2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 9311 9311 [] (.prime 9319 [2, 67, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 3673 [2] (.raise 9235 9239 [5, 2, 3, 2] (.tooSmall)) (.prime 3677 [2, 3, 2] (.raise 9222 9227 [2, 23, 2, 3, 2] (.tooSmall)) (.prime 3691 [2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (.raise 9197 9199 [17, 2] (.tooSmall)) (.prime 3697 [2, 3, 2, 5, 2] (.raise 9110 9127 [2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3701 [2, 3, 2] (.raise 9074 9091 [2, 3, 2, 29, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 61, 2] (.tooSmall)) (.prime 3709 [2, 7, 2, 3, 2, 11, 2] (.raise 9050 9059 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3719 [2, 3, 2, 47, 2, 5, 2, 3, 2] (.raise 9002 9007 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 3727 [2, 61, 2, 3, 2, 5, 2] (.raise 8944 8951 [2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 3733 [2, 3, 2, 7, 2] (.raise 8898 8923 [2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 59, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 3739 [2, 3, 2, 37, 2] (.raise 8864 8867 [2, 3, 2] (.tooSmall)) (.prime 3761 [2, 3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 8830 8831 [2] (.tooSmall)) (.prime 3767 [2, 53, 2, 3, 2] (.raise 8710 8713 [2, 31, 2] (.tooSmall)) (.prime 3769 [2] (.raise 8678 8681 [2, 3, 2] (.tooSmall)) (.prime 3779 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 8667 8669 [3, 2] (.tooSmall)) (.prime 3793 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2] (.raise 8615 8623 [5, 2, 7, 2, 3, 2, 37, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked156
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked158 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3469 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3623)]) ?_ (tree := (.prime 3491 [2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 10820 10831 [2, 3, 2, 79, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3499 [2, 7, 2, 3, 2, 13, 2] (.raise 10611 10613 [3, 2] (.tooSmall)) (.prime 3511 [2, 3, 2, 31, 2, 5, 2, 3, 2, 11, 2] (.raise 10538 10559 [2, 3, 2, 83, 2, 13, 2, 3, 2, 53, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3517 [2, 3, 2, 5, 2] (.raise 10431 10433 [3, 2] (.tooSmall)) (.prime 3527 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 10378 10391 [2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 3529 [2] (.raise 10292 10301 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3533 [2, 3, 2] (.raise 10275 10289 [3, 2, 43, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3539 [2, 5, 2, 3, 2] (.raise 10241 10243 [7, 2] (.tooSmall)) (.prime 3541 [2] (.raise 10191 10193 [3, 2] (.tooSmall)) (.prime 3547 [2, 3, 2, 5, 2] (.raise 10174 10177 [2, 5, 2] (.tooSmall)) (.prime 3557 [2, 3, 2, 53, 2, 11, 2, 3, 2] (.raise 10125 10133 [3, 2, 13, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3559 [2] (.raise 10045 10061 [5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 89, 2, 3, 2] (.tooSmall)) (.prime 3571 [2, 3, 2, 7, 2, 5, 2, 3, 2, 43, 2] (.raise 10029 10037 [3, 2, 7, 2, 79, 2, 3, 2] (.tooSmall)) (.prime 3581 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 9935 9941 [5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 3583 [2] (.raise 9858 9859 [2] (.tooSmall)) (.prime 3593 [2, 3, 2, 17, 2, 37, 2, 3, 2] (.raise 9843 9851 [3, 2, 5, 2, 43, 2, 3, 2] (.tooSmall)) (.prime 3607 [2, 5, 2, 3, 2, 59, 2, 13, 2, 3, 2, 5, 2] (.raise 9768 9769 [2] (.tooSmall)) (.prime 3613 [2, 3, 2, 23, 2] (.raise 9666 9677 [2, 7, 2, 3, 2, 19, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 3617 [2, 3, 2] (.raise 9623 9623 [] (.prime 9629 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 3623 [2, 7, 2, 3, 2] (.raise 9595 9601 [5, 2, 3, 2, 29, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked157
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked159 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3323 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3469)]) ?_ (tree := (.prime 3329 [2, 5, 2, 3, 2] (.raise 12539 12539 [] (.prime 12541 [2] (.above) (.tooSmall))) (.prime 3331 [2] (.raise 12454 12457 [2, 5, 2] (.tooSmall)) (.prime 3343 [2, 3, 2, 5, 2, 47, 2, 3, 2, 13, 2] (.raise 12426 12433 [2, 17, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 3347 [2, 3, 2] (.raise 12262 12263 [2] (.tooSmall)) (.prime 3359 [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 12208 12211 [2, 29, 2] (.tooSmall)) (.prime 3361 [2] (.raise 12051 12071 [3, 2, 17, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 3371 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 12025 12037 [5, 2, 3, 2, 23, 2, 53, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3373 [2] (.raise 11899 11903 [73, 2, 3, 2] (.tooSmall)) (.prime 3389 [2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.raise 11874 11887 [2, 5, 2, 3, 2, 7, 2, 109, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3391 [2] (.raise 11680 11681 [2] (.tooSmall)) (.prime 3407 [2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 41, 2, 3, 2] (.raise 11656 11657 [2] (.tooSmall)) (.prime 3413 [2, 7, 2, 3, 2] (.raise 11471 11471 [] (.prime 11483 [2, 7, 2, 3, 2, 23, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 3433 [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 47, 2] (.raise 11404 11411 [2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 3449 [2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 11186 11197 [2, 3, 2, 67, 2, 19, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 3457 [2, 7, 2, 3, 2, 5, 2] (.raise 11019 11027 [3, 2, 103, 2, 73, 2, 3, 2] (.tooSmall)) (.prime 3461 [2, 3, 2] (.raise 10938 10939 [2] (.tooSmall)) (.prime 3463 [2] (.raise 10898 10903 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 3467 [2, 3, 2] (.raise 10879 10883 [11, 2, 3, 2] (.tooSmall)) (.prime 3469 [2] (.raise 10839 10847 [3, 2, 37, 2, 7, 2, 3, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked158
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked160 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3187 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3323)]) ?_ (tree := (.prime 3191 [2, 3, 2] (.raise 14946 14947 [2] (.tooSmall)) (.prime 3203 [2, 31, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.raise 14859 14867 [3, 2, 7, 2, 89, 2, 3, 2] (.tooSmall)) (.prime 3209 [2, 5, 2, 3, 2] (.raise 14604 14621 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 47, 2, 3, 2] (.tooSmall)) (.prime 3217 [2, 13, 2, 3, 2, 5, 2] (.raise 14480 14489 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3221 [2, 3, 2] (.raise 14320 14321 [2] (.tooSmall)) (.prime 3229 [2, 11, 2, 3, 2, 7, 2] (.raise 14241 14243 [3, 2] (.tooSmall)) (.prime 3251 [2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 14086 14087 [2] (.prime 14107 [2, 73, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 59, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 3253 [2] (.raise 13682 13687 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 3257 [2, 3, 2] (.raise 13647 13649 [3, 2] (.tooSmall)) (.prime 3259 [2] (.raise 13577 13577 [] (.prime 13591 [2, 37, 2, 3, 2, 17, 2, 5, 2, 3, 2, 107, 2] (.above) (.tooSmall))) (.prime 3271 [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 13542 13553 [2, 29, 2, 3, 2, 19, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 3299 [2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.raise 13339 13339 [] (.prime 13367 [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 3301 [2] (.raise 12893 12893 [] (.prime 12899 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 3307 [2, 3, 2, 5, 2] (.raise 12862 12889 [2, 19, 2, 5, 2, 3, 2, 17, 2, 61, 2, 3, 2, 5, 2, 79, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 3313 [2, 3, 2, 7, 2] (.raise 12772 12781 [2, 53, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 3319 [2, 3, 2, 31, 2] (.raise 12683 12689 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3323 [2, 3, 2] (.raise 12596 12601 [2, 3, 2, 43, 2] (.tooSmall)) (.assume 0))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked159
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked161 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 3011 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨3181,2,false⟩],3187), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3187)]) ?_ (tree := (.prime 3019 [2, 23, 2, 3, 2, 7, 2] (.raise 20593 20593 [] (.prime 20599 [2, 3, 2, 43, 2] (.above) (.tooSmall))) (.prime 3023 [2, 3, 2] (.raise 20226 20231 [2, 113, 2, 3, 2] (.tooSmall)) (.prime 3037 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 20048 20051 [2, 3, 2] (.tooSmall)) (.prime 3041 [2, 3, 2] (.raise 19453 19457 [7, 2, 3, 2] (.tooSmall)) (.prime 3049 [2, 17, 2, 3, 2, 11, 2] (.raise 19291 19301 [101, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 3061 [2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2] (.raise 18975 18979 [3, 2, 7, 2] (.tooSmall)) (.prime 3067 [2, 3, 2, 5, 2] (.raise 18523 18523 [] (.prime 18539 [2, 3, 2, 97, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 3079 [2, 3, 2, 37, 2, 7, 2, 3, 2, 17, 2] (.raise 18306 18307 [2] (.tooSmall)) (.prime 3083 [2, 3, 2] (.raise 17890 17891 [2] (.tooSmall)) (.prime 3089 [2, 5, 2, 3, 2] (.raise 17756 17761 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 3109 [2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] (.raise 17559 17569 [3, 2, 17, 2, 7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 3119 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 16940 16943 [2, 3, 2] (.tooSmall)) (.prime 3121 [2] (.raise 16649 16649 [] (.prime 16651 [2] (.above) (.tooSmall))) (.prime 3137 [2, 3, 2, 5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.raise 16592 16603 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 3163 [2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.raise 16154 16183 [2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 3167 [2, 3, 2] (.raise 15498 15511 [2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 3169 [2] (.raise 15402 15413 [2, 73, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 3181 [2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2] (.raise 15355 15359 [5, 2, 3, 2] (.tooSmall)) (.prime 3187 [2, 3, 2, 5, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked144
    · exact checked160
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked162 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 2843 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨3001,2,false⟩],3011), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],3011)]) ?_ (tree := (.prime 2851 [2, 5, 2, 3, 2, 7, 2] (.raise 34568 34583 [2, 3, 2, 181, 2, 7, 2, 3, 2, 71, 2, 151, 2, 3, 2] (.tooSmall)) (.prime 2857 [2, 3, 2, 5, 2] (.raise 33427 33427 [] (.prime 33457 [2, 3, 2, 101, 2, 67, 2, 3, 2, 29, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 2861 [2, 3, 2] (.raise 32624 32633 [2, 3, 2, 7, 2, 67, 2, 3, 2] (.tooSmall)) (.prime 2879 [2, 7, 2, 3, 2, 47, 2, 19, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 32111 32117 [163, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 2887 [2, 43, 2, 3, 2, 5, 2] (.raise 30005 30011 [5, 2, 37, 2, 3, 2] (.tooSmall)) (.prime 2897 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 29162 29167 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 2903 [2, 13, 2, 3, 2] (.raise 28179 28181 [3, 2] (.tooSmall)) (.prime 2909 [2, 5, 2, 3, 2] (.raise 27624 27631 [2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 2917 [2, 41, 2, 3, 2, 5, 2] (.raise 27092 27103 [2, 3, 2, 5, 2, 7, 2, 3, 2, 41, 2] (.tooSmall)) (.prime 2927 [2, 3, 2, 23, 2, 37, 2, 3, 2] (.raise 26417 26417 [] (.prime 26423 [2, 29, 2, 3, 2] (.above) (.tooSmall))) (.prime 2939 [2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 25624 25633 [2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 2953 [2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 24739 24749 [11, 2, 3, 2, 109, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2957 [2, 3, 2] (.raise 23789 23789 [] (.prime 23801 [2, 37, 2, 3, 2, 5, 2, 53, 2, 3, 2] (.above) (.tooSmall))) (.prime 2963 [2, 11, 2, 3, 2] (.raise 23533 23537 [101, 2, 3, 2] (.tooSmall)) (.prime 2969 [2, 5, 2, 3, 2] (.raise 23160 23167 [2, 19, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2971 [2] (.raise 22799 22807 [7, 2, 151, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2999 [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2] (.raise 22682 22691 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 3001 [2] (.raise 21172 21179 [2, 31, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 3011 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked143
    · exact checked161
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked163 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 2711 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],2843)]) ?_ (tree := (.prime 2713 [2] (.raise 84776 84787 [2, 3, 2, 17, 2, 149, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2719 [2, 3, 2, 11, 2] (.raise 82865 82883 [5, 2, 173, 2, 3, 2, 79, 2, 7, 2, 3, 2, 179, 2, 67, 2, 3, 2] (.tooSmall)) (.prime 2729 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 77631 77641 [3, 2, 29, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 2731 [2] (.raise 70276 70289 [2, 31, 2, 11, 2, 3, 2, 67, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2741 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 68974 68993 [2, 5, 2, 23, 2, 3, 2, 11, 2, 101, 2, 3, 2, 149, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 2749 [2, 13, 2, 3, 2, 41, 2] (.raise 63153 63179 [3, 2, 5, 2, 137, 2, 3, 2, 7, 2, 83, 2, 3, 2, 13, 2, 181, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2753 [2, 3, 2] (.raise 59183 59183 [] (.prime 59197 [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 2767 [2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2] (.raise 57388 57389 [2] (.prime 57397 [2, 29, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 2777 [2, 3, 2, 17, 2, 47, 2, 3, 2] (.raise 51911 51913 [23, 2] (.tooSmall)) (.prime 2789 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 48625 48647 [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 127, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2791 [2] (.raise 45217 45233 [103, 2, 3, 2, 11, 2, 41, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 2797 [2, 3, 2, 5, 2] (.raise 44697 44699 [3, 2] (.tooSmall)) (.prime 2801 [2, 3, 2] (.raise 43212 43223 [2, 79, 2, 3, 2, 23, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 2803 [2] (.raise 42279 42281 [3, 2] (.tooSmall)) (.prime 2819 [2, 3, 2, 7, 2, 53, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.raise 41828 41843 [2, 3, 2, 59, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2833 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] (.raise 38561 38561 [] (.prime 38567 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 2837 [2, 3, 2] (.raise 36119 36131 [19, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2843 [2, 17, 2, 3, 2] (.raise 35481 35491 [3, 2, 7, 2, 5, 2, 3, 2, 23, 2] (.tooSmall)) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked162
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked164 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 2657 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨2707,2,false⟩],2711), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],2711)]) ?_ (tree := (.prime 2659 [2] (.raise 232760 232777 [2, 3, 2, 137, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2] (.prime 232801 [2, 3, 2, 17, 2, 23, 2, 3, 2, 131, 2, 271, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 2663 [2, 3, 2] (.raise 218366 218371 [2, 3, 2, 139, 2] (.prime 218381 [2, 3, 2, 5, 2, 131, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 218389 [2, 11, 2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.above)) (.prime 218401 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.prime 2671 [2, 5, 2, 3, 2, 17, 2] (.raise 194379 194413 [3, 2, 11, 2, 7, 2, 3, 2, 29, 2, 13, 2, 3, 2, 349, 2, 5, 2, 3, 2, 73, 2, 31, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 2677 [2, 3, 2, 5, 2] (.raise 159497 159499 [13, 2] (.prime 159503 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 159521 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 269, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))) (.prime 2683 [2, 3, 2, 7, 2] (.raise 140663 140663 [] (.prime 140677 [2, 5, 2, 3, 2, 163, 2, 41, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 2687 [2, 3, 2] (.raise 125868 125887 [2, 191, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2689 [2] (.raise 117648 117659 [2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2693 [2, 3, 2] (.raise 113937 113947 [3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2699 [2, 5, 2, 3, 2] (.raise 107188 107197 [2, 37, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2707 [2, 37, 2, 3, 2, 5, 2] (.raise 98472 98473 [2] (.prime 98479 [2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 2711 [2, 3, 2] (.assume 0) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked142
    · exact checked163
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked165 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩] 2609 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩, ⟨2647,2,false⟩],347993), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],2657)]) ?_ (tree := (.raise 2627 2633 [37, 2, 11, 2, 3, 2] (.prime 2647 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2] (.raise 1156884 1156907 [2, 5, 2, 3, 2, 31, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 11, 2, 3, 2] (.exp 3 (.prime 1156927 [2, 13, 2, 3, 2, 211, 2, 5, 2, 3, 2, 97, 2, 337, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1156949 [2, 3, 2, 59, 2, 157, 2, 3, 2, 53, 2, 7, 2, 3, 2, 593, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1156963 [2, 31, 2, 3, 2, 5, 2, 509, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.raise 1157530 1157531 [2] (.prime 1157539 [2, 13, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1157557 [2, 3, 2, 173, 2, 5, 2, 3, 2, 607, 2, 1061, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1157579 [2, 3, 2, 73, 2, 11, 2, 3, 2, 23, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1157591 [2, 17, 2, 3, 2, 5, 2, 79, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 1157609 [2, 29, 2, 3, 2, 7, 2, 487, 2, 3, 2, 43, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))))))) (.prime 2657 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 347961 347969 [3, 2, 7, 2, 5, 2, 3, 2] (.prime 347981 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 347983 [2] (.exp 3 (.tooSmall) (.above)) (.prime 347987 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 347989 [2] (.exp 3 (.tooSmall) (.above)) (.prime 347993 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.assume 0))))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked141
    · exact checked164
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked166 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩, ⟨1187,2,false⟩] 1193 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1683 1693 [3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked167 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩] 1321 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1327 [2, 3, 2, 5, 2] (.raise 1471 1471 [] (.prime 1481 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 1361 [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.raise 1464 1471 [2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 1367 [2, 29, 2, 3, 2] (.raise 1424 1427 [2, 3, 2] (.tooSmall)) (.prime 1373 [2, 37, 2, 3, 2] (.raise 1418 1423 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 1381 [2, 5, 2, 3, 2, 7, 2] (.raise 1412 1423 [2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 1399 [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.raise 1403 1409 [23, 2, 5, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked168 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩] 1193 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩],1321)]) ?_ (tree := (.prime 1201 [2, 5, 2, 3, 2, 11, 2] (.raise 1671 1693 [3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 1213 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.raise 1655 1657 [5, 2] (.tooSmall)) (.prime 1217 [2, 3, 2] (.raise 1633 1637 [23, 2, 3, 2] (.tooSmall)) (.prime 1223 [2, 23, 2, 3, 2] (.raise 1626 1627 [2] (.tooSmall)) (.prime 1229 [2, 5, 2, 3, 2] (.raise 1615 1619 [5, 2, 3, 2] (.tooSmall)) (.prime 1231 [2] (.raise 1605 1607 [3, 2] (.tooSmall)) (.prime 1237 [2, 3, 2, 5, 2] (.raise 1602 1607 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 1249 [2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2] (.raise 1592 1597 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 1259 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 1572 1579 [2, 11, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 1277 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.raise 1557 1559 [3, 2] (.tooSmall)) (.prime 1279 [2] (.raise 1530 1531 [2] (.tooSmall)) (.prime 1283 [2, 3, 2] (.raise 1527 1531 [3, 2, 11, 2] (.tooSmall)) (.prime 1289 [2, 5, 2, 3, 2] (.raise 1521 1523 [3, 2] (.tooSmall)) (.prime 1291 [2] (.raise 1513 1523 [17, 2, 3, 2, 37, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1297 [2, 3, 2, 5, 2] (.raise 1510 1511 [2] (.tooSmall)) (.prime 1301 [2, 3, 2] (.raise 1502 1511 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 1303 [2] (.raise 1497 1499 [3, 2] (.tooSmall)) (.prime 1307 [2, 3, 2] (.raise 1494 1499 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 1319 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 1489 1489 [] (.prime 1493 [2, 3, 2] (.above) (.tooSmall))) (.prime 1321 [2] (.raise 1474 1481 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked167
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked169 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩] 1051 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩, ⟨1187,2,false⟩],1193), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩],1193)]) ?_ (tree := (.prime 1061 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 2061 2063 [3, 2] (.tooSmall)) (.prime 1063 [2] (.raise 2024 2027 [2, 3, 2] (.tooSmall)) (.prime 1069 [2, 3, 2, 11, 2] (.raise 2017 2017 [] (.prime 2027 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 1087 [2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.raise 1995 1997 [3, 2] (.tooSmall)) (.prime 1091 [2, 3, 2] (.raise 1935 1949 [3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 1093 [2] (.raise 1923 1931 [3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 1097 [2, 3, 2] (.raise 1917 1931 [3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 1103 [2, 7, 2, 3, 2] (.raise 1905 1907 [3, 2] (.tooSmall)) (.prime 1109 [2, 5, 2, 3, 2] (.raise 1887 1889 [3, 2] (.tooSmall)) (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.raise 1869 1871 [3, 2] (.tooSmall)) (.prime 1123 [2, 3, 2, 19, 2] (.raise 1847 1847 [] (.prime 1861 [2, 43, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 1129 [2, 3, 2, 7, 2] (.raise 1831 1831 [] (.prime 1847 [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.above) (.tooSmall))) (.prime 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.raise 1815 1823 [3, 2, 23, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 1153 [2] (.raise 1761 1777 [3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1163 [2, 3, 2, 13, 2, 19, 2, 3, 2] (.raise 1756 1759 [2, 7, 2] (.tooSmall)) (.prime 1171 [2, 5, 2, 3, 2, 7, 2] (.raise 1734 1741 [2, 5, 2, 3, 2, 37, 2] (.tooSmall)) (.prime 1181 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1716 1721 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 1187 [2, 7, 2, 3, 2] (.raise 1695 1697 [3, 2] (.tooSmall)) (.prime 1193 [2, 29, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked166
    · exact checked168
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked170 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩] 937 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩],1051)]) ?_ (tree := (.prime 941 [2, 3, 2] (.raise 2708 2711 [2, 3, 2] (.tooSmall)) (.prime 947 [2, 23, 2, 3, 2] (.raise 2675 2677 [5, 2] (.tooSmall)) (.prime 953 [2, 13, 2, 3, 2] (.raise 2628 2633 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 967 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.raise 2583 2591 [3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 971 [2, 3, 2] (.raise 2485 2503 [5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (.tooSmall)) (.prime 977 [2, 7, 2, 3, 2] (.raise 2459 2459 [] (.prime 2467 [2, 23, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 983 [2, 11, 2, 3, 2] (.raise 2421 2423 [3, 2] (.tooSmall)) (.prime 991 [2, 5, 2, 3, 2, 23, 2] (.raise 2385 2389 [3, 2, 7, 2] (.tooSmall)) (.prime 997 [2, 3, 2, 5, 2] (.raise 2339 2339 [] (.prime 2341 [2] (.above) (.tooSmall))) (.prime 1009 [2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.raise 2307 2309 [3, 2] (.tooSmall)) (.prime 1013 [2, 3, 2] (.raise 2245 2251 [5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 1019 [2, 5, 2, 3, 2] (.raise 2225 2237 [5, 2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1021 [2] (.raise 2197 2203 [13, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 1031 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 2187 2203 [3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 1033 [2] (.raise 2143 2143 [] (.prime 2153 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 1039 [2, 3, 2, 17, 2] (.raise 2134 2137 [2, 5, 2] (.tooSmall)) (.prime 1049 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 2109 2111 [3, 2] (.tooSmall)) (.prime 1051 [2] (.raise 2069 2069 [] (.prime 2081 [2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.above) (.tooSmall))) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked169
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked171 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩] 811 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩],937)]) ?_ (tree := (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 4920 4931 [2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 823 [2] (.raise 4581 4583 [3, 2] (.tooSmall)) (.prime 827 [2, 3, 2] (.raise 4520 4523 [2, 3, 2] (.tooSmall)) (.prime 829 [2] (.raise 4403 4409 [7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 839 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 4347 4349 [3, 2] (.tooSmall)) (.prime 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.raise 4091 4091 [] (.prime 4093 [2] (.above) (.tooSmall))) (.prime 857 [2, 3, 2] (.raise 3787 3793 [7, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 859 [2] (.raise 3710 3719 [2, 3, 2, 47, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 863 [2, 3, 2] (.raise 3673 3673 [] (.prime 3677 [2, 3, 2] (.above) (.tooSmall))) (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.raise 3602 3607 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 881 [2, 3, 2] (.raise 3377 3389 [11, 2, 31, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 883 [2] (.raise 3319 3319 [] (.prime 3323 [2, 3, 2] (.above) (.tooSmall))) (.prime 887 [2, 3, 2] (.raise 3290 3299 [2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.raise 3236 3251 [2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 911 [2, 3, 2] (.raise 2995 2999 [5, 2, 3, 2] (.tooSmall)) (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.raise 2952 2953 [2] (.tooSmall)) (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 2871 2879 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 937 [2, 7, 2, 3, 2, 5, 2] (.raise 2777 2777 [] (.prime 2789 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked170
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked172 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩] 1307 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1319 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 1493 1493 [] (.prime 1499 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 1321 [2] (.raise 1478 1481 [2, 3, 2] (.tooSmall)) (.prime 1327 [2, 3, 2, 5, 2] (.raise 1475 1481 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1361 [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.raise 1468 1471 [2, 13, 2] (.tooSmall)) (.prime 1367 [2, 29, 2, 3, 2] (.raise 1429 1429 [] (.prime 1433 [2, 3, 2] (.above) (.tooSmall))) (.prime 1373 [2, 37, 2, 3, 2] (.raise 1422 1423 [2] (.tooSmall)) (.prime 1381 [2, 5, 2, 3, 2, 7, 2] (.raise 1416 1423 [2, 13, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 1399 [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.raise 1407 1409 [3, 2] (.tooSmall)) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked173 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩] 1193 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩],1307)]) ?_ (tree := (.prime 1201 [2, 5, 2, 3, 2, 11, 2] (.raise 1677 1693 [3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 1213 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.raise 1661 1663 [11, 2] (.tooSmall)) (.prime 1217 [2, 3, 2] (.raise 1639 1657 [11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1223 [2, 23, 2, 3, 2] (.raise 1631 1637 [7, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 1229 [2, 5, 2, 3, 2] (.raise 1621 1621 [] (.prime 1627 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 1231 [2] (.raise 1610 1613 [2, 3, 2] (.tooSmall)) (.prime 1237 [2, 3, 2, 5, 2] (.raise 1607 1607 [] (.prime 1609 [2] (.above) (.tooSmall))) (.prime 1249 [2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2] (.raise 1597 1597 [] (.prime 1601 [2, 3, 2] (.above) (.tooSmall))) (.prime 1259 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 1577 1579 [19, 2] (.tooSmall)) (.prime 1277 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.raise 1561 1567 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1279 [2] (.raise 1535 1543 [5, 2, 29, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 1283 [2, 3, 2] (.raise 1532 1543 [2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 1289 [2, 5, 2, 3, 2] (.raise 1526 1531 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 1291 [2] (.raise 1518 1523 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 1297 [2, 3, 2, 5, 2] (.raise 1515 1523 [3, 2, 37, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1301 [2, 3, 2] (.raise 1507 1511 [11, 2, 3, 2] (.tooSmall)) (.prime 1303 [2] (.raise 1501 1511 [19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 1307 [2, 3, 2] (.raise 1499 1499 [] (.prime 1511 [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked172
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked174 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩] 1049 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩],1193)]) ?_ (tree := (.prime 1051 [2] (.raise 2078 2081 [2, 3, 2] (.tooSmall)) (.prime 1061 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 2070 2081 [2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 1063 [2] (.raise 2032 2039 [2, 19, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 1069 [2, 3, 2, 11, 2] (.raise 2025 2027 [3, 2] (.tooSmall)) (.prime 1087 [2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.raise 2003 2003 [] (.prime 2011 [2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 1091 [2, 3, 2] (.raise 1943 1949 [29, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 1093 [2] (.raise 1930 1931 [2] (.tooSmall)) (.prime 1097 [2, 3, 2] (.raise 1924 1931 [2, 5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 1103 [2, 7, 2, 3, 2] (.raise 1912 1913 [2] (.tooSmall)) (.prime 1109 [2, 5, 2, 3, 2] (.raise 1894 1901 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.raise 1876 1877 [2] (.tooSmall)) (.prime 1123 [2, 3, 2, 19, 2] (.raise 1854 1861 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 1129 [2, 3, 2, 7, 2] (.raise 1838 1847 [2, 3, 2, 7, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.raise 1822 1823 [2] (.tooSmall)) (.prime 1153 [2] (.raise 1767 1777 [3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1163 [2, 3, 2, 13, 2, 19, 2, 3, 2] (.raise 1763 1777 [41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1171 [2, 5, 2, 3, 2, 7, 2] (.raise 1740 1741 [2] (.tooSmall)) (.prime 1181 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1722 1723 [2] (.tooSmall)) (.prime 1187 [2, 7, 2, 3, 2] (.raise 1701 1709 [3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 1193 [2, 29, 2, 3, 2] (.raise 1689 1693 [3, 2, 19, 2] (.tooSmall)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked173
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked175 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩] 919 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩],1049)]) ?_ (tree := (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 2888 2897 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 937 [2, 7, 2, 3, 2, 5, 2] (.raise 2793 2797 [3, 2, 5, 2] (.tooSmall)) (.prime 941 [2, 3, 2] (.raise 2723 2729 [7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 947 [2, 23, 2, 3, 2] (.raise 2690 2693 [2, 3, 2] (.tooSmall)) (.prime 953 [2, 13, 2, 3, 2] (.raise 2642 2647 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 967 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.raise 2596 2609 [2, 7, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 971 [2, 3, 2] (.raise 2498 2503 [2, 3, 2, 41, 2] (.tooSmall)) (.prime 977 [2, 7, 2, 3, 2] (.raise 2471 2473 [7, 2] (.tooSmall)) (.prime 983 [2, 11, 2, 3, 2] (.raise 2433 2437 [3, 2, 5, 2] (.tooSmall)) (.prime 991 [2, 5, 2, 3, 2, 23, 2] (.raise 2397 2399 [3, 2] (.tooSmall)) (.prime 997 [2, 3, 2, 5, 2] (.raise 2351 2351 [] (.prime 2357 [2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 1009 [2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.raise 2317 2333 [7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 1013 [2, 3, 2] (.raise 2255 2267 [5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 1019 [2, 5, 2, 3, 2] (.raise 2235 2237 [3, 2] (.tooSmall)) (.prime 1021 [2] (.raise 2207 2207 [] (.prime 2213 [2, 47, 2, 3, 2] (.above) (.tooSmall))) (.prime 1031 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 2197 2203 [13, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 1033 [2] (.raise 2152 2153 [2] (.tooSmall)) (.prime 1039 [2, 3, 2, 17, 2] (.raise 2144 2153 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1049 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 2118 2129 [2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked174
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked176 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩] 797 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩],919)]) ?_ (tree := (.prime 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 5570 5573 [2, 3, 2] (.tooSmall)) (.prime 811 [2] (.raise 5046 5051 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 4970 4973 [2, 3, 2] (.tooSmall)) (.prime 823 [2] (.raise 4624 4637 [2, 5, 2, 7, 2, 3, 2, 11, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 827 [2, 3, 2] (.raise 4562 4567 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 829 [2] (.raise 4442 4447 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 839 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 4385 4391 [5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.raise 4125 4127 [3, 2] (.tooSmall)) (.prime 857 [2, 3, 2] (.raise 3817 3821 [11, 2, 3, 2] (.tooSmall)) (.prime 859 [2] (.raise 3739 3739 [] (.prime 3761 [2, 3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 863 [2, 3, 2] (.raise 3701 3701 [] (.prime 3709 [2, 7, 2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.raise 3628 3631 [2, 19, 2] (.tooSmall)) (.prime 881 [2, 3, 2] (.raise 3400 3407 [2, 19, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 883 [2] (.raise 3341 3343 [13, 2] (.tooSmall)) (.prime 887 [2, 3, 2] (.raise 3313 3313 [] (.prime 3319 [2, 3, 2, 31, 2] (.above) (.tooSmall))) (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.raise 3257 3257 [] (.prime 3259 [2] (.above) (.tooSmall))) (.prime 911 [2, 3, 2] (.raise 3013 3019 [23, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.raise 2970 2971 [2] (.tooSmall)) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked175
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked177 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩] 701 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩],797)]) ?_ (tree := (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.raise 133717 133717 [] (.prime 133723 [2, 3, 2, 7, 2] (.above) (.prime 133733 [2, 3, 2, 11, 2, 173, 2, 3, 2] (.exp 4 (.exp 3 (.tooSmall) (.above)) (.above)) (.prime 133769 [2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 79, 2, 3, 2, 131, 2, 59, 2, 3, 2, 13, 2, 181, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 133781 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 42377 42379 [31, 2] (.prime 42391 [2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.raise 23126 23131 [2, 3, 2, 101, 2] (.tooSmall)) (.prime 733 [2, 3, 2, 17, 2] (.raise 17074 17077 [2, 5, 2] (.tooSmall)) (.prime 739 [2, 3, 2, 11, 2] (.raise 14318 14321 [2, 3, 2] (.tooSmall)) (.prime 743 [2, 3, 2] (.raise 12356 12373 [2, 3, 2, 17, 2, 47, 2, 3, 2, 5, 2, 83, 2, 3, 2, 89, 2] (.tooSmall)) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.raise 11334 11351 [2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 757 [2, 3, 2, 5, 2] (.raise 9748 9749 [2] (.tooSmall)) (.prime 761 [2, 3, 2] (.raise 8838 8839 [2] (.tooSmall)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.raise 8326 8329 [2, 11, 2] (.tooSmall)) (.prime 773 [2, 3, 2] (.raise 7474 7477 [2, 5, 2] (.tooSmall)) (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.raise 7116 7121 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 6113 6113 [] (.prime 6121 [2, 5, 2, 3, 2, 29, 2] (.above) (.tooSmall))) (.assume 0))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked176
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked178 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩, ⟨521,2,false⟩] 7507 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 7517 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked179 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩, ⟨521,2,false⟩] 7507 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 7606 7607 [2] (.prime 7621 [2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 19, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked180 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩, ⟨619,2,false⟩] 631 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 2285 2287 [5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked181 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩, ⟨881,2,false⟩] 883 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1088 1091 [2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked182 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩] 883 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 887 [2, 3, 2] (.raise 1085 1087 [5, 2] (.tooSmall)) (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.raise 1079 1087 [13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 911 [2, 3, 2] (.raise 1051 1051 [] (.prime 1061 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.raise 1046 1049 [2, 3, 2] (.tooSmall)) (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 1036 1039 [2, 17, 2] (.tooSmall)) (.prime 937 [2, 7, 2, 3, 2, 5, 2] (.raise 1023 1031 [3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 941 [2, 3, 2] (.raise 1014 1019 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 947 [2, 23, 2, 3, 2] (.raise 1009 1009 [] (.prime 1013 [2, 3, 2] (.above) (.tooSmall))) (.prime 953 [2, 13, 2, 3, 2] (.raise 1002 1009 [2, 17, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 967 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.raise 995 997 [5, 2] (.tooSmall)) (.prime 971 [2, 3, 2] (.raise 981 983 [3, 2] (.tooSmall)) (.prime 977 [2, 7, 2, 3, 2] (.prime 983 [2, 11, 2, 3, 2] (.above) (.tooSmall)) (.tooSmall)))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked183 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩] 757 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩, ⟨881,2,false⟩],883), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩],883)]) ?_ (tree := (.prime 761 [2, 3, 2] (.raise 1365 1367 [3, 2] (.tooSmall)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.raise 1352 1361 [2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 773 [2, 3, 2] (.raise 1328 1361 [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.raise 1316 1319 [2, 3, 2] (.tooSmall)) (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 1277 1277 [] (.prime 1279 [2] (.above) (.tooSmall))) (.prime 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 1252 1259 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 811 [2] (.raise 1223 1223 [] (.prime 1229 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 1219 1223 [23, 2, 3, 2] (.tooSmall)) (.prime 823 [2] (.raise 1197 1201 [3, 2, 11, 2] (.tooSmall)) (.prime 827 [2, 3, 2] (.raise 1192 1193 [2] (.tooSmall)) (.prime 829 [2] (.raise 1184 1187 [2, 3, 2] (.tooSmall)) (.prime 839 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 1180 1181 [2] (.tooSmall)) (.prime 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.raise 1160 1163 [2, 3, 2] (.tooSmall)) (.prime 857 [2, 3, 2] (.raise 1135 1151 [5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 859 [2] (.raise 1128 1129 [2] (.tooSmall)) (.prime 863 [2, 3, 2] (.raise 1124 1129 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.raise 1117 1117 [] (.prime 1123 [2, 3, 2, 19, 2] (.above) (.tooSmall))) (.prime 881 [2, 3, 2] (.raise 1095 1097 [3, 2] (.tooSmall)) (.prime 883 [2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked181
    · exact checked182
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked184 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩] 631 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩],757)]) ?_ (tree := (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 2135 2137 [5, 2] (.tooSmall)) (.prime 643 [2] (.raise 2028 2029 [2] (.tooSmall)) (.prime 647 [2, 3, 2] (.raise 2008 2011 [2, 7, 2] (.tooSmall)) (.prime 653 [2, 11, 2, 3, 2] (.raise 1970 1973 [2, 3, 2] (.tooSmall)) (.prime 659 [2, 5, 2, 3, 2] (.raise 1916 1931 [2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 661 [2] (.raise 1866 1867 [2] (.tooSmall)) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.raise 1850 1861 [2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 677 [2, 3, 2] (.raise 1762 1777 [2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 683 [2, 7, 2, 3, 2] (.raise 1735 1741 [5, 2, 3, 2, 37, 2] (.tooSmall)) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 1697 1697 [] (.prime 1699 [2] (.above) (.tooSmall))) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 1650 1657 [2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.raise 1595 1597 [5, 2] (.tooSmall)) (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 1555 1559 [5, 2, 3, 2] (.tooSmall)) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.raise 1509 1511 [3, 2] (.tooSmall)) (.prime 733 [2, 3, 2, 17, 2] (.raise 1475 1481 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 739 [2, 3, 2, 11, 2] (.raise 1451 1451 [] (.prime 1453 [2] (.above) (.tooSmall))) (.prime 743 [2, 3, 2] (.raise 1428 1429 [2] (.tooSmall)) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.raise 1413 1423 [3, 2, 5, 2, 13, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 757 [2, 3, 2, 5, 2] (.raise 1385 1399 [5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.tooSmall)) (.assume 0))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked183
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked185 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩, ⟨659,2,false⟩] 661 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1872 1873 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked186 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩, ⟨797,2,false⟩] 809 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1254 1259 [2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked187 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩] 919 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 1037 1039 [17, 2] (.tooSmall)) (.prime 937 [2, 7, 2, 3, 2, 5, 2] (.raise 1025 1031 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 941 [2, 3, 2] (.raise 1015 1019 [5, 2, 3, 2] (.tooSmall)) (.prime 947 [2, 23, 2, 3, 2] (.raise 1011 1013 [3, 2] (.tooSmall)) (.prime 953 [2, 13, 2, 3, 2] (.raise 1004 1009 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 967 [2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.raise 997 997 [] (.prime 1009 [2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.above) (.tooSmall))) (.prime 971 [2, 3, 2] (.raise 982 983 [2] (.tooSmall)) (.prime 977 [2, 7, 2, 3, 2] (.raise 978 983 [2, 11, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked188 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩] 809 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩],919)]) ?_ (tree := (.prime 811 [2] (.raise 1226 1229 [2, 3, 2] (.tooSmall)) (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.raise 1221 1223 [3, 2] (.tooSmall)) (.prime 823 [2] (.raise 1199 1201 [11, 2] (.tooSmall)) (.prime 827 [2, 3, 2] (.raise 1195 1201 [5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 829 [2] (.raise 1187 1187 [] (.prime 1193 [2, 29, 2, 3, 2] (.above) (.tooSmall))) (.prime 839 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 1182 1187 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.raise 1163 1163 [] (.prime 1171 [2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 857 [2, 3, 2] (.raise 1137 1151 [3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 859 [2] (.raise 1130 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 863 [2, 3, 2] (.raise 1126 1129 [2, 7, 2] (.tooSmall)) (.prime 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.raise 1119 1123 [3, 2, 19, 2] (.tooSmall)) (.prime 881 [2, 3, 2] (.raise 1097 1097 [] (.prime 1103 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 883 [2] (.raise 1091 1091 [] (.prime 1093 [2] (.above) (.tooSmall))) (.prime 887 [2, 3, 2] (.raise 1087 1087 [] (.prime 1091 [2, 3, 2] (.above) (.tooSmall))) (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.raise 1081 1087 [23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 911 [2, 3, 2] (.raise 1053 1061 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.raise 1048 1049 [2] (.tooSmall)) (.assume 0))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked187
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked189 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩] 661 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩, ⟨797,2,false⟩],809), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩],809)]) ?_ (tree := (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.raise 1856 1861 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 677 [2, 3, 2] (.raise 1768 1777 [2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 683 [2, 7, 2, 3, 2] (.raise 1741 1741 [] (.prime 1747 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 1702 1709 [2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 1654 1657 [2, 5, 2] (.tooSmall)) (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.raise 1600 1601 [2] (.tooSmall)) (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 1559 1559 [] (.prime 1567 [2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.raise 1513 1523 [17, 2, 3, 2, 37, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 733 [2, 3, 2, 17, 2] (.raise 1479 1481 [3, 2] (.tooSmall)) (.prime 739 [2, 3, 2, 11, 2] (.raise 1455 1459 [3, 2, 31, 2] (.tooSmall)) (.prime 743 [2, 3, 2] (.raise 1431 1433 [3, 2] (.tooSmall)) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.raise 1417 1423 [13, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 757 [2, 3, 2, 5, 2] (.raise 1388 1399 [2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 761 [2, 3, 2] (.raise 1368 1373 [2, 37, 2, 3, 2] (.tooSmall)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.raise 1355 1361 [5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 773 [2, 3, 2] (.raise 1331 1361 [11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.raise 1319 1319 [] (.prime 1321 [2] (.above) (.tooSmall))) (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 1280 1283 [2, 3, 2] (.tooSmall)) (.prime 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked186
    · exact checked188
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked190 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩] 557 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩, ⟨659,2,false⟩],661), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩],661)]) ?_ (tree := (.prime 563 [2, 13, 2, 3, 2] (.raise 3910 3911 [2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 3637 3637 [] (.prime 3643 [2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 571 [2] (.raise 3405 3407 [3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 3335 3343 [5, 2, 47, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 3144 3163 [2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.tooSmall)) (.prime 593 [2, 19, 2, 3, 2] (.raise 2876 2879 [2, 3, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 2740 2741 [2] (.tooSmall)) (.prime 601 [2] (.raise 2619 2621 [3, 2] (.tooSmall)) (.prime 607 [2, 3, 2, 5, 2] (.raise 2581 2591 [29, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 613 [2, 3, 2, 13, 2] (.raise 2476 2477 [2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 2381 2381 [] (.prime 2383 [2] (.above) (.tooSmall))) (.prime 619 [2] (.raise 2322 2333 [2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 2294 2297 [2, 3, 2] (.tooSmall)) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 2143 2143 [] (.prime 2153 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 643 [2] (.raise 2035 2039 [5, 2, 3, 2] (.tooSmall)) (.prime 647 [2, 3, 2] (.raise 2015 2017 [5, 2] (.tooSmall)) (.prime 653 [2, 11, 2, 3, 2] (.raise 1977 1979 [3, 2] (.tooSmall)) (.prime 659 [2, 5, 2, 3, 2] (.raise 1923 1931 [3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 661 [2] (.assume 0) (.assume 1))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked185
    · exact checked189
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked191 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,false⟩] 523 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩, ⟨619,2,false⟩],631), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩],631), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩],557)]) ?_ (tree := (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 7114 7121 [2, 5, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 7203 7207 [3, 2, 5, 2] (.tooSmall)))) (.prime 547 [2, 3, 2, 5, 2] (.raise 4895 4903 [5, 2, 59, 2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.raise 4937 4937 [] (.prime 4943 [2, 11, 2, 3, 2] (.above) (.tooSmall))))) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 4452 4457 [2, 61, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 4487 4493 [7, 2, 67, 2, 3, 2] (.tooSmall)))) (.exp 3 (.prime 563 [2, 13, 2, 3, 2] (.raise 3883 3889 [11, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 3614 3617 [2, 3, 2] (.tooSmall)) (.prime 571 [2] (.raise 3385 3389 [5, 2, 3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 3316 3319 [2, 31, 2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 3127 3137 [53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 593 [2, 19, 2, 3, 2] (.raise 2862 2879 [2, 7, 2, 3, 2, 47, 2, 19, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 2727 2729 [3, 2] (.tooSmall)) (.prime 601 [2] (.raise 2607 2609 [3, 2] (.tooSmall)) (.prime 607 [2, 3, 2, 5, 2] (.raise 2570 2579 [2, 3, 2, 31, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 613 [2, 3, 2, 13, 2] (.raise 2465 2467 [5, 2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 2371 2371 [] (.prime 2377 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 619 [2] (.raise 2313 2333 [3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.assume 0) (.assume 1)))))))))))))) (.assume 2)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked180
    · exact checked184
    · exact checked190
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked192 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩, ⟨443,2,false⟩] 1627 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.prime 1637 [2, 3, 2, 7, 2, 23, 2, 3, 2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked193 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,4,false⟩, ⟨521,2,false⟩] 1049 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1051 [2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked194 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩, ⟨617,2,false⟩] 619 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 798 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked195 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩] 619 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 794 797 [2, 3, 2] (.tooSmall)) (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 775 787 [5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 643 [2] (.raise 761 761 [] (.exp 3 (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.above) (.tooSmall)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.above) (.tooSmall)))) (.prime 647 [2, 3, 2] (.raise 758 761 [2, 3, 2] (.tooSmall)) (.prime 653 [2, 11, 2, 3, 2] (.raise 752 757 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 659 [2, 5, 2, 3, 2] (.raise 744 751 [2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 661 [2] (.raise 737 739 [11, 2] (.tooSmall)) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.raise 734 739 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 677 [2, 3, 2] (.raise 720 727 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 683 [2, 7, 2, 3, 2] (.raise 715 719 [5, 2, 3, 2] (.tooSmall)) (.exp 3 (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 709 709 [] (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall) (.tooSmall))) (.prime 691 [2, 5, 2, 3, 2, 13, 2] (.raise 710 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.above) (.tooSmall)) (.tooSmall))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked196 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩] 523 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩, ⟨617,2,false⟩],619), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩],619)]) ?_ (tree := (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 1039 1039 [] (.exp 3 (.prime 1049 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 1041 1049 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 547 [2, 3, 2, 5, 2] (.raise 975 977 [3, 2] (.tooSmall)) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 956 967 [2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 927 929 [3, 2] (.tooSmall)) (.prime 569 [2, 5, 2, 3, 2] (.raise 911 911 [] (.exp 3 (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.above) (.tooSmall)) (.raise 912 919 [2, 11, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 571 [2] (.raise 895 907 [5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 890 907 [2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 876 877 [2] (.exp 3 (.tooSmall) (.prime 881 [2, 3, 2] (.above) (.tooSmall)))) (.prime 593 [2, 19, 2, 3, 2] (.raise 854 857 [2, 3, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 842 853 [2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 601 [2] (.raise 830 839 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 607 [2, 3, 2, 5, 2] (.raise 826 827 [2] (.exp 3 (.tooSmall) (.prime 829 [2] (.above) (.tooSmall)))) (.prime 613 [2, 3, 2, 13, 2] (.raise 815 821 [5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 804 809 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 619 [2] (.assume 0) (.assume 1))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked194
    · exact checked195
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked197 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩] 449 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,4,false⟩, ⟨521,2,false⟩],1049), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩],523)]) ?_ (tree := (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 1547 1549 [7, 2] (.exp 3 (.tooSmall) (.raise 1551 1553 [3, 2] (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 1459 1459 [] (.exp 3 (.prime 1471 [2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.above) (.tooSmall)) (.raise 1462 1471 [2, 7, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 463 [2] (.raise 1420 1423 [2, 7, 2] (.exp 3 (.tooSmall) (.prime 1427 [2, 3, 2] (.above) (.tooSmall)))) (.prime 467 [2, 3, 2] (.raise 1401 1409 [3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 1366 1367 [2] (.exp 3 (.tooSmall) (.raise 1368 1373 [2, 37, 2, 3, 2] (.tooSmall)))) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 1272 1277 [2, 19, 2, 3, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 1219 1223 [23, 2, 3, 2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 1194 1201 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 1150 1151 [2] (.exp 3 (.tooSmall) (.prime 1153 [2] (.above) (.tooSmall)))) (.prime 509 [2, 5, 2, 3, 2] (.raise 1129 1129 [] (.exp 3 (.prime 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.above) (.tooSmall)) (.raise 1131 1151 [3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1100 1103 [2, 3, 2] (.tooSmall)) (.prime 523 [2] (.raise 1047 1049 [3, 2] (.exp 3 (.tooSmall) (.assume 0))) (.assume 1)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked193
    · exact checked196
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked198 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩] 383 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩, ⟨443,2,false⟩],1627), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩],449)]) ?_ (tree := (.prime 389 [2, 5, 2, 3, 2] (.raise 3823 3823 [] (.exp 3 (.prime 3833 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.above) (.tooSmall)) (.raise 3844 3847 [2, 5, 2] (.tooSmall)))) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 3312 3313 [2] (.exp 3 (.tooSmall) (.raise 3328 3329 [2] (.tooSmall)))) (.prime 401 [2, 3, 2] (.raise 2826 2833 [2, 11, 2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.raise 2837 2837 [] (.prime 2843 [2, 17, 2, 3, 2] (.above) (.tooSmall))))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 2638 2647 [2, 7, 2, 19, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.raise 2648 2657 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 2337 2339 [3, 2] (.exp 3 (.tooSmall) (.raise 2344 2347 [2, 5, 2] (.tooSmall)))) (.prime 421 [2] (.raise 2056 2063 [2, 11, 2, 29, 2, 3, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 2009 2011 [7, 2] (.exp 3 (.tooSmall) (.raise 2015 2017 [5, 2] (.tooSmall)))) (.prime 433 [2] (.raise 1808 1811 [2, 3, 2] (.exp 3 (.tooSmall) (.raise 1813 1823 [7, 2, 3, 2, 23, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 439 [2, 3, 2, 19, 2] (.raise 1774 1777 [2, 5, 2] (.exp 3 (.tooSmall) (.raise 1778 1783 [2, 3, 2, 13, 2] (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 1679 1693 [23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 1623 1627 [3, 2, 5, 2] (.assume 0)) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked192
    · exact checked197
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked199 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,4,false⟩, ⟨271,2,false⟩] 8741 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 8747 [2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked200 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,2,false⟩] 449 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 632 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 617 617 [] (.prime 619 [2] (.above) (.tooSmall))) (.prime 463 [2] (.raise 609 613 [3, 2, 13, 2] (.tooSmall)) (.prime 467 [2, 3, 2] (.raise 606 607 [2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 599 599 [] (.prime 601 [2] (.above) (.tooSmall))) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 581 587 [7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 569 569 [] (.prime 571 [2] (.above) (.tooSmall))) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 564 569 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 554 557 [2, 3, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 549 557 [3, 2, 19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 542 547 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 523 [2] (.raise 529 541 [23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall) (.tooSmall))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked201 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,2,false⟩] 353 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,2,false⟩],449)]) ?_ (tree := (.prime 359 [2, 5, 2, 3, 2] (.raise 1025 1031 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 978 983 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 923 929 [13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 887 887 [] (.exp 3 (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 888 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 854 857 [2, 3, 2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 835 839 [5, 2, 3, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 808 809 [2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 775 787 [5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 760 761 [2] (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 733 733 [] (.prime 739 [2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 421 [2] (.raise 703 709 [19, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 697 701 [17, 2, 3, 2] (.tooSmall)) (.prime 433 [2] (.raise 671 673 [11, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 667 673 [23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 443 [2, 3, 2] (.raise 653 653 [] (.prime 659 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 449 [2, 5, 2, 3, 2] (.raise 644 647 [2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked200
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked202 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,2,false⟩] 277 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,2,false⟩],353)]) ?_ (tree := (.prime 281 [2, 3, 2] (.raise 5108 5113 [2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.raise 5137 5147 [11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.tooSmall)))) (.prime 283 [2] (.raise 4043 4049 [13, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 4061 4073 [31, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2] (.tooSmall)))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 3669 3671 [3, 2] (.exp 3 (.tooSmall) (.raise 3683 3691 [29, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 2541 2543 [3, 2] (.exp 3 (.tooSmall) (.raise 2548 2549 [2] (.tooSmall)))) (.prime 311 [2, 3, 2] (.raise 1819 1823 [17, 2, 3, 2] (.exp 3 (.tooSmall) (.prime 1831 [2, 5, 2, 3, 2, 31, 2] (.above) (.tooSmall)))) (.prime 313 [2] (.raise 1690 1693 [2, 19, 2] (.exp 3 (.tooSmall) (.prime 1697 [2, 3, 2] (.above) (.tooSmall)))) (.prime 317 [2, 3, 2] (.raise 1633 1637 [23, 2, 3, 2] (.tooSmall)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 1532 1543 [2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 1271 1277 [31, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1190 1193 [2, 3, 2] (.tooSmall)) (.prime 349 [2] (.raise 1079 1087 [13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 1061 1061 [] (.exp 3 (.prime 1063 [2] (.above) (.tooSmall)) (.raise 1062 1063 [2] (.tooSmall)))) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked201
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked203 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨101,2,false⟩] 467 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 481 487 [13, 2, 3, 2, 5, 2] (.tooSmall)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked204 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨101,2,false⟩] 373 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨101,2,false⟩],467)]) ?_ (tree := (.prime 379 [2, 3, 2, 13, 2] (.raise 649 653 [11, 2, 3, 2] (.tooSmall)) (.prime 383 [2, 3, 2] (.raise 632 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 621 631 [3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 606 607 [2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 587 587 [] (.prime 593 [2, 19, 2, 3, 2] (.above) (.tooSmall))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 579 587 [3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 563 563 [] (.prime 569 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 421 [2] (.raise 545 547 [5, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 542 547 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 433 [2] (.raise 526 541 [2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 523 523 [] (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 443 [2, 3, 2] (.raise 514 521 [2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 509 509 [] (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 501 503 [3, 2] (.tooSmall)) (.prime 461 [2, 3, 2] (.raise 492 499 [2, 17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 463 [2] (.raise 487 487 [] (.prime 491 [2, 3, 2] (.above) (.tooSmall))) (.prime 467 [2, 3, 2] (.raise 485 487 [5, 2] (.tooSmall)) (.assume 0))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked203
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked205 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨101,2,false⟩] 271 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨101,2,false⟩],373)]) ?_ (tree := (.prime 277 [2, 3, 2, 5, 2] (.raise 1894 1901 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 1644 1657 [2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 283 [2] (.raise 1516 1523 [2, 37, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 1460 1471 [2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 1241 1249 [17, 2, 11, 2, 3, 2, 29, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 1039 1039 [] (.exp 3 (.prime 1049 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 1040 1049 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 313 [2] (.raise 996 997 [2] (.prime 1009 [2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 317 [2, 3, 2] (.raise 976 977 [2] (.prime 983 [2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 939 941 [3, 2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 834 839 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 798 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 349 [2] (.raise 747 751 [3, 2, 7, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 738 739 [2] (.tooSmall)) (.prime 359 [2, 5, 2, 3, 2] (.raise 721 727 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 697 701 [17, 2, 3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 668 673 [2, 3, 2, 11, 2] (.tooSmall)) (.assume 0)))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked204
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked206 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩, ⟨257,2,false⟩] 263 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1922 1931 [2, 3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked207 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩, ⟨353,2,false⟩] 359 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 632 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked208 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩] 359 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 614 617 [2, 3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 592 593 [2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 577 577 [] (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.prime 383 [2, 3, 2] (.raise 563 563 [] (.prime 569 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 389 [2, 5, 2, 3, 2] (.raise 554 557 [2, 3, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 542 547 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 527 541 [17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 520 521 [2] (.prime 523 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 507 509 [3, 2] (.tooSmall)) (.prime 421 [2] (.raise 493 499 [17, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 490 491 [2] (.tooSmall)) (.prime 433 [2] (.raise 477 479 [3, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 475 479 [5, 2, 3, 2] (.tooSmall)) (.prime 443 [2, 3, 2] (.raise 468 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 463 463 [] (.prime 467 [2, 3, 2] (.above) (.tooSmall))) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.prime 461 [2, 3, 2] (.above) (.tooSmall)) (.tooSmall)))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked209 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩] 263 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩, ⟨353,2,false⟩],359), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩],359)]) ?_ (tree := (.prime 269 [2, 5, 2, 3, 2] (.raise 1641 1657 [3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 271 [2] (.raise 1440 1447 [2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 277 [2, 3, 2, 5, 2] (.raise 1385 1399 [5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 1247 1249 [29, 2] (.tooSmall)) (.prime 283 [2] (.raise 1171 1171 [] (.exp 3 (.prime 1181 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall)) (.raise 1173 1181 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 1138 1151 [2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 1000 1009 [2, 7, 2, 17, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 865 877 [5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 313 [2] (.raise 835 839 [5, 2, 3, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 820 821 [2] (.prime 823 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 794 797 [2, 3, 2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 718 719 [2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 691 691 [] (.prime 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.above) (.tooSmall))) (.prime 349 [2] (.raise 652 653 [2] (.prime 659 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 353 [2, 3, 2] (.raise 645 647 [3, 2] (.tooSmall)) (.prime 359 [2, 5, 2, 3, 2] (.assume 0) (.assume 1)))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked207
    · exact checked208
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked210 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨107,2,false⟩, ⟨257,2,false⟩] 1129 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1151 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked211 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨107,2,false⟩] 373 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 379 [2, 3, 2, 13, 2] (.raise 476 479 [2, 3, 2] (.tooSmall)) (.prime 383 [2, 3, 2] (.raise 467 467 [] (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 389 [2, 5, 2, 3, 2] (.raise 461 461 [] (.prime 463 [2] (.above) (.tooSmall))) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 452 457 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 401 [2, 3, 2] (.raise 442 443 [2] (.tooSmall)) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 437 439 [19, 2] (.tooSmall)) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 428 431 [2, 3, 2] (.tooSmall)) (.tooSmall))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked212 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨107,2,false⟩] 263 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨107,2,false⟩],373)]) ?_ (tree := (.prime 269 [2, 5, 2, 3, 2] (.raise 1025 1031 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 271 [2] (.raise 943 947 [23, 2, 3, 2] (.tooSmall)) (.prime 277 [2, 3, 2, 5, 2] (.raise 919 919 [] (.prime 929 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 281 [2, 3, 2] (.raise 856 857 [2] (.tooSmall)) (.prime 283 [2] (.raise 820 821 [2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 803 809 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 732 733 [2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 657 659 [3, 2] (.tooSmall)) (.prime 313 [2] (.raise 639 641 [3, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 631 631 [] (.prime 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 615 617 [3, 2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 568 569 [2] (.prime 571 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 551 557 [19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 349 [2] (.raise 527 541 [17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 522 523 [2] (.tooSmall)) (.prime 359 [2, 5, 2, 3, 2] (.raise 513 521 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 501 503 [3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 486 487 [2] (.tooSmall)) (.assume 0)))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked211
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked213 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨109,2,false⟩, ⟨373,2,false⟩] 379 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 440 443 [2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked214 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨109,2,false⟩] 379 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 383 [2, 3, 2] (.raise 432 433 [2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 427 431 [7, 2, 3, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 419 419 [] (.prime 421 [2] (.above) (.tooSmall))) (.prime 401 [2, 3, 2] (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.tooSmall) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked215 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨109,2,false⟩] 271 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨109,2,false⟩, ⟨373,2,false⟩],379), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨109,2,false⟩],379)]) ?_ (tree := (.prime 277 [2, 3, 2, 5, 2] (.raise 793 797 [13, 2, 3, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 745 751 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 283 [2] (.raise 718 719 [2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 705 709 [3, 2, 7, 2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 650 653 [2, 3, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 590 593 [2, 3, 2] (.tooSmall)) (.prime 313 [2] (.raise 576 577 [2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 569 569 [] (.prime 571 [2] (.above) (.tooSmall))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 556 557 [2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 517 521 [11, 2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 503 503 [] (.prime 509 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 349 [2] (.raise 483 487 [3, 2, 5, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 479 479 [] (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 359 [2, 5, 2, 3, 2] (.raise 471 479 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 461 461 [] (.prime 463 [2] (.above) (.tooSmall))) (.prime 373 [2, 3, 2, 7, 2] (.raise 448 449 [2] (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 379 [2, 3, 2, 13, 2] (.assume 0) (.assume 1))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked213
    · exact checked214
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked216 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨113,2,false⟩, ⟨227,2,false⟩] 229 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1148 1151 [2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked217 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨113,2,false⟩] 317 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 470 479 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 442 443 [2] (.prime 449 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 432 433 [2] (.tooSmall)) (.prime 349 [2] (.raise 417 419 [3, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.raise 414 419 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 359 [2, 5, 2, 3, 2] (.raise 408 409 [2] (.tooSmall)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 401 401 [] (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 373 [2, 3, 2, 7, 2] (.raise 391 397 [17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 384 389 [2, 5, 2, 3, 2] (.tooSmall)) (.tooSmall))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked218 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨113,2,false⟩] 229 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨113,2,false⟩],317)]) ?_ (tree := (.prime 233 [2, 3, 2] (.raise 1099 1103 [7, 2, 3, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 1015 1019 [5, 2, 3, 2] (.tooSmall)) (.prime 241 [2] (.raise 915 919 [3, 2, 7, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 887 887 [] (.prime 907 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 257 [2, 11, 2, 3, 2] (.raise 773 773 [] (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 263 [2, 7, 2, 3, 2] (.raise 721 727 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 677 677 [] (.prime 683 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 271 [2] (.raise 640 641 [2] (.prime 643 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 277 [2, 3, 2, 5, 2] (.raise 629 631 [17, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 599 599 [] (.prime 601 [2] (.above) (.tooSmall))) (.prime 283 [2] (.raise 581 587 [7, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 573 577 [3, 2, 5, 2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 536 541 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 494 499 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 313 [2] (.raise 484 487 [2, 5, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 479 479 [] (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.assume 0)))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked217
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked219 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨127,2,false⟩] 223 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 227 [2, 3, 2] (.raise 563 563 [] (.prime 569 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 229 [2] (.raise 539 541 [7, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 528 541 [2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 508 509 [2] (.tooSmall)) (.prime 241 [2] (.raise 482 487 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 474 479 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 439 439 [] (.prime 443 [2, 3, 2] (.above) (.tooSmall))) (.prime 263 [2, 7, 2, 3, 2] (.raise 422 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 407 409 [11, 2] (.tooSmall)) (.prime 271 [2] (.raise 393 397 [3, 2, 5, 2] (.tooSmall)) (.prime 277 [2, 3, 2, 5, 2] (.raise 389 389 [] (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 281 [2, 3, 2] (.raise 377 379 [13, 2] (.tooSmall)) (.prime 283 [2] (.raise 370 373 [2, 7, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 366 367 [2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 351 353 [3, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 333 337 [3, 2, 5, 2] (.tooSmall)) (.prime 313 [2] (.raise 328 331 [2, 7, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 326 331 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall) (.tooSmall))))))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked220 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨131,2,false⟩] 227 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 229 [2] (.raise 477 479 [3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 468 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 452 457 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 241 [2] (.raise 431 431 [] (.prime 433 [2] (.above) (.tooSmall))) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 425 431 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 397 397 [] (.prime 401 [2, 3, 2] (.above) (.tooSmall))) (.prime 263 [2, 7, 2, 3, 2] (.raise 383 383 [] (.prime 389 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 269 [2, 5, 2, 3, 2] (.raise 370 373 [2, 7, 2] (.tooSmall)) (.prime 271 [2] (.raise 359 359 [] (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 277 [2, 3, 2, 5, 2] (.raise 355 359 [5, 2, 3, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 345 347 [3, 2] (.tooSmall)) (.prime 283 [2] (.raise 339 347 [3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 336 337 [2] (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 323 331 [17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.tooSmall)))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked221 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨137,2,false⟩, ⟨197,2,false⟩, ⟨569,2,false⟩] 571 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked222 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨137,2,false⟩] 199 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 552 557 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 477 479 [3, 2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 425 431 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 411 419 [3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 405 409 [3, 2, 11, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 393 397 [3, 2, 5, 2] (.tooSmall)) (.prime 241 [2] (.raise 377 379 [13, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 372 373 [2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 350 353 [2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 339 347 [3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 329 331 [7, 2] (.tooSmall)) (.prime 271 [2] (.raise 320 331 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 277 [2, 3, 2, 5, 2] (.raise 317 317 [] (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 281 [2, 3, 2] (.raise 309 311 [3, 2] (.tooSmall)) (.prime 283 [2] (.raise 305 307 [5, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 302 307 [2, 3, 2, 5, 2] (.tooSmall)) (.tooSmall)))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked223 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨139,2,false⟩, ⟨211,2,false⟩] 223 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 454 457 [2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked224 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨139,2,false⟩] 223 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 227 [2, 3, 2] (.raise 407 409 [11, 2] (.tooSmall)) (.prime 229 [2] (.raise 394 397 [2, 5, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 388 389 [2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 377 379 [13, 2] (.tooSmall)) (.prime 241 [2] (.raise 362 367 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 358 359 [2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 338 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 327 331 [3, 2, 7, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 318 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 271 [2] (.raise 310 311 [2] (.tooSmall)) (.prime 277 [2, 3, 2, 5, 2] (.raise 307 307 [] (.prime 311 [2, 3, 2] (.above) (.tooSmall))) (.prime 281 [2, 3, 2] (.raise 300 307 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 283 [2] (.raise 295 307 [5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.tooSmall)))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked225 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨149,2,false⟩] 257 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 263 [2, 7, 2, 3, 2] (.raise 282 283 [2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 275 277 [5, 2] (.tooSmall)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked226 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨151,2,false⟩] 233 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 239 [2, 5, 2, 3, 2] (.raise 310 311 [2] (.tooSmall)) (.prime 241 [2] (.raise 300 307 [2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 297 307 [3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 283 283 [] (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.above) (.tooSmall))) (.prime 263 [2, 7, 2, 3, 2] (.raise 275 277 [5, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.prime 271 [2] (.above) (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked227 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨163,2,false⟩] 167 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 173 [2, 13, 2, 3, 2] (.raise 496 499 [2, 7, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 450 457 [2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 181 [2] (.raise 414 419 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 403 409 [13, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 193 [2] (.raise 361 367 [19, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 354 359 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 199 [2] (.raise 341 347 [11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 335 337 [5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 306 307 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 284 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 277 277 [] (.prime 281 [2, 3, 2] (.above) (.tooSmall))) (.prime 233 [2, 3, 2] (.raise 274 277 [2, 5, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 269 269 [] (.prime 271 [2] (.above) (.tooSmall))) (.prime 241 [2] (.raise 261 263 [3, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 259 263 [7, 2, 3, 2] (.tooSmall)) (.tooSmall))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked228 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨173,2,false⟩] 193 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 197 [2, 3, 2] (.raise 314 317 [2, 3, 2] (.tooSmall)) (.prime 199 [2] (.raise 304 307 [2, 5, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 299 307 [13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 276 277 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 258 263 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 252 257 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 250 251 [2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 245 251 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked229 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 191 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 193 [2] (.prime 197 [2, 3, 2] (.raise 268 269 [2] (.tooSmall)) (.prime 199 [2] (.raise 261 263 [3, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 257 257 [] (.prime 263 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 240 241 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.tooSmall) (.tooSmall)))))) (.prime 197 [2, 3, 2] (.prime 199 [2] (.raise 257 257 [] (.prime 263 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 254 257 [2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 236 239 [2, 3, 2] (.tooSmall)) (.tooSmall)))) (.prime 199 [2] (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 247 251 [13, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 231 233 [3, 2] (.tooSmall)) (.tooSmall))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 228 229 [2] (.tooSmall)) (.tooSmall)) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked230 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 179 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],191)]) ?_ (tree := (.prime 181 [2] (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 330 331 [2] (.tooSmall)) (.prime 193 [2] (.raise 301 307 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 199 [2] (.raise 287 293 [7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 283 283 [] (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.above) (.tooSmall))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 262 263 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 245 251 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 241 241 [] (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 233 [2, 3, 2] (.raise 238 239 [2] (.tooSmall)) (.tooSmall)))))))))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.prime 193 [2] (.raise 295 307 [5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 291 293 [3, 2] (.tooSmall)) (.prime 199 [2] (.raise 282 283 [2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 278 281 [2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 257 257 [] (.prime 263 [2, 7, 2, 3, 2] (.above) (.tooSmall))) (.prime 227 [2, 3, 2] (.raise 242 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 237 239 [3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 235 239 [5, 2, 3, 2] (.tooSmall)) (.tooSmall))))))))) (.assume 0)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked229
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked231 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 167 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨173,2,false⟩],193), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],179)]) ?_ (tree := (.prime 173 [2, 13, 2, 3, 2] (.prime 179 [2, 5, 2, 3, 2] (.raise 422 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 390 397 [2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 380 383 [2, 3, 2] (.tooSmall)) (.prime 193 [2] (.raise 343 347 [7, 2, 3, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 336 337 [2] (.tooSmall)) (.prime 199 [2] (.raise 325 331 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 319 331 [11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 293 293 [] (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 227 [2, 3, 2] (.raise 272 277 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 229 [2] (.raise 266 269 [2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 264 269 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 259 263 [7, 2, 3, 2] (.tooSmall)) (.prime 241 [2] (.raise 252 257 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall) (.tooSmall))))))))))))))) (.prime 179 [2, 5, 2, 3, 2] (.prime 181 [2] (.raise 360 367 [2, 19, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 352 353 [2] (.prime 359 [2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))) (.prime 193 [2] (.raise 320 331 [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.assume 0)))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked228
    · exact checked230
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked232 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 157 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨163,2,false⟩],167), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],167)]) ?_ (tree := (.prime 163 [2, 3, 2, 7, 2] (.prime 167 [2, 3, 2] (.raise 613 613 [] (.prime 617 [2, 3, 2] (.above) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 562 563 [2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 503 503 [] (.prime 509 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 181 [2] (.raise 458 461 [2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 446 449 [2, 3, 2] (.tooSmall)) (.prime 193 [2] (.raise 394 397 [2, 5, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 386 389 [2, 3, 2] (.tooSmall)) (.prime 199 [2] (.raise 371 373 [7, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 364 367 [2, 5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 330 331 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 304 307 [2, 5, 2] (.tooSmall)) (.prime 229 [2] (.raise 297 307 [3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 293 293 [] (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 239 [2, 5, 2, 3, 2] (.raise 287 293 [7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 241 [2] (.raise 278 281 [2, 3, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 276 277 [2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 264 269 [2, 5, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))))))))))))) (.prime 167 [2, 3, 2] (.assume 0) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked227
    · exact checked231
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked233 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 151 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨151,2,false⟩],233), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],157)]) ?_ (tree := (.prime 157 [2, 3, 2, 5, 2] (.prime 163 [2, 3, 2, 7, 2] (.raise 877 877 [] (.prime 881 [2, 3, 2] (.above) (.tooSmall))) (.prime 167 [2, 3, 2] (.raise 727 727 [] (.prime 733 [2, 3, 2, 17, 2] (.above) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 656 659 [2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 577 577 [] (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.prime 181 [2] (.raise 519 521 [3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 503 503 [] (.prime 509 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 193 [2] (.raise 438 439 [2] (.prime 443 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.prime 197 [2, 3, 2] (.raise 428 431 [2, 3, 2] (.tooSmall)) (.prime 199 [2] (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 401 401 [] (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.above) (.tooSmall))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 360 367 [2, 19, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 329 331 [7, 2] (.tooSmall)) (.prime 229 [2] (.raise 321 331 [3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 317 317 [] (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.assume 0))))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked226
    · exact checked232
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked234 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 149 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨149,2,false⟩],257), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],151)]) ?_ (tree := (.prime 151 [2] (.prime 157 [2, 3, 2, 5, 2] (.raise 1256 1259 [2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 952 953 [2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 777 787 [3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 697 701 [17, 2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 608 613 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 181 [2] (.raise 544 547 [2, 5, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 526 541 [2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 193 [2] (.raise 456 457 [2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 445 449 [5, 2, 3, 2] (.tooSmall)) (.prime 199 [2] (.raise 425 431 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 416 419 [2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 372 373 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 339 347 [3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 331 331 [] (.prime 337 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 233 [2, 3, 2] (.raise 326 331 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 319 331 [11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 241 [2] (.raise 308 311 [2, 3, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 305 307 [5, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 290 293 [2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked225
    · exact checked233
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked235 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 139 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨139,2,false⟩, ⟨211,2,false⟩],223), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨139,2,false⟩],223), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],149)]) ?_ (tree := (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.prime 151 [2] (.raise 4536 4547 [2, 13, 2, 3, 2, 19, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.raise 4550 4561 [2, 3, 2, 29, 2, 5, 2, 3, 2, 47, 2] (.tooSmall))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 3227 3229 [7, 2] (.exp 3 (.prime 3251 [2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 3230 3251 [2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)))) (.prime 163 [2, 3, 2, 7, 2] (.raise 1771 1777 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 1249 1249 [] (.prime 1259 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 1054 1061 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 864 877 [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 181 [2] (.raise 740 743 [2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 707 709 [7, 2] (.tooSmall)) (.prime 193 [2] (.raise 587 587 [] (.prime 593 [2, 19, 2, 3, 2] (.above) (.tooSmall))) (.prime 197 [2, 3, 2] (.raise 568 569 [2] (.prime 571 [2] (.exp 3 (.tooSmall) (.exp 4 (.tooSmall) (.above))) (.tooSmall))) (.prime 199 [2] (.raise 536 541 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 522 523 [2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.assume 0) (.assume 1)))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked223
    · exact checked224
    · exact checked234
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked236 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 137 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨137,2,false⟩, ⟨197,2,false⟩, ⟨569,2,false⟩],571), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨137,2,false⟩],199), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],139)]) ?_ (tree := (.prime 139 [2] (.raise 146 149 [2, 3, 2] (.prime 151 [2] (.raise 8721 8731 [3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 8744 8747 [2, 3, 2] (.tooSmall))) (.raise 8750 8753 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 8773 8779 [31, 2, 3, 2, 67, 2] (.tooSmall)))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 4898 4903 [2, 3, 2, 13, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 4905 4909 [3, 2, 7, 2] (.tooSmall))) (.raise 4908 4909 [2] (.exp 4 (.tooSmall) (.raise 4915 4919 [5, 2, 3, 2] (.tooSmall)))))) (.prime 163 [2, 3, 2, 7, 2] (.raise 2179 2179 [] (.prime 2203 [2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2] (.above) (.tooSmall))) (.prime 167 [2, 3, 2] (.raise 1439 1439 [] (.prime 1447 [2, 11, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 173 [2, 13, 2, 3, 2] (.raise 1187 1187 [] (.prime 1193 [2, 29, 2, 3, 2] (.above) (.tooSmall))) (.prime 179 [2, 5, 2, 3, 2] (.raise 951 953 [3, 2] (.tooSmall)) (.prime 181 [2] (.raise 802 809 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 764 769 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 193 [2] (.raise 625 631 [5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 605 607 [5, 2] (.tooSmall)) (.prime 199 [2] (.raise 568 569 [2] (.prime 571 [2] (.assume 0) (.tooSmall))) (.assume 1))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked221
    · exact checked222
    · exact checked235
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked237 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 131 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨131,2,false⟩],227), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],137)]) ?_ (tree := (.prime 137 [2, 7, 2, 3, 2] (.raise 154 157 [2, 5, 2] (.prime 163 [2, 3, 2, 7, 2] (.raise 8191 8191 [] (.exp 3 (.exp 4 (.prime 8209 [2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 13, 2, 3, 2, 29, 2] (.above) (.tooSmall)) (.raise 8208 8209 [2] (.tooSmall))) (.raise 8221 8221 [] (.exp 4 (.prime 8231 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.above) (.tooSmall)) (.raise 8238 8243 [2, 7, 2, 3, 2] (.tooSmall)))))) (.prime 167 [2, 3, 2] (.raise 2793 2797 [3, 2, 5, 2] (.exp 3 (.tooSmall) (.prime 2801 [2, 3, 2] (.above) (.tooSmall)))) (.prime 173 [2, 13, 2, 3, 2] (.raise 1977 1979 [3, 2] (.prime 1987 [2, 7, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.prime 179 [2, 5, 2, 3, 2] (.raise 1399 1399 [] (.prime 1409 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 181 [2] (.raise 1099 1103 [7, 2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1029 1031 [3, 2] (.tooSmall)) (.prime 193 [2] (.raise 792 797 [2, 13, 2, 3, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 759 761 [3, 2] (.tooSmall)) (.prime 199 [2] (.raise 703 709 [19, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 678 683 [2, 7, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 568 569 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 496 499 [2, 7, 2] (.tooSmall)) (.assume 0)))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked220
    · exact checked236
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked238 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 127 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨127,2,false⟩],223), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],131)]) ?_ (tree := (.prime 131 [2, 3, 2] (.raise 160 163 [2, 7, 2] (.prime 167 [2, 3, 2] (.raise 8641 8641 [] (.exp 3 (.exp 4 (.prime 8647 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 8658 8663 [2, 7, 2, 3, 2] (.tooSmall))) (.raise 8678 8681 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 8695 8699 [5, 2, 3, 2] (.tooSmall)))))) (.prime 173 [2, 13, 2, 3, 2] (.raise 3794 3797 [2, 3, 2] (.exp 3 (.prime 3803 [2, 29, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 3801 3803 [3, 2] (.prime 3821 [2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.prime 179 [2, 5, 2, 3, 2] (.raise 2117 2129 [29, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 1499 1499 [] (.prime 1511 [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.above) (.tooSmall))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1371 1373 [3, 2] (.tooSmall)) (.prime 193 [2] (.raise 980 983 [2, 3, 2] (.tooSmall)) (.prime 197 [2, 3, 2] (.raise 931 937 [7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 199 [2] (.raise 847 853 [7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 812 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 658 659 [2] (.prime 661 [2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))) (.assume 0)))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked219
    · exact checked237
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked239 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 113 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨113,2,false⟩, ⟨227,2,false⟩],229), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨113,2,false⟩],229), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],127)]) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 189 191 [3, 2] (.prime 193 [2] (.raise 27333 27337 [3, 2, 5, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 27440 27449 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 27860 27883 [2, 3, 2, 11, 2, 5, 2, 3, 2, 29, 2, 47, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 27972 27983 [2, 11, 2, 3, 2, 101, 2, 7, 2, 3, 2] (.tooSmall)))))) (.prime 197 [2, 3, 2] (.raise 10974 10979 [2, 5, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 10991 10993 [29, 2] (.tooSmall))) (.raise 11059 11059 [] (.exp 4 (.prime 11069 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 11076 11083 [2, 11, 2, 3, 2, 7, 2] (.tooSmall)))))) (.prime 199 [2] (.raise 5080 5081 [2] (.exp 3 (.prime 5087 [2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 5098 5099 [2] (.prime 5101 [2] (.exp 4 (.tooSmall) (.above)) (.prime 5107 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 4030 4049 [2, 29, 2, 37, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 1868 1871 [2, 3, 2] (.exp 3 (.tooSmall) (.prime 1873 [2] (.above) (.tooSmall)))) (.prime 227 [2, 3, 2] (.raise 1263 1277 [3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.assume 0) (.assume 1))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked216
    · exact checked218
    · exact checked238
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked240 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 109 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨109,2,false⟩],271), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],113)]) ?_ (tree := (.prime 113 [2, 3, 2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 4815 4817 [3, 2] (.exp 3 (.prime 4831 [2, 61, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 4833 4861 [3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2] (.tooSmall)))) (.prime 227 [2, 3, 2] (.raise 2156 2161 [2, 3, 2, 17, 2] (.tooSmall)) (.prime 229 [2] (.raise 1841 1847 [7, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 1719 1721 [3, 2] (.exp 3 (.tooSmall) (.prime 1723 [2] (.above) (.tooSmall)))) (.prime 239 [2, 5, 2, 3, 2] (.raise 1522 1523 [2] (.exp 3 (.tooSmall) (.prime 1531 [2, 5, 2, 3, 2, 11, 2] (.above) (.tooSmall)))) (.prime 241 [2] (.raise 1307 1307 [] (.exp 3 (.prime 1319 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 1308 1319 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 1250 1259 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 1035 1039 [3, 2, 17, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 944 947 [2, 3, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 871 877 [13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 271 [2] (.raise 810 811 [2] (.prime 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.above)) (.above)) (.tooSmall))) (.assume 0))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked215
    · exact checked239
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked241 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 107 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨107,2,false⟩, ⟨257,2,false⟩],1129), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨107,2,false⟩],263), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],109)]) ?_ (tree := (.prime 109 [2] (.raise 209 211 [11, 2] (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 28874 28879 [2, 3, 2, 67, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 28963 28979 [11, 2, 3, 2, 83, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 29571 29573 [3, 2] (.exp 4 (.tooSmall) (.raise 29665 29669 [5, 2, 3, 2] (.tooSmall)))))) (.prime 227 [2, 3, 2] (.raise 3438 3449 [2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.prime 3457 [2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.prime 229 [2] (.raise 2701 2707 [37, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.prime 2711 [2, 3, 2] (.above) (.tooSmall)))) (.prime 233 [2, 3, 2] (.raise 2446 2447 [2] (.exp 3 (.tooSmall) (.raise 2451 2459 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 239 [2, 5, 2, 3, 2] (.raise 2066 2069 [2, 3, 2] (.exp 3 (.tooSmall) (.prime 2081 [2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.above) (.tooSmall)))) (.prime 241 [2] (.raise 1688 1693 [2, 3, 2, 19, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 1594 1597 [2, 5, 2] (.exp 3 (.tooSmall) (.prime 1601 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 1261 1277 [13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 1128 1129 [2] (.assume 0)) (.assume 1))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked210
    · exact checked212
    · exact checked240
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked242 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 103 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩, ⟨257,2,false⟩],263), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨103,2,false⟩],263), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],107)]) ?_ (tree := (.prime 107 [2, 3, 2] (.raise 226 227 [2] (.prime 229 [2] (.raise 259033 259033 [] (.exp 3 (.exp 4 (.prime 259099 [2, 3, 2, 37, 2, 11, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 29, 2, 3, 2, 11, 2, 7, 2, 3, 2, 31, 2, 59, 2, 3, 2, 449, 2, 5, 2, 3, 2, 41, 2, 509, 2, 3, 2, 5, 2, 97, 2, 3, 2, 7, 2, 109, 2, 3, 2, 17, 2] (.above) (.tooSmall)) (.raise 264899 264899 [] (.prime 264919 [2, 7, 2, 3, 2, 5, 2, 97, 2, 3, 2, 17, 2, 11, 2, 3, 2, 19, 2] (.above) (.tooSmall)))) (.raise 339505 339517 [5, 2, 3, 2, 467, 2, 19, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 349654 349663 [2, 5, 2, 7, 2, 3, 2, 13, 2] (.prime 349667 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))))) (.prime 233 [2, 3, 2] (.raise 23528 23531 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 23575 23581 [5, 2, 3, 2, 17, 2] (.tooSmall))) (.raise 24046 24049 [2, 139, 2] (.exp 4 (.tooSmall) (.raise 24094 24097 [2, 5, 2] (.tooSmall)))))) (.prime 239 [2, 5, 2, 3, 2] (.raise 8490 8501 [2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 8556 8563 [2, 43, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 241 [2] (.raise 4425 4441 [3, 2, 19, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2] (.exp 3 (.tooSmall) (.raise 4443 4447 [3, 2, 5, 2] (.tooSmall)))) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 3834 3847 [2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.prime 3851 [2, 3, 2] (.above) (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 2343 2347 [3, 2, 5, 2] (.exp 3 (.tooSmall) (.raise 2348 2351 [2, 3, 2] (.tooSmall)))) (.prime 263 [2, 7, 2, 3, 2] (.assume 0) (.assume 1))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked206
    · exact checked209
    · exact checked241
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked243 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 101 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨101,2,false⟩],271), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],103)]) ?_ (tree := (.prime 103 [2] (.raise 237 239 [3, 2] (.prime 241 [2] (.raise 31360 31379 [2, 11, 2, 79, 2, 3, 2, 7, 2, 13, 2, 3, 2, 137, 2, 5, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 31432 31469 [2, 17, 2, 5, 2, 3, 2, 149, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 83, 2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 32344 32353 [2, 5, 2, 7, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.raise 32421 32423 [3, 2] (.tooSmall)))))) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 14980 14983 [2, 71, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 14996 15013 [2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 17, 2] (.tooSmall))) (.raise 15201 15217 [3, 2, 23, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.raise 15218 15227 [2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall)))))) (.prime 257 [2, 11, 2, 3, 2] (.raise 4297 4297 [] (.exp 3 (.prime 4327 [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 4315 4327 [5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 263 [2, 7, 2, 3, 2] (.raise 3066 3067 [2] (.exp 3 (.prime 3079 [2, 3, 2, 37, 2, 7, 2, 3, 2, 17, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)) (.raise 3076 3079 [2, 17, 2] (.tooSmall)))) (.prime 269 [2, 5, 2, 3, 2] (.raise 2408 2411 [2, 3, 2] (.exp 3 (.tooSmall) (.raise 2414 2417 [2, 3, 2] (.tooSmall)))) (.prime 271 [2] (.raise 1999 1999 [] (.exp 3 (.prime 2003 [2, 3, 2] (.above) (.tooSmall)) (.raise 2003 2003 [] (.prime 2011 [2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))))) (.assume 0)))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked205
    · exact checked242
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked244 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 97 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,4,false⟩, ⟨271,2,false⟩],8741), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨97,2,false⟩],277), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],101)]) ?_ (tree := (.prime 101 [2, 3, 2] (.raise 262 263 [2] (.prime 269 [2, 5, 2, 3, 2] (.raise 346232 346259 [2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 151, 2, 3, 2, 11, 2, 47, 2, 3, 2, 181, 2, 5, 2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 352949 352949 [] (.prime 352951 [2] (.above) (.tooSmall)))) (.raise 557826 557831 [2, 503, 2, 3, 2] (.exp 4 (.prime 557857 [2, 607, 2, 3, 2, 7, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2] (.exp 3 (.tooSmall) (.above)) (.prime 557861 [2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 557863 [2] (.exp 3 (.tooSmall) (.above)) (.prime 557891 [2, 3, 2, 571, 2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 113, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall))))) (.raise 575473 575473 [] (.prime 575479 [2, 3, 2, 7, 2] (.above) (.prime 575489 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.prime 575503 [2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2] (.exp 3 (.tooSmall) (.above)) (.prime 575513 [2, 3, 2, 421, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))))))) (.prime 271 [2] (.raise 11362 11369 [2, 11, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 11505 11519 [3, 2, 37, 2, 17, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 277 [2, 3, 2, 5, 2] (.raise 8654 8663 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 8737 8737 [] (.prime 8741 [2, 3, 2] (.above) (.assume 0))))) (.assume 1))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked199
    · exact checked202
    · exact checked243
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked245 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 89 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨89,2,false⟩],383), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],97)]) ?_ (tree := (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.raise 348 349 [2] (.prime 353 [2, 3, 2] (.raise 153908 153911 [2, 3, 2] (.exp 3 (.exp 4 (.tooSmall) (.raise 154467 154487 [3, 2, 7, 2, 113, 2, 3, 2, 5, 2, 179, 2, 3, 2, 241, 2, 7, 2, 3, 2] (.tooSmall))) (.raise 196887 196901 [3, 2, 7, 2, 401, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 197803 197803 [] (.prime 197807 [2, 3, 2] (.above) (.prime 197831 [2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 337, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 3 (.tooSmall) (.above)) (.tooSmall)))))))) (.prime 359 [2, 5, 2, 3, 2] (.raise 25603 25603 [] (.exp 3 (.prime 25609 [2, 3, 2, 29, 2] (.above) (.prime 25621 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.raise 26568 26573 [2, 163, 2, 3, 2] (.prime 26591 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 11556 11579 [2, 7, 2, 3, 2, 11, 2, 31, 2, 3, 2, 43, 2, 23, 2, 3, 2, 71, 2, 5, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 11748 11777 [2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 61, 2, 3, 2] (.tooSmall)))) (.prime 373 [2, 3, 2, 7, 2] (.raise 6783 6791 [3, 2, 5, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 6849 6857 [3, 2, 13, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 379 [2, 3, 2, 13, 2] (.raise 5225 5227 [5, 2] (.exp 3 (.tooSmall) (.raise 5264 5273 [2, 3, 2, 23, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 383 [2, 3, 2] (.raise 4275 4283 [3, 2, 7, 2, 11, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 4301 4327 [11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.tooSmall)))) (.assume 0)))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked198
    · exact checked244
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked246 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 83 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,true⟩, ⟨521,2,false⟩],7507), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,4,false⟩, ⟨521,2,false⟩],7507), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨83,2,false⟩],523), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],89)]) ?_ (tree := (.prime 89 [2, 5, 2, 3, 2] (.raise 487 487 [] (.prime 491 [2, 3, 2] (.above) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 63641 63647 [23, 2, 31, 2, 3, 2] (.exp 3 (.prime 63649 [2] (.exp 4 (.tooSmall) (.above)) (.prime 63659 [2, 3, 2, 53, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 63667 [2, 13, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 63671 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 63689 [2, 41, 2, 3, 2, 37, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.raise 71610 71633 [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 67, 2, 3, 2, 41, 2, 83, 2, 3, 2] (.prime 71647 [2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 71663 [2, 3, 2, 137, 2, 79, 2, 3, 2, 131, 2, 7, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 503 [2, 3, 2] (.raise 20648 20663 [2, 3, 2, 107, 2, 19, 2, 3, 2, 7, 2, 73, 2, 3, 2] (.exp 3 (.tooSmall) (.raise 21421 21433 [31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.tooSmall)))) (.prime 509 [2, 5, 2, 3, 2] (.raise 15528 15541 [2, 53, 2, 3, 2, 7, 2, 5, 2, 3, 2, 41, 2] (.exp 3 (.tooSmall) (.raise 15962 15971 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 11379 11383 [3, 2, 19, 2] (.exp 3 (.tooSmall) (.raise 11610 11617 [2, 17, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 523 [2] (.raise 7506 7507 [2] (.exp 3 (.assume 0) (.assume 1))) (.assume 2)))))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked178
    · exact checked179
    · exact checked191
    · exact checked245
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked247 : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 79 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,2,true⟩],811), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨79,4,false⟩],701), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],83)]) ?_ (tree := (.prime 83 [2, 3, 2] (.raise 696 701 [2, 17, 2, 3, 2] (.exp 3 (.prime 709 [2, 19, 2, 3, 2, 7, 2] (.raise 105192 105199 [2, 11, 2, 3, 2, 59, 2] (.prime 105211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.exp 4 (.tooSmall) (.above)) (.prime 105227 [2, 3, 2, 5, 2, 7, 2, 3, 2, 43, 2, 139, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 39024 39041 [2, 5, 2, 3, 2, 31, 2, 23, 2, 3, 2, 5, 2, 103, 2, 3, 2] (.tooSmall)) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.raise 22090 22091 [2] (.prime 22093 [2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 733 [2, 3, 2, 17, 2] (.raise 16503 16519 [3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 7, 2, 3, 2, 83, 2] (.tooSmall)) (.prime 739 [2, 3, 2, 11, 2] (.raise 13914 13921 [2, 5, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 743 [2, 3, 2] (.raise 12054 12071 [2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 751 [2, 5, 2, 3, 2, 7, 2] (.raise 11080 11083 [2, 7, 2] (.tooSmall)) (.prime 757 [2, 3, 2, 5, 2] (.raise 9559 9587 [11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 761 [2, 3, 2] (.raise 8682 8689 [2, 19, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.raise 8188 8191 [2, 19, 2] (.tooSmall)) (.prime 773 [2, 3, 2] (.raise 7363 7369 [37, 2, 3, 2, 53, 2] (.tooSmall)) (.prime 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.raise 7015 7019 [5, 2, 3, 2] (.tooSmall)) (.prime 797 [2, 3, 2, 7, 2, 13, 2, 3, 2] (.raise 6039 6043 [3, 2, 7, 2] (.tooSmall)) (.prime 809 [2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 5508 5519 [2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 811 [2] (.raise 4995 4999 [3, 2, 19, 2] (.tooSmall)) (.assume 0)))))))))))))))) (.assume 1))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked171
    · exact checked177
    · exact checked246
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_high_eleven : Closed 11 [⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩, ⟨2677,2,false⟩],2683), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,2,true⟩],2683), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩, ⟨73,4,false⟩],2609), ([⟨3,4,true⟩, ⟨5,1,true⟩, ⟨11,16,false⟩],79)]) ?_ (tree := (.raise 71 71 [] (.prime 73 [2] (.above) (.prime 79 [2, 3, 2, 7, 2] (.raise 2609 2609 [] (.exp 3 (.prime 2617 [2, 7, 2, 3, 2, 5, 2] (.above) (.prime 2621 [2, 3, 2] (.raise 899610 899611 [2] (.prime 899617 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.prime 899659 [2, 3, 2, 661, 2, 17, 2, 3, 2, 47, 2, 167, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 71, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 241, 2, 3, 2, 11, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.prime 2633 [2, 43, 2, 3, 2, 37, 2, 11, 2, 3, 2] (.raise 589978 589993 [2, 13, 2, 7, 2, 3, 2, 5, 2, 457, 2, 3, 2, 47, 2] (.prime 589997 [2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.prime 590021 [2, 191, 2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2, 167, 2, 3, 2, 5, 2, 109, 2, 3, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall)))) (.prime 2647 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2] (.raise 291164 291167 [2, 3, 2] (.prime 291169 [2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 2657 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 183689 183691 [11, 2] (.prime 183697 [2, 3, 2, 5, 2] (.exp 4 (.tooSmall) (.above)) (.tooSmall))) (.prime 2659 [2] (.raise 145637 145637 [] (.prime 145643 [2, 13, 2, 3, 2] (.above) (.tooSmall))) (.prime 2663 [2, 3, 2] (.raise 139868 139871 [2, 3, 2] (.tooSmall)) (.prime 2671 [2, 5, 2, 3, 2, 17, 2] (.raise 129623 129629 [13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2677 [2, 3, 2, 5, 2] (.raise 113124 113131 [2, 5, 2, 3, 2, 29, 2] (.tooSmall)) (.prime 2683 [2, 3, 2, 7, 2] (.assume 0) (.assume 1))))))))))) (.assume 2))) (.assume 3))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked122
    · exact checked140
    · exact checked165
    · exact checked247
  · decide +kernel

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

private theorem ratio_subset {n : ℕ} (perf : Nat.Perfect n) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) (a : ℕ → ℕ) (ha : ∀ p ∈ s, a p ≤ n.factorization p) :
    (∏ p ∈ s, primeRatio p (a p)) ≤ 2 := by
  have primes (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors h).two_le
  calc
    _ ≤ ∏ p ∈ s, primeRatio p (n.factorization p) :=
      Finset.prod_le_prod (fun p hp => primeRatio_nonneg (primes p (hs hp)))
        (fun p hp => primeRatio_mono (primes p (hs hp)) (ha p hp))
    _ ≤ ∏ p ∈ n.primeFactors, primeRatio p (n.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le hs
        (fun p hp => primeRatio_nonneg (primes p (hs hp)))
        (fun p hp _ => one_le_primeRatio (primes p hp))
    _ = 2 := perfect_ratio perf

private theorem upper_model {n skip lo : ℕ} {rs : List Row}
    (perf : Nat.Perfect n) (odd : Odd n) (card : n.primeFactors.card = 6)
    (e5 : n.factorization 5 = 1)
    (nd : (rs.map Row.prime).Nodup)
    (mem : ∀ r ∈ rs, r.prime ∈ n.primeFactors)
    (fits : ∀ r ∈ rs, r.Fits n.factorization)
    (skipMem : skip ∈ rs.map Row.prime) (fiveMem : 5 ∈ rs.map Row.prime)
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
    have pne5 : p ≠ 5 := fun h => pnew (h.symm ▸ fiveMem)
    have ev := even_except_five perf odd e5 member pne5
    have pos := exponent_pos_of_dvd perf pp pd
    refine ⟨pp, Nat.odd_iff.mp (pp.odd_of_ne_two pne2),
      fun h => pnew (h.symm ▸ skipMem), floor p member pnew, ?_, ev⟩
    obtain ⟨k, hk⟩ := ev
    omega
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

private theorem fitted_fixed {n p e : ℕ} (hp : 2 ≤ p)
    (he : n.factorization p = e) (parity : p = 5 ∨ Even e) :
    (Row.mk p e true).Fits n.factorization := by
  exact ⟨hp, he.ge, fun _ => he, by simpa [he] using parity⟩

private theorem fitted_even {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (pp : p.Prime) (pd : p ∣ n) (pne : p ≠ 5) (e5 : n.factorization 5 = 1) :
    (Row.mk p 2 false).Fits n.factorization := by
  have even := even_except_five perf odd e5 (member_of_dvd perf pp pd) pne
  have pos := exponent_pos_of_dvd perf pp pd
  refine ⟨pp.two_le, ?_, by simp, Or.inr even⟩
  obtain ⟨k, hk⟩ := even
  change 2 ≤ n.factorization p
  omega

private theorem fitted_five {n : ℕ} (he : n.factorization 5 = 1) :
    (Row.mk 5 1 true).Fits n.factorization :=
  fitted_fixed (by decide) he (Or.inl rfl)

private theorem five_once_general {n a q : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (e3 : n.factorization 3 = a) (e5 : n.factorization 5 = 1) (he : Even a)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (qp : q.Prime) (qlo : 11 ≤ q) (qd : q ∣ n)
    (checked : Closed q [⟨3,a,true⟩,⟨5,1,true⟩,⟨q,2,false⟩] 11) : False := by
  apply upper_model perf odd card e5 _ _ _ _ _ _ checked
  · simp [show 3 ≠ q by omega, show 5 ≠ q by omega]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact member_of_dvd perf Nat.prime_three d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf qp qd
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact fitted_fixed (by decide) e3 (Or.inr he)
    · exact fitted_five e5
    · exact fitted_even perf odd qp qd (by omega) e5
  · simp
  · simp
  · intro p hp hnew
    apply lower_floor odd no7 hp
    · exact fun h => hnew (by simp [h])
    · exact fun h => hnew (by simp [h])

private theorem eleven_once_general {n a q : ℕ} {extra : List Row}
    (odd : Odd n) (perf : Nat.Perfect n) (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (e3 : n.factorization 3 = 4) (e5 : n.factorization 5 = 1)
    (e11 : n.factorization 11 = a) (he : Even a)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d11 : 11 ∣ n)
    (qp : q.Prime) (qd : q ∣ n) (qlo : 13 ≤ q)
    (extraNodup : (extra.map Row.prime).Nodup)
    (extraPrime : ∀ r ∈ extra, r.prime ∈ n.primeFactors)
    (extraFits : ∀ r ∈ extra, r.Fits n.factorization)
    (extraFresh : ∀ p ∈ extra.map Row.prime, p ∉ [3,5,11,q])
    (checked : Closed q (⟨3,4,true⟩ :: ⟨5,1,true⟩ :: ⟨11,a,true⟩ ::
      ⟨q,2,false⟩ :: extra) 13) : False := by
  apply upper_model perf odd card e5 _ _ _ _ _ _ checked
  · have ne3 : 3 ∉ extra.map Row.prime := fun h => extraFresh 3 h (by simp)
    have ne5 : 5 ∉ extra.map Row.prime := fun h => extraFresh 5 h (by simp)
    have ne11 : 11 ∉ extra.map Row.prime := fun h => extraFresh 11 h (by simp)
    have neq : q ∉ extra.map Row.prime := fun h => extraFresh q h (by simp)
    simp [ne3, ne5, ne11, neq, extraNodup, show 3 ≠ q by omega, show 5 ≠ q by omega,
      show 11 ≠ q by omega]
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | hh
    · exact member_of_dvd perf Nat.prime_three d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide : Nat.Prime 11) d11
    · exact member_of_dvd perf qp qd
    · exact extraPrime _ hh
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | hh
    · exact fitted_fixed (by decide) e3 (Or.inr (by decide))
    · exact fitted_five e5
    · exact fitted_fixed (by decide) e11 (Or.inr he)
    · exact fitted_even perf odd qp qd (by omega) e5
    · exact extraFits _ hh
  · simp
  · simp
  · intro p hp hnew
    have h := lower_floor odd no7 hp (fun h => hnew (by simp [h])) (fun h => hnew (by simp [h]))
    have pne : p ≠ 11 := fun h => hnew (by simp [h])
    have p12 : p ≠ 12 := fun h => (by decide : ¬ Nat.Prime 12) (h ▸ Nat.prime_of_mem_primeFactors hp)
    omega

private theorem eliminate_eleven {n a q : ℕ} {extra : List Row}
    (odd : Odd n) (perf : Nat.Perfect n) (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (e3 : n.factorization 3 = 4) (e5 : n.factorization 5 = 1)
    (e11 : n.factorization 11 = a) (he : Even a) (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d11 : 11 ∣ n)
    (qp : q.Prime) (qlo : 13 ≤ q) (qd : q ∣ geom 11 a)
    (extraNodup : (extra.map Row.prime).Nodup)
    (extraGeoms : ∀ r ∈ extra, r.prime.Prime ∧ 13 ≤ r.prime ∧ r.prime ∣ geom 11 a ∧
      r.exp = 2 ∧ r.fixed = false)
    (extraFresh : ∀ p ∈ extra.map Row.prime, p ∉ [3,5,11,q])
    (checked : Closed q (⟨3,4,true⟩ :: ⟨5,1,true⟩ :: ⟨11,a,true⟩ ::
      ⟨q,2,false⟩ :: extra) 13) : False := by
  have h11 := member_of_dvd perf (by decide : Nat.Prime 11) d11
  have hd := forced perf h11 qp (by omega) e11 qd
  have aux (r : Row) (hr : r ∈ extra) : r.prime ∣ n := by
    obtain ⟨pr, lo, dvd, _, _⟩ := extraGeoms r hr
    exact forced perf h11 pr (by omega) e11 dvd
  apply eleven_once_general odd perf no7 card e3 e5 e11 he d3 d5 d11 qp hd qlo extraNodup
    (fun r hr => member_of_dvd perf (extraGeoms r hr).1 (aux r hr)) _ extraFresh checked
  intro r hr
  obtain ⟨pr, lo, _, exp, fix⟩ := extraGeoms r hr
  have hfit := fitted_even perf odd pr (aux r hr) (by omega) e5
  cases r
  simp_all

private theorem exponents_224 {n : ℕ} (perf : Nat.Perfect n)
    (h3 : 2 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d11 : 11 ∣ n) (d13 : 13 ∣ n) : False := by
  have h11 := exponent_pos_of_dvd perf (by decide : Nat.Prime 11) d11
  have h13 := exponent_pos_of_dvd perf (by decide : Nat.Prime 13) d13
  let s : Finset ℕ := {3,5,11,13}
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact member_of_dvd perf (by decide) d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide : Nat.Prime 11) d11
    · exact member_of_dvd perf (by decide) d13
  have h := ratio_subset perf sub (fun p => if p = 3 ∨ p = 5 then 2 else 1) (by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega)
  have hbad : 2 < ∏ p ∈ s, primeRatio p (if p = 3 ∨ p = 5 then 2 else 1) := by
    dsimp [s]
    norm_num [Finset.prod_insert, primeRatio]
  exact (not_lt_of_ge h) hbad

private theorem exponents_421 {n : ℕ} (perf : Nat.Perfect n)
    (h3 : 4 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d11 : 11 ∣ n) : False := by
  have h11 := exponent_pos_of_dvd perf (by decide : Nat.Prime 11) d11
  let s : Finset ℕ := {3,5,11}
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl
    · exact member_of_dvd perf (by decide) d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide : Nat.Prime 11) d11
  have h := ratio_subset perf sub (fun p => if p = 3 then 4 else if p = 5 then 2 else 1) (by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl <;> simp <;> omega)
  have hbad : 2 < ∏ p ∈ s, primeRatio p (if p = 3 then 4 else if p = 5 then 2 else 1) := by
    dsimp [s]
    norm_num [Finset.prod_insert, primeRatio]
  exact (not_lt_of_ge h) hbad

private theorem exponents_2222 {n : ℕ} (perf : Nat.Perfect n)
    (h3 : 2 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (h13 : 2 ≤ n.factorization 13) (h31 : 2 ≤ n.factorization 31)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d13 : 13 ∣ n) (d31 : 31 ∣ n) : False := by
  let s : Finset ℕ := {3,5,13,31}
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact member_of_dvd perf (by decide) d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide) d13
    · exact member_of_dvd perf (by decide) d31
  have h := ratio_subset perf sub (fun _ => 2) (by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hbad : 2 < ∏ p ∈ s, primeRatio p 2 := by
    dsimp [s]
    norm_num [Finset.prod_insert, primeRatio]
  exact (not_lt_of_ge h) hbad

private theorem exponent_two_five {n : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d13 : 13 ∣ n) (no7 : ¬ 7 ∣ n)
    (e3 : n.factorization 3 = 2) (e5 : n.factorization 5 = 2) : False := by
  have p13 : Nat.Prime 13 := by decide
  have p31 : Nat.Prime 31 := by decide
  have d31 := forced perf (member_of_dvd perf (by decide : Nat.Prime 5) d5)
    p31 (by decide) e5 (by decide +kernel)
  have pos13 := exponent_pos_of_dvd perf p13 d13
  have pos31 := exponent_pos_of_dvd perf p31 d31
  have even31 := even_prime_exp (p := 31) perf odd (by decide)
  have h31 : 2 ≤ n.factorization 31 := by
    obtain ⟨k, hk⟩ := even31
    omega
  by_cases e13 : n.factorization 13 = 1
  · exact no7 (forced perf (member_of_dvd perf p13 d13)
      (by decide : Nat.Prime 7) (by decide) e13 (by decide +kernel))
  · exact exponents_2222 perf (by omega) (by omega) (by omega) h31 d3 d5 d13 d31

private theorem exponents_621 {n : ℕ} (perf : Nat.Perfect n)
    (h3 : 6 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d13 : 13 ∣ n) : False := by
  have h13 := exponent_pos_of_dvd perf (by decide : Nat.Prime 13) d13
  let s : Finset ℕ := {3,5,13}
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl
    · exact member_of_dvd perf (by decide) d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide) d13
  have h := ratio_subset perf sub (fun p => if p = 3 then 6 else if p = 5 then 2 else 1) (by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl <;> simp <;> omega)
  have hbad : 2 < ∏ p ∈ s, primeRatio p (if p = 3 then 6 else if p = 5 then 2 else 1) := by
    dsimp [s]
    norm_num [Finset.prod_insert, primeRatio]
  exact (not_lt_of_ge h) hbad

private theorem five_once_two_forced {n a q r : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (e3 : n.factorization 3 = a) (e5 : n.factorization 5 = 1) (he : Even a)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (qp : q.Prime) (qlo : 11 ≤ q) (qd : q ∣ n)
    (rp : r.Prime) (rlo : 11 ≤ r) (rd : r ∣ n) (qne : q ≠ r)
    (checked : Closed q [⟨3,a,true⟩,⟨5,1,true⟩,⟨q,2,false⟩,⟨r,2,false⟩] 11) : False := by
  apply upper_model perf odd card e5 _ _ _ _ _ _ checked
  · simp [show 3 ≠ q by omega, show 5 ≠ q by omega, show 3 ≠ r by omega, show 5 ≠ r by omega, qne]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact member_of_dvd perf Nat.prime_three d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf qp qd
    · exact member_of_dvd perf rp rd
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact fitted_fixed (by decide) e3 (Or.inr he)
    · exact fitted_five e5
    · exact fitted_even perf odd qp qd (by omega) e5
    · exact fitted_even perf odd rp rd (by omega) e5
  · simp
  · simp
  · intro p hp hnew
    apply lower_floor odd no7 hp
    · exact fun h => hnew (by simp [h])
    · exact fun h => hnew (by simp [h])

set_option maxRecDepth 50000 in
private theorem prime_big : Nat.Prime 3158528101 := by norm_num

private theorem low_eleven {n : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (e3 : n.factorization 3 = 4) (e5 : n.factorization 5 = 1)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d11 : 11 ∣ n) :
    16 ≤ n.factorization 11 := by
  have even := even_prime_exp (p := 11) perf odd (by decide)
  have pos := exponent_pos_of_dvd perf (by decide : Nat.Prime 11) d11
  have hm := member_of_dvd perf (by decide : Nat.Prime 11) d11
  by_contra! h
  have cases : n.factorization 11 = 2 ∨ n.factorization 11 = 4 ∨ n.factorization 11 = 6 ∨
      n.factorization 11 = 8 ∨ n.factorization 11 = 10 ∨ n.factorization 11 = 12 ∨
      n.factorization 11 = 14 := by
    obtain ⟨k, hk⟩ := even
    omega
  rcases cases with e | e | e | e | e | e | e
  · exact no7 (forced perf hm (by decide : Nat.Prime 7) (by decide) e (by decide +kernel))
  · exact eliminate_eleven odd perf no7 card e3 e5 e (by decide) d3 d5 d11
      (by norm_num : Nat.Prime 3221) (by decide) (by decide +kernel)
      (by simp) (by simp) (by simp) checked_eleven_4
  · refine eliminate_eleven odd perf no7 card e3 e5 e (by decide) d3 d5 d11
      (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel)
      (by decide) ?_ (by decide) checked_eleven_6
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    norm_num [geom, Finset.sum_range_succ]
  · exact no7 (forced perf hm (by decide : Nat.Prime 7) (by decide) e (by decide +kernel))
  · refine eliminate_eleven odd perf no7 card e3 e5 e (by decide) d3 d5 d11
      (by norm_num : Nat.Prime 15797) (by decide) (by decide +kernel)
      (by decide) ?_ (by decide) checked_eleven_10
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    refine ⟨(by norm_num : Nat.Prime 1806113), by decide, by decide +kernel, rfl, rfl⟩
  · refine eliminate_eleven odd perf no7 card e3 e5 e (by decide) d3 d5 d11
      (by norm_num : Nat.Prime 1093) (by decide) (by decide +kernel)
      (by decide) ?_ (by decide) checked_eleven_12
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    refine ⟨prime_big, by decide, by decide +kernel, rfl, rfl⟩
  · exact no7 (forced perf hm (by decide : Nat.Prime 7) (by decide) e (by decide +kernel))

private theorem second_three {n : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (e3 : n.factorization 3 = 2) :
    6 ≤ n.factorization 5 ∧ 13 ∣ n ∧ ¬ 11 ∣ n := by
  have h3 := member_of_dvd perf Nat.prime_three d3
  have h5 := member_of_dvd perf (by decide : Nat.Prime 5) d5
  have p13 : Nat.Prime 13 := by decide
  have d13 := forced perf h3 p13 (by decide) e3 (by decide +kernel)
  have pos := exponent_pos_of_dvd perf (by decide : Nat.Prime 5) d5
  have h6 : 6 ≤ n.factorization 5 := by
    by_contra! small
    have cases : n.factorization 5 = 1 ∨ n.factorization 5 = 2 ∨ n.factorization 5 = 3 ∨
        n.factorization 5 = 4 ∨ n.factorization 5 = 5 := by omega
    rcases cases with e | e | e | e | e
    · exact five_once_general odd perf no7 card e3 e (by decide) d3 d5
        p13 (by decide) d13 checked_case_13
    · exact exponent_two_five perf odd d3 d5 d13 no7 e3 e
    · apply four_geom_impossible perf odd h5
      rw [e]
      decide +kernel
    · have d11 := forced perf h5 (by decide : Nat.Prime 11) (by decide) e (by decide +kernel)
      exact exponents_224 perf (by omega) (by omega) d3 d5 d11 d13
    · exact no7 (forced perf h5 (by decide : Nat.Prime 7) (by decide) e (by decide +kernel))
  exact ⟨h6, d13, fun d11 => exponents_224 perf (by omega) (by omega) d3 d5 d11 d13⟩

private theorem eighth_three {n : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (e3 : n.factorization 3 = 8) : False := by
  have h3 := member_of_dvd perf Nat.prime_three d3
  have p13 : Nat.Prime 13 := by decide
  have d13 := forced perf h3 p13 (by decide) e3 (by decide +kernel)
  have pos := exponent_pos_of_dvd perf (by decide : Nat.Prime 5) d5
  by_cases e5 : n.factorization 5 = 1
  · have p757 : Nat.Prime 757 := by norm_num
    have d757 := forced perf h3 p757 (by decide) e3 (by decide +kernel)
    exact five_once_two_forced odd perf no7 card e3 e5 (by decide) d3 d5
      p13 (by decide) d13 p757 (by decide) d757 (by decide) checked_more_three_8
  · exact exponents_621 perf (by omega) (by omega) d3 d5 d13

private theorem singleton_five_large_three {n : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (e5 : n.factorization 5 = 1)
    (low : 10 ≤ n.factorization 3) : 14 ≤ n.factorization 3 := by
  have h3 := member_of_dvd perf Nat.prime_three d3
  have even := even_prime_exp (p := 3) perf odd (by decide)
  by_contra! h
  have cases : n.factorization 3 = 10 ∨ n.factorization 3 = 12 := by
    obtain ⟨k, hk⟩ := even
    omega
  rcases cases with e | e
  · have p23 : Nat.Prime 23 := by decide
    have p3851 : Nat.Prime 3851 := by norm_num
    have d23 := forced perf h3 p23 (by decide) e (by decide +kernel)
    have d3851 := forced perf h3 p3851 (by decide) e (by decide +kernel)
    exact five_once_two_forced odd perf no7 card e e5 (by decide) d3 d5
      p23 (by decide) d23 p3851 (by decide) d3851 (by decide) checked_more_three_10
  · have pp : Nat.Prime 797161 := by norm_num
    have pd := forced perf h3 pp (by decide) e (by decide +kernel)
    exact five_once_general odd perf no7 card e e5 (by decide) d3 d5
      pp (by decide) pd checked_more_three_12


private theorem fourth_three {n : ℕ} (odd : Odd n) (perf : Nat.Perfect n)
    (no7 : ¬ 7 ∣ n) (card : n.primeFactors.card = 6)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (e3 : n.factorization 3 = 4) : False := by
  have d11 := forced perf (member_of_dvd perf Nat.prime_three d3)
    (by decide : Nat.Prime 11) (by decide) e3 (by decide +kernel)
  have pos5 := exponent_pos_of_dvd perf (by decide : Nat.Prime 5) d5
  have e5 : n.factorization 5 = 1 := by
    by_contra ne
    exact exponents_421 perf (by omega) (by omega) d3 d5 d11
  have lo := low_eleven odd perf no7 card e3 e5 d3 d5 d11
  apply upper_model perf odd card e5 _ _ _ _ _ _ checked_high_eleven
  · decide
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact member_of_dvd perf Nat.prime_three d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide) d11
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact fitted_fixed (by decide) e3 (Or.inr (by decide))
    · exact fitted_five e5
    · exact ⟨by decide, lo, by simp, Or.inr (even_prime_exp (p := 11) perf odd (by decide))⟩
  · decide
  · decide
  · intro p hp hnew
    have h := lower_floor odd no7 hp (fun h => hnew (by simp [h])) (fun h => hnew (by simp [h]))
    have pne : p ≠ 11 := fun h => hnew (by simp [h])
    have p12 : p ≠ 12 := fun h => (by decide : ¬ Nat.Prime 12) (h ▸ Nat.prime_of_mem_primeFactors hp)
    omega

end SixPrimeBounds

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1

open SixPrimeBounds

-- The exponents of three, five and eleven in the four remaining cases.
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n →
    n.factorization 3 = 2 → 6 ≤ n.factorization 5 → 13 ∣ n → ¬ 11 ∣ n → ¬ Nat.Perfect n

def H2 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n →
    n.factorization 3 = 6 → 2 ≤ n.factorization 5 → 1093 ∣ n →
    ¬ 11 ∣ n → ¬ 13 ∣ n → ¬ Nat.Perfect n

def H3 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n →
    10 ≤ n.factorization 3 → Even (n.factorization 3) → 5 ∣ n →
    (n.factorization 5 = 1 → 14 ≤ n.factorization 3) → ¬ Nat.Perfect n

theorem main : H1 → H2 → H3 → OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 n odd d9 d5 no7 card perf
  have d3 : 3 ∣ n := (by decide : 3 ∣ 9).trans d9
  have mem3 := member_of_dvd perf Nat.prime_three d3
  have p5 : Nat.Prime 5 := by decide
  have pos5 := exponent_pos_of_dvd perf p5 d5
  have lo3 := (Nat.prime_three.pow_dvd_iff_le_factorization perf.2.ne').mp (show 3^2 ∣ n from d9)
  have even := even_prime_exp (p := 3) perf odd (by decide)
  by_cases e2 : n.factorization 3 = 2
  · obtain ⟨hl, d13, no11⟩ := second_three odd perf no7 card d3 d5 e2
    exact h1 n odd card no7 e2 hl d13 no11 perf
  by_cases e4 : n.factorization 3 = 4
  · exact fourth_three odd perf no7 card d3 d5 e4
  by_cases e6 : n.factorization 3 = 6
  · have p1093 : Nat.Prime 1093 := by norm_num
    have d1093 := forced perf mem3 p1093 (by decide) e6 (by decide +kernel)
    by_cases e5 : n.factorization 5 = 1
    · exact five_once_general odd perf no7 card e6 e5 (by decide) d3 d5 p1093
        (by decide) d1093 checked_case_1093
    · have no11 : ¬ 11 ∣ n := fun d11 => exponents_421 perf (by omega) (by omega) d3 d5 d11
      have no13 : ¬ 13 ∣ n := fun d13 => exponents_621 perf (by omega) (by omega) d3 d5 d13
      exact h2 n odd card no7 e6 (by omega) d1093 no11 no13 perf
  by_cases e8 : n.factorization 3 = 8
  · exact eighth_three odd perf no7 card d3 d5 e8
  have lo : 10 ≤ n.factorization 3 := by
    obtain ⟨k, hk⟩ := even
    omega
  exact h3 n odd card no7 lo even d5
    (fun e5 => singleton_five_large_three odd perf no7 card d3 d5 e5 lo) perf

end OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1
