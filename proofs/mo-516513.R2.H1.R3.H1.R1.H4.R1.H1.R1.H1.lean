import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace SixPrimeChains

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

private def geom (p e : ℕ) : ℕ := ∑ i ∈ range (e+1), p^i

private def SupportClosed (f : ℕ → ℕ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ geom p (f p) → q ∈ ps

private theorem SupportClosed.perm {f : ℕ → ℕ} {ps qs : List ℕ}
    (h : SupportClosed f ps) (perm : ps.Perm qs) : SupportClosed f qs := by
  intro p hp q qp ne2 hd
  exact perm.subset (h p (perm.symm.subset hp) q qp ne2 hd)

private structure Model (skip : ℕ) (f : ℕ → ℕ) (rs : List Row) (lo : ℕ) (ps : List ℕ) : Prop where
  rows : ∀ r ∈ rs, r.Fits f
  remain : ∀ p ∈ ps, GoodPrime f skip lo p
  sorted : ps.Pairwise (· < ·)
  length : rs.length + ps.length = 6
  value : knownRatio f rs * tailRatio f ps = 2
  support : SupportClosed f (rs.map Row.prime ++ ps)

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
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, hle, fun _ => eq, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
    · simpa [List.map_append] using m.support
  · apply higher f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, nextExp_le hf he hle ne, by simp, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
    · simpa [List.map_append] using m.support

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
      refine ⟨?_, ?_, ordered, ?_, ?_, ?_⟩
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
      · simpa [List.map_append, List.append_assoc] using m.support
  · apply miss f ps
    refine ⟨m.rows, ?_, m.sorted, m.length, m.value, m.support⟩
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
  refine ⟨m.rows, ?_, m.sorted, m.length, m.value, m.support⟩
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


private def forcedPrimes : List ℕ :=
  [7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 127, 131, 139, 149, 157, 167, 179, 181, 199, 211, 227, 229, 239, 241, 269, 283, 307, 317, 331, 347, 353, 359, 373, 379, 389, 409, 439, 449, 499, 619, 691, 727, 751, 811, 829, 877, 911, 937, 967, 971, 1009, 1171, 1279, 1367, 1429, 1801, 2029, 2089, 2137, 3169, 3541, 3571, 5113, 5419, 8011, 8269, 10303, 11197, 11287, 13267, 19531, 28057, 30941, 158071, 1886503]

private def primeCheck (q : ℕ) : Bool := decide (q ∈ forcedPrimes)

set_option maxRecDepth 5000 in
private theorem primeCheck_sound {q : ℕ} (h : primeCheck q = true) : q.Prime := by
  have hm : q ∈ forcedPrimes := of_decide_eq_true h
  simp only [forcedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private theorem force_prime {rs : List Row} {r : Row} {skip lo q : ℕ}
    (hr : r ∈ rs) (fixed : r.fixed = true) (qp : q.Prime) (ne2 : q ≠ 2)
    (fresh : q ∉ rs.map Row.prime) (hd : q ∣ geom r.prime r.exp)
    (later : ¬ (q < lo ∨ 6 ≤ rs.length) → Closed skip (rs ++ [⟨q,firstExp q,false⟩]) lo) :
    Closed skip rs lo := by
  intro f ps m
  have hrEq := (m.rows r hr).2.2.1 fixed
  have seen : q ∈ ps := by
    have link := m.support r.prime (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r,hr,rfl⟩)))
      q qp ne2 (by simpa [hrEq] using hd)
    exact (List.mem_append.mp link).resolve_left fresh
  have qgood := m.remain q seen
  have hp : ¬ (q < lo ∨ 6 ≤ rs.length) := by
    have qlo := qgood.2.2.2.1
    have plen := List.length_pos_of_mem seen
    have ml := m.length
    omega
  apply later hp f (ps.erase q)
  have perm := List.perm_cons_erase seen
  refine ⟨?_, ?_, m.sorted.erase _, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact m.rows t ht
    · exact ⟨qp.two_le, firstExp_le qgood.2.2.2.2.1 qgood.2.2.2.2.2, by simp, qgood.2.2.2.2.2⟩
  · exact fun p hp => m.remain p (List.erase_subset hp)
  · have len := perm.length_eq
    simp only [List.length_cons] at len
    have ml := m.length
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have prod := (perm.map (fun p => primeRatio p (f p))).prod_eq
    simp only [List.map_cons, List.prod_cons] at prod
    simpa [knownRatio, tailRatio, List.map_append, mul_assoc, ← prod] using m.value
  · simpa [List.map_append, List.append_assoc] using m.support.perm (perm.append_left (rs.map Row.prime))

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
  | force (index q : ℕ) (later : Tree)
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
  | .force i q later, rs, p =>
      if hi : i < rs.length then
        let r := rs[i]
        decide (r.fixed = true ∧ q ≠ 2 ∧ q ∉ rs.map Row.prime ∧ geom r.prime r.exp % q = 0) &&
        primeCheck q &&
        (decide (q < p ∨ 6 ≤ rs.length) ||
          check skip hyp later (rs ++ [⟨q,firstExp q,false⟩]) p)
      else false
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
  | force i q later ih =>
    simp only [check] at verified
    split at verified
    next hi =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at verified
      obtain ⟨⟨⟨fixed, ne2, fresh, hd⟩, prime⟩, later⟩ := verified
      exact force_prime (List.getElem_mem hi) fixed (primeCheck_sound prime) ne2 fresh
        (Nat.dvd_of_mod_eq_zero hd) (fun h => ih (later.resolve_left h))
    next _ => simp at verified
  | assume i =>
    exact assumptions _ (List.mem_of_getElem? (of_decide_eq_true verified))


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
  refine ⟨fits, ?_, List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _), ?_, ?_, ?_⟩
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

  · have contains (p : ℕ) : p ∈ rs.map Row.prime ++ ps ↔ p ∈ n.primeFactors := by
      rw [List.mem_append]
      constructor
      · rintro (hk | hr)
        · exact sub (List.mem_toFinset.mpr hk)
        · have hh : p ∈ rest := by simpa [ps] using hr
          exact (Finset.mem_sdiff.mp hh).1
      · intro hp
        by_cases hk : p ∈ known
        · exact Or.inl (List.mem_toFinset.mp hk)
        · have hh : p ∈ rest := Finset.mem_sdiff.mpr ⟨hp, hk⟩
          exact Or.inr (by simpa [ps] using hh)
    intro p hp q qp ne2 hd
    exact (contains q).2 (member_of_dvd perf qp
      (factor_from_geom perf ((contains p).1 hp) qp ne2 hd))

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
private theorem checked1 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩, ⟨167,2,false⟩] 6379 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.force 1 19 (.above)) (.raise 6391 6397 [7, 2, 3, 2, 5, 2] (.exp 4 (.force 4 28057 (.tooSmall)) (.raise 6400 6421 [2, 37, 2, 19, 2, 3, 2, 43, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked2 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩, ⟨227,2,false⟩] 229 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 572 577 [2, 3, 2, 5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked3 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩] 293 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 363 367 [3, 2, 5, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 345 347 [3, 2] (.tooSmall)) (.prime 313 [2] (.raise 340 347 [2, 11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 336 337 [2] (.exp 4 (.force 4 157 (.above)) (.raise 338 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 332 337 [2, 3, 2, 5, 2] (.tooSmall)) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked4 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩] 229 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩],293)]) ?_ (tree := (.prime 233 [2, 3, 2] (.raise 554 557 [2, 3, 2] (.exp 4 (.force 4 23 (.above)) (.raise 560 563 [2, 3, 2] (.tooSmall)))) (.prime 239 [2, 5, 2, 3, 2] (.raise 532 541 [2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 241 [2] (.raise 508 509 [2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 495 499 [3, 2, 7, 2] (.exp 4 (.force 4 11 (.above)) (.prime 503 [2, 3, 2] (.above) (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 461 461 [] (.prime 463 [2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))) (.prime 263 [2, 7, 2, 3, 2] (.raise 439 439 [] (.exp 4 (.force 4 43 (.above)) (.raise 442 443 [2] (.tooSmall)))) (.prime 269 [2, 5, 2, 3, 2] (.raise 425 431 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 271 [2] (.raise 408 409 [2] (.exp 4 (.tooSmall) (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 277 [2, 3, 2, 5, 2] (.raise 406 409 [2, 11, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 391 397 [17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 283 [2] (.raise 383 383 [] (.exp 4 (.force 4 47 (.above)) (.raise 385 389 [5, 2, 3, 2] (.tooSmall)))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 381 383 [3, 2] (.tooSmall)) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked3
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked5 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩] 173 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩, ⟨227,2,false⟩],229), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩],229)]) ?_ (tree := (.prime 179 [2, 5, 2, 3, 2] (.raise 2506 2521 [2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.exp 4 (.force 4 29 (.above)) (.raise 2734 2741 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 181 [2] (.raise 1784 1787 [2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 1531 1531 [] (.exp 4 (.force 4 7 (.above)) (.raise 1606 1607 [2] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 79 (.above)) (.exp 1 (.force 1 11 (.above)) (.raise 1608 1609 [2] (.tooSmall)))))))) (.prime 193 [2] (.raise 1095 1097 [3, 2] (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 1006 1009 [2, 19, 2] (.exp 4 (.force 4 97 (.above)) (.raise 1033 1033 [] (.exp 4 (.force 4 7 (.above)) (.raise 1034 1039 [2, 3, 2, 17, 2] (.tooSmall)))))) (.prime 199 [2] (.raise 910 911 [2] (.exp 4 (.force 4 11 (.above)) (.raise 932 937 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 889 907 [7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 708 709 [2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 600 601 [2] (.tooSmall)) (.prime 229 [2] (.assume 0) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked2
    · exact checked4
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked6 : Closed 13 [⟨3,2,true⟩, ⟨5,12,true⟩, ⟨13,8,false⟩, ⟨47,6,false⟩, ⟨1373,3,false⟩] 746483 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 746497 [2, 5, 2, 3, 2, 29, 2, 19, 2, 3, 2, 5, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746503 [2, 3, 2, 7, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746507 [2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746509 [2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746531 [2, 3, 2, 137, 2, 5, 2, 3, 2, 683, 2, 17, 2, 3, 2, 5, 2, 59, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.exp 2 (.force 2 7 (.above)) (.above))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked7 : Closed 13 [⟨3,2,true⟩, ⟨5,16,false⟩, ⟨13,10,false⟩, ⟨47,6,false⟩, ⟨1373,3,false⟩, ⟨746969,1,false⟩] 746981 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.force 3 43 (.above)) (.exp 5 (.force 5 7 (.above)) (.exp 1 (.force 1 409 (.above)) (.exp 2 (.force 2 23 (.above)) (.above)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked8 : Closed 13 [⟨3,2,true⟩, ⟨5,13,false⟩, ⟨13,8,false⟩, ⟨47,6,false⟩, ⟨1373,2,false⟩] 746243 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,16,false⟩, ⟨13,10,false⟩, ⟨47,6,false⟩, ⟨1373,3,false⟩, ⟨746969,1,false⟩],746981)]) ?_ (tree := (.raise 746608 746653 [2, 43, 2, 53, 2, 3, 2, 5, 2, 281, 2, 3, 2, 89, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2, 127, 2, 5, 2, 3, 2, 149, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (.exp 4 (.force 4 1886503 (.tooSmall)) (.raise 746824 746839 [2, 5, 2, 17, 2, 3, 2, 131, 2, 19, 2, 3, 2, 7, 2] (.exp 1 (.force 1 29 (.above)) (.raise 746897 746899 [41, 2] (.prime 746903 [2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746939 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 83, 2, 3, 2, 7, 2, 431, 2, 3, 2, 733, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746951 [2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746957 [2, 29, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.exp 1 (.force 1 11 (.above)) (.above))) (.prime 746959 [2] (.exp 2 (.force 2 61 (.above)) (.exp 1 (.force 1 11 (.above)) (.above))) (.prime 746969 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.exp 1 (.force 1 11 (.above)) (.above))) (.prime 746981 [2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.exp 1 (.force 1 11 (.above)) (.exp 1 (.above) (.exp 2 (.force 2 7 (.above)) (.assume 0))))) (.tooSmall)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked7
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked9 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1373,2,false⟩] 724721 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,12,true⟩, ⟨13,8,false⟩, ⟨47,6,false⟩, ⟨1373,3,false⟩],746483), ([⟨3,2,true⟩, ⟨5,13,false⟩, ⟨13,8,false⟩, ⟨47,6,false⟩, ⟨1373,2,false⟩],746243)]) ?_ (tree := (.raise 733394 733399 [2, 3, 2, 7, 2] (.exp 2 (.exp 1 (.above) (.raise 735161 735169 [7, 2, 11, 2, 3, 2, 19, 2] (.exp 3 (.force 3 11 (.above)) (.raise 737524 737531 [2, 5, 2, 7, 2, 3, 2] (.exp 1 (.exp 4 (.force 4 1886503 (.tooSmall)) (.raise 737734 737747 [2, 5, 2, 7, 2, 3, 2, 313, 2, 37, 2, 3, 2] (.tooSmall))) (.raise 737881 737887 [859, 2, 3, 2, 5, 2] (.exp 4 (.force 4 1886503 (.tooSmall)) (.raise 738091 738107 [199, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, 73, 2, 3, 2] (.exp 1 (.force 1 29 (.above)) (.raise 738162 738163 [2] (.prime 738173 [2, 3, 2, 373, 2, 19, 2, 3, 2] (.exp 1 (.force 1 11 (.above)) (.above)) (.prime 738197 [2, 5, 2, 3, 2, 13, 2, 43, 2, 3, 2, 5, 2, 37, 2, 3, 2, 17, 2, 107, 2, 3, 2] (.exp 1 (.force 1 11 (.above)) (.above)) (.tooSmall))))))))))))) (.raise 741393 741401 [3, 2, 5, 2, 263, 2, 3, 2] (.exp 1 (.above) (.raise 743199 743203 [3, 2, 113, 2] (.exp 3 (.force 3 11 (.above)) (.raise 745614 745621 [2, 5, 2, 3, 2, 7, 2] (.exp 2 (.above) (.raise 746243 746243 [] (.exp 1 (.exp 4 (.force 4 1886503 (.tooSmall)) (.raise 746458 746477 [2, 7, 2, 823, 2, 3, 2, 5, 2, 383, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.prime 746479 [2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 746483 [2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.assume 0))))) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked6
    · exact checked8
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked10 : Closed 13 [⟨3,2,true⟩, ⟨5,13,false⟩, ⟨13,8,false⟩, ⟨47,6,false⟩, ⟨1381,2,false⟩] 179807 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 179813 [2, 7, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.above)) (.prime 179819 [2, 5, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.above)) (.prime 179821 [2] (.exp 4 (.force 4 7 (.above)) (.exp 1 (.force 1 29 (.above)) (.above))) (.prime 179827 [2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.exp 1 (.force 1 29 (.above)) (.exp 2 (.force 2 61 (.above)) (.above)))) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked11 : Closed 13 [⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1409,1,true⟩] 48767 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 3 (.force 3 11 (.above)) (.raise 48778 48779 [2] (.tooSmall))) (.raise 48802 48809 [2, 37, 2, 5, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 48813 48817 [3, 2, 5, 2] (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked12 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1409,1,true⟩] 48809 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 1 (.above) (.raise 48814 48817 [2, 5, 2] (.exp 3 (.force 3 11 (.above)) (.raise 48825 48847 [3, 2, 157, 2, 11, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2] (.tooSmall))))) (.raise 48841 48847 [13, 2, 3, 2, 5, 2] (.exp 1 (.above) (.raise 48849 48857 [3, 2, 11, 2, 7, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 48860 48869 [2, 3, 2, 131, 2, 5, 2, 3, 2] (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked13 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1409,2,false⟩] 48767 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 49995 49999 [3, 2, 17, 2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.raise 50005 50021 [5, 2, 3, 2, 43, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall))) (.raise 50031 50033 [3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 50042 50047 [2, 3, 2, 5, 2] (.tooSmall))))) (.raise 50036 50047 [2, 3, 2, 11, 2, 163, 2, 3, 2, 5, 2] (.exp 2 (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.raise 50055 50069 [3, 2, 7, 2, 113, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)))) (.raise 50072 50077 [2, 3, 2, 5, 2] (.exp 1 (.above) (.raise 50081 50087 [61, 2, 11, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 50092 50093 [2] (.prime 50101 [2, 5, 2, 3, 2, 7, 2] (.exp 2 (.above) (.above)) (.tooSmall)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked14 : Closed 13 [⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,true⟩, ⟨47,6,false⟩, ⟨1429,2,false⟩] 33403 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 33409 [2, 3, 2, 11, 2] (.exp 4 (.force 4 751 (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked15 : Closed 13 [⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1447,2,false⟩] 25873 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.prime 25889 [2, 3, 2, 113, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall)) (.raise 25881 25889 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked16 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1447,2,false⟩] 25889 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.tooSmall) (.raise 25892 25903 [2, 3, 2, 5, 2, 19, 2, 3, 2, 59, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked17 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1459,2,false⟩] 22567 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.raise 22568 22571 [2, 3, 2] (.prime 22573 [2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.prime 22613 [2, 3, 2, 107, 2, 67, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 59, 2, 3, 2, 97, 2, 7, 2, 3, 2, 13, 2, 23, 2, 3, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.exp 5 (.force 5 11287 (.above)) (.exp 2 (.above) (.above))))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked18 : Closed 13 [⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,7,false⟩, ⟨47,4,false⟩, ⟨1487,2,false⟩] 17467 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 17470 17471 [2] (.prime 17477 [2, 101, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked19 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1487,2,false⟩] 17467 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 17470 17471 [2] (.exp 2 (.prime 17477 [2, 101, 2, 3, 2] (.exp 1 (.above) (.above)) (.tooSmall)) (.raise 17475 17477 [3, 2] (.prime 17483 [2, 7, 2, 3, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.exp 5 (.force 5 971 (.above)) (.above)))) (.tooSmall)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked20 : Closed 13 [⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,true⟩, ⟨47,4,false⟩, ⟨1523,2,false⟩] 13669 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 13679 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 5 (.force 5 1367 (.above)) (.exp 3 (.force 3 11 (.above)) (.above))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked21 : Closed 13 [⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,7,false⟩, ⟨47,4,false⟩, ⟨1523,2,false⟩] 13669 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 13671 13679 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked22 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1607,2,false⟩] 1609 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 9302 9311 [2, 3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked23 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,true⟩, ⟨47,4,false⟩, ⟨1621,2,false⟩, ⟨8861,1,true⟩] 8863 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 5 7 (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked24 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,true⟩, ⟨47,4,false⟩, ⟨1621,2,false⟩, ⟨8861,2,false⟩] 8863 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked25 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1693,2,false⟩] 7187 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.exp 2 (.prime 7193 [2, 7, 2, 3, 2] (.above) (.tooSmall)) (.raise 7188 7193 [2, 7, 2, 3, 2] (.tooSmall))) (.raise 7188 7193 [2, 7, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked26 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1811,2,false⟩] 1823 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 5629 5639 [13, 2, 3, 2, 43, 2, 5, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked27 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨2039,2,false⟩, ⟨4177,1,false⟩] 4201 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 2089 (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked28 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨2341,1,false⟩] 2347 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 3301 3301 [] (.exp 4 (.force 4 1171 (.above)) (.raise 3303 3307 [3, 2, 5, 2] (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked29 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨2549,2,false⟩] 2963 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 2969 [2, 5, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked30 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2687 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 2689 [2] (.raise 2795 2797 [5, 2] (.tooSmall)) (.prime 2693 [2, 3, 2] (.raise 2792 2797 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 2699 [2, 5, 2, 3, 2] (.raise 2788 2789 [2] (.exp 4 (.force 4 449 (.above)) (.prime 2791 [2] (.exp 5 (.force 5 31 (.above)) (.above)) (.tooSmall)))) (.prime 2707 [2, 37, 2, 3, 2, 5, 2] (.raise 2782 2789 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2711 [2, 3, 2] (.raise 2774 2777 [2, 3, 2] (.tooSmall)) (.prime 2713 [2] (.raise 2770 2777 [2, 17, 2, 47, 2, 3, 2] (.tooSmall)) (.prime 2719 [2, 3, 2, 11, 2] (.raise 2767 2767 [] (.exp 4 (.force 4 23 (.above)) (.raise 2768 2777 [2, 3, 2, 17, 2, 47, 2, 3, 2] (.tooSmall)))) (.prime 2729 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 2761 2767 [11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2731 [2] (.raise 2750 2753 [2, 3, 2] (.tooSmall)) (.prime 2741 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 2749 2749 [] (.prime 2753 [2, 3, 2] (.exp 5 (.force 5 11 (.above)) (.above)) (.tooSmall))) (.tooSmall)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked31 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2551 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2687)]) ?_ (tree := (.prime 2557 [2, 3, 2, 5, 2] (.raise 2959 2963 [11, 2, 3, 2] (.tooSmall)) (.prime 2579 [2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2] (.raise 2950 2953 [2, 13, 2] (.tooSmall)) (.prime 2591 [2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 2923 2927 [37, 2, 3, 2] (.tooSmall)) (.prime 2593 [2] (.raise 2907 2909 [3, 2] (.tooSmall)) (.prime 2609 [2, 3, 2, 7, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.raise 2904 2909 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 2617 [2, 7, 2, 3, 2, 5, 2] (.raise 2884 2887 [2, 5, 2] (.tooSmall)) (.prime 2621 [2, 3, 2] (.raise 2874 2879 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 2633 [2, 43, 2, 3, 2, 37, 2, 11, 2, 3, 2] (.raise 2869 2879 [19, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2647 [2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2] (.raise 2855 2857 [5, 2] (.exp 4 (.force 4 439 (.above)) (.prime 2861 [2, 3, 2] (.exp 5 (.force 5 1429 (.above)) (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.exp 1 (.above) (.above))))) (.tooSmall)))) (.prime 2657 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 2840 2843 [2, 3, 2] (.tooSmall)) (.prime 2659 [2] (.raise 2827 2833 [11, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 2663 [2, 3, 2] (.raise 2826 2833 [2, 11, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 2671 [2, 5, 2, 3, 2, 17, 2] (.raise 2822 2833 [2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 2677 [2, 3, 2, 5, 2] (.raise 2813 2819 [29, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2683 [2, 3, 2, 7, 2] (.raise 2805 2819 [3, 2, 7, 2, 53, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2687 [2, 3, 2] (.raise 2800 2801 [2] (.tooSmall)) (.assume 0)))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked30
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked32 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2447 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨2549,2,false⟩],2963), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2551)]) ?_ (tree := (.prime 2459 [2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 3113 3119 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2467 [2, 23, 2, 3, 2, 5, 2] (.raise 3094 3109 [2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 2473 [2, 3, 2, 7, 2] (.raise 3081 3083 [3, 2] (.tooSmall)) (.prime 2477 [2, 3, 2] (.raise 3070 3079 [2, 37, 2, 7, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 2503 [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (.raise 3064 3067 [2, 5, 2] (.tooSmall)) (.prime 2521 [2, 3, 2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 3027 3037 [3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2531 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 3000 3001 [2] (.exp 4 (.force 4 97 (.above)) (.prime 3011 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.exp 5 (.force 5 19 (.above)) (.above)) (.tooSmall)))) (.prime 2539 [2, 17, 2, 3, 2, 43, 2] (.raise 2987 2999 [29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2543 [2, 3, 2] (.raise 2976 2999 [2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2549 [2, 5, 2, 3, 2] (.raise 2970 2971 [2] (.prime 2999 [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2] (.exp 1 (.exp 2 (.tooSmall) (.exp 3 (.force 3 11 (.above)) (.exp 2 (.above) (.above)))) (.exp 2 (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.above))) (.tooSmall))) (.prime 2551 [2] (.raise 2961 2963 [3, 2] (.exp 4 (.force 4 17 (.above)) (.assume 0))) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked29
    · exact checked31
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked33 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2347 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2447)]) ?_ (tree := (.prime 2351 [2, 3, 2] (.raise 3292 3299 [2, 37, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2357 [2, 13, 2, 3, 2] (.raise 3284 3299 [2, 3, 2, 19, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2371 [2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2] (.raise 3270 3271 [2] (.exp 4 (.force 4 131 (.above)) (.raise 3272 3299 [2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 2377 [2, 3, 2, 5, 2] (.raise 3245 3251 [5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 2381 [2, 3, 2] (.raise 3232 3251 [2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 2383 [2] (.raise 3225 3229 [3, 2, 7, 2] (.tooSmall)) (.prime 2389 [2, 3, 2, 7, 2] (.raise 3223 3229 [11, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 2393 [2, 3, 2] (.raise 3210 3217 [2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2399 [2, 5, 2, 3, 2] (.raise 3203 3203 [] (.exp 4 (.force 4 7 (.above)) (.raise 3205 3209 [5, 2, 3, 2] (.tooSmall)))) (.prime 2411 [2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (.raise 3194 3203 [2, 3, 2, 23, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2417 [2, 19, 2, 3, 2] (.raise 3173 3181 [19, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 2423 [2, 41, 2, 3, 2] (.raise 3161 3163 [29, 2] (.exp 4 (.force 4 31 (.above)) (.prime 3167 [2, 3, 2] (.above) (.tooSmall)))) (.prime 2437 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 3153 3163 [3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.tooSmall)) (.prime 2441 [2, 3, 2] (.raise 3128 3137 [2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 2447 [2, 7, 2, 3, 2] (.raise 3121 3121 [] (.exp 4 (.force 4 11 (.above)) (.raise 3123 3137 [3, 2, 5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] (.tooSmall)))) (.assume 0))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked32
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked34 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2243 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨2341,1,false⟩],2347), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2347)]) ?_ (tree := (.prime 2251 [2, 5, 2, 3, 2, 13, 2] (.raise 3521 3527 [7, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 2267 [2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2] (.raise 3501 3511 [3, 2, 31, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 2269 [2] (.raise 3463 3463 [] (.prime 3467 [2, 3, 2] (.above) (.tooSmall))) (.prime 2273 [2, 3, 2] (.raise 3456 3457 [2] (.exp 4 (.force 4 227 (.above)) (.raise 3458 3461 [2, 3, 2] (.tooSmall)))) (.prime 2281 [2, 5, 2, 3, 2, 43, 2] (.raise 3447 3449 [3, 2] (.exp 4 (.force 4 379 (.above)) (.prime 3457 [2, 7, 2, 3, 2, 5, 2] (.exp 5 (.force 5 23 (.above)) (.above)) (.tooSmall)))) (.prime 2287 [2, 3, 2, 5, 2] (.raise 3429 3433 [3, 2, 47, 2] (.tooSmall)) (.prime 2293 [2, 3, 2, 29, 2] (.raise 3417 3433 [3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 47, 2] (.tooSmall)) (.prime 2297 [2, 3, 2] (.raise 3402 3407 [2, 41, 2, 3, 2] (.tooSmall)) (.prime 2309 [2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 3393 3407 [3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 2311 [2] (.raise 3367 3371 [7, 2, 3, 2] (.tooSmall)) (.prime 2333 [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2] (.raise 3365 3371 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2339 [2, 5, 2, 3, 2] (.raise 3317 3319 [31, 2] (.exp 4 (.force 4 389 (.above)) (.prime 3323 [2, 3, 2] (.above) (.tooSmall)))) (.prime 2341 [2] (.raise 3307 3307 [] (.prime 3313 [2, 3, 2, 7, 2] (.above) (.tooSmall))) (.prime 2347 [2, 3, 2, 5, 2] (.assume 0) (.assume 1)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked28
    · exact checked33
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked35 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2129 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2243)]) ?_ (tree := (.prime 2131 [2] (.raise 3840 3847 [2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2137 [2, 3, 2, 5, 2] (.raise 3837 3847 [3, 2, 11, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2141 [2, 3, 2] (.raise 3815 3821 [5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 2143 [2] (.raise 3802 3803 [2] (.exp 4 (.force 4 7 (.above)) (.raise 3805 3821 [5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 2153 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 3799 3803 [29, 2, 3, 2] (.tooSmall)) (.prime 2161 [2, 5, 2, 3, 2, 17, 2] (.raise 3765 3767 [3, 2] (.exp 4 (.force 4 359 (.above)) (.raise 3768 3769 [2] (.tooSmall)))) (.prime 2179 [2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 41, 2, 3, 2, 7, 2] (.raise 3741 3761 [3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 2203 [2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2] (.raise 3691 3691 [] (.prime 3697 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 2207 [2, 3, 2] (.raise 3624 3631 [2, 5, 2, 3, 2, 19, 2] (.tooSmall)) (.prime 2213 [2, 47, 2, 3, 2] (.raise 3613 3613 [] (.prime 3617 [2, 3, 2] (.exp 5 (.force 5 139 (.above)) (.above)) (.tooSmall))) (.prime 2221 [2, 5, 2, 3, 2, 7, 2] (.raise 3594 3607 [2, 5, 2, 3, 2, 59, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2237 [2, 3, 2, 5, 2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2] (.raise 3574 3581 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2239 [2] (.raise 3533 3533 [] (.exp 4 (.force 4 373 (.above)) (.raise 3535 3539 [5, 2, 3, 2] (.tooSmall)))) (.prime 2243 [2, 3, 2] (.raise 3530 3533 [2, 3, 2] (.tooSmall)) (.assume 0)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked34
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked36 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 2053 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2129)]) ?_ (tree := (.prime 2063 [2, 3, 2, 11, 2, 29, 2, 3, 2] (.raise 4115 4127 [5, 2, 23, 2, 3, 2, 13, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 2069 [2, 5, 2, 3, 2] (.raise 4079 4079 [] (.prime 4091 [2, 7, 2, 3, 2, 5, 2, 61, 2, 3, 2] (.above) (.tooSmall))) (.prime 2081 [2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.raise 4052 4057 [2, 3, 2, 5, 2] (.exp 4 (.force 4 23 (.above)) (.prime 4073 [2, 3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2] (.exp 5 (.force 5 2029 (.above)) (.exp 1 (.exp 2 (.tooSmall) (.exp 3 (.force 3 11 (.above)) (.above))) (.exp 2 (.exp 1 (.above) (.above)) (.above)))) (.tooSmall)))) (.prime 2083 [2] (.raise 4007 4007 [] (.exp 4 (.force 4 347 (.above)) (.raise 4011 4013 [3, 2] (.tooSmall)))) (.prime 2087 [2, 3, 2] (.raise 4003 4003 [] (.prime 4007 [2, 3, 2] (.above) (.tooSmall))) (.prime 2089 [2] (.raise 3989 3989 [] (.prime 4001 [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))) (.prime 2099 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 3978 3989 [2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 2111 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 3946 3947 [2] (.tooSmall)) (.prime 2113 [2] (.raise 3904 3907 [2, 5, 2] (.tooSmall)) (.prime 2129 [2, 3, 2, 29, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 3894 3907 [2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2] (.tooSmall)) (.assume 0)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked35
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked37 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1999 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨2039,2,false⟩, ⟨4177,1,false⟩],4201), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],2053)]) ?_ (tree := (.prime 2003 [2, 3, 2] (.raise 4355 4357 [5, 2] (.tooSmall)) (.prime 2011 [2, 5, 2, 3, 2, 7, 2] (.raise 4336 4337 [2] (.prime 4339 [2] (.exp 5 (.force 5 241 (.above)) (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.above)) (.above)) (.above))) (.tooSmall))) (.prime 2017 [2, 3, 2, 5, 2] (.raise 4299 4327 [3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 2027 [2, 3, 2, 43, 2, 7, 2, 3, 2] (.raise 4268 4271 [2, 3, 2] (.exp 4 (.force 4 1009 (.above)) (.raise 4272 4273 [2] (.prime 4283 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 5 (.force 5 2137 (.above)) (.exp 1 (.exp 2 (.tooSmall) (.above)) (.above))) (.tooSmall))))) (.prime 2029 [2] (.raise 4228 4229 [2] (.prime 4231 [2] (.exp 5 (.tooSmall) (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.above)))) (.tooSmall))) (.prime 2039 [2, 3, 2, 19, 2, 5, 2, 3, 2] (.raise 4215 4217 [3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 4219 4219 [] (.prime 4229 [2, 3, 2, 41, 2, 5, 2, 3, 2] (.above) (.tooSmall))))) (.prime 2053 [2, 13, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2] (.raise 4177 4177 [] (.prime 4201 [2, 3, 2, 37, 2, 47, 2, 3, 2, 53, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.assume 0) (.tooSmall))) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked27
    · exact checked36
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked38 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1901 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1999)]) ?_ (tree := (.prime 1907 [2, 11, 2, 3, 2] (.raise 4900 4903 [2, 13, 2] (.exp 4 (.force 4 317 (.above)) (.raise 4907 4909 [7, 2] (.tooSmall)))) (.prime 1913 [2, 23, 2, 3, 2] (.raise 4867 4871 [31, 2, 3, 2] (.tooSmall)) (.prime 1931 [2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.raise 4822 4831 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 1933 [2] (.raise 4718 4721 [2, 3, 2] (.tooSmall)) (.prime 1949 [2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2] (.raise 4700 4703 [2, 3, 2] (.exp 4 (.force 4 967 (.above)) (.raise 4706 4721 [2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 53, 2, 3, 2] (.tooSmall)))) (.prime 1951 [2] (.raise 4608 4621 [2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2] (.tooSmall)) (.prime 1973 [2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 4602 4603 [2] (.prime 4621 [2, 3, 2, 17, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2] (.exp 1 (.exp 2 (.tooSmall) (.exp 3 (.force 3 11 (.above)) (.above))) (.above)) (.tooSmall))) (.prime 1979 [2, 5, 2, 3, 2] (.raise 4479 4481 [3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 4484 4493 [2, 3, 2, 7, 2, 67, 2, 3, 2] (.tooSmall)))) (.prime 1987 [2, 7, 2, 3, 2, 5, 2] (.raise 4453 4457 [61, 2, 3, 2] (.tooSmall)) (.prime 1993 [2, 3, 2, 11, 2] (.raise 4413 4421 [3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 1997 [2, 3, 2] (.raise 4379 4391 [29, 2, 13, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall)) (.prime 1999 [2] (.raise 4360 4363 [2, 7, 2] (.exp 4 (.force 4 37 (.above)) (.raise 4365 4373 [3, 2, 11, 2, 17, 2, 3, 2] (.tooSmall)))) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked37
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked39 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1823 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1901)]) ?_ (tree := (.prime 1831 [2, 5, 2, 3, 2, 31, 2] (.raise 5516 5519 [2, 3, 2] (.tooSmall)) (.prime 1847 [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.raise 5444 5449 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 1861 [2, 43, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2] (.raise 5308 5309 [2] (.exp 1 (.tooSmall) (.prime 5323 [2, 47, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2] (.exp 5 (.force 5 59 (.above)) (.exp 2 (.tooSmall) (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))))) (.tooSmall)))) (.prime 1867 [2, 3, 2, 5, 2] (.raise 5187 5189 [3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 5195 5197 [5, 2] (.tooSmall)))) (.prime 1871 [2, 3, 2] (.raise 5149 5153 [19, 2, 3, 2] (.tooSmall)) (.prime 1873 [2] (.raise 5119 5119 [] (.exp 1 (.prime 5147 [2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.above) (.tooSmall)) (.prime 5147 [2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2] (.above) (.tooSmall)))) (.prime 1877 [2, 3, 2] (.raise 5096 5099 [2, 3, 2] (.exp 4 (.force 4 937 (.above)) (.raise 5104 5107 [2, 5, 2] (.tooSmall)))) (.prime 1879 [2] (.raise 5067 5077 [3, 2, 37, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1889 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 5060 5077 [2, 3, 2, 61, 2, 5, 2, 3, 2, 37, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1901 [2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 4982 4987 [2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.raise 4989 4993 [3, 2, 7, 2] (.tooSmall)))) (.assume 0)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked38
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked40 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1753 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1811,2,false⟩],1823), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1823)]) ?_ (tree := (.prime 1759 [2, 3, 2, 7, 2] (.raise 6262 6263 [2] (.exp 4 (.force 4 877 (.above)) (.raise 6275 6277 [5, 2] (.exp 1 (.tooSmall) (.prime 6287 [2, 3, 2, 11, 2, 61, 2, 3, 2] (.exp 5 (.force 5 43 (.above)) (.exp 2 (.tooSmall) (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.exp 2 (.above) (.above)))))) (.tooSmall)))))) (.prime 1777 [2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.raise 6199 6199 [] (.exp 1 (.prime 6203 [2, 3, 2] (.above) (.tooSmall)) (.raise 6200 6203 [2, 3, 2] (.tooSmall)))) (.prime 1783 [2, 3, 2, 13, 2] (.raise 5974 5981 [2, 5, 2, 43, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 5985 5987 [3, 2] (.exp 1 (.tooSmall) (.prime 6007 [2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.above)) (.tooSmall)))))) (.prime 1787 [2, 3, 2] (.raise 5918 5923 [2, 3, 2, 31, 2] (.tooSmall)) (.prime 1789 [2] (.raise 5875 5879 [5, 2, 3, 2] (.tooSmall)) (.prime 1801 [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2] (.raise 5842 5843 [2] (.exp 4 (.force 4 179 (.above)) (.raise 5853 5857 [3, 2, 5, 2] (.tooSmall)))) (.prime 1811 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 5718 5737 [2, 7, 2, 3, 2, 59, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 1823 [2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2] (.assume 0) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked26
    · exact checked39
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked41 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1697 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1753)]) ?_ (tree := (.prime 1699 [2] (.raise 7098 7103 [2, 31, 2, 3, 2] (.exp 4 (.force 4 283 (.above)) (.raise 7116 7121 [2, 11, 2, 3, 2] (.tooSmall)))) (.prime 1709 [2, 3, 2, 13, 2, 5, 2, 3, 2] (.raise 7081 7103 [73, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 41, 2, 3, 2, 47, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 1721 [2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.raise 6896 6899 [2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 6912 6917 [2, 31, 2, 3, 2] (.tooSmall)))) (.prime 1723 [2] (.raise 6707 6709 [19, 2] (.exp 4 (.force 4 7 (.above)) (.raise 6723 6733 [3, 2, 5, 2, 7, 2, 3, 2, 53, 2] (.tooSmall)))) (.prime 1733 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 6692 6701 [2, 3, 2, 5, 2, 37, 2, 3, 2] (.tooSmall)) (.prime 1741 [2, 5, 2, 3, 2, 37, 2] (.raise 6531 6547 [3, 2, 47, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2] (.exp 4 (.force 4 17 (.above)) (.exp 1 (.tooSmall) (.prime 6551 [2, 3, 2] (.exp 2 (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.above)) (.tooSmall))))) (.prime 1747 [2, 3, 2, 5, 2] (.raise 6420 6421 [2] (.exp 4 (.force 4 67 (.above)) (.raise 6434 6449 [2, 3, 2, 41, 2, 47, 2, 3, 2, 17, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 1753 [2, 3, 2, 17, 2] (.raise 6353 6353 [] (.exp 1 (.prime 6359 [2, 5, 2, 3, 2] (.exp 5 (.force 5 353 (.above)) (.above)) (.tooSmall)) (.raise 6354 6359 [2, 5, 2, 3, 2] (.tooSmall)))) (.assume 0)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked40
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked42 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1627 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1693,2,false⟩],7187), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1697)]) ?_ (tree := (.prime 1637 [2, 3, 2, 7, 2, 23, 2, 3, 2] (.raise 8684 8689 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 1657 [2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.raise 8383 8387 [83, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 8409 8419 [3, 2, 13, 2, 47, 2, 3, 2, 19, 2] (.tooSmall)))) (.prime 1663 [2, 3, 2, 11, 2] (.raise 7895 7901 [5, 2, 53, 2, 3, 2] (.exp 4 (.force 4 829 (.above)) (.raise 7918 7919 [2] (.exp 1 (.exp 2 (.tooSmall) (.prime 7927 [2, 89, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.exp 2 (.prime 7927 [2, 89, 2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 7920 7927 [2, 89, 2, 3, 2, 5, 2] (.tooSmall))))))) (.prime 1667 [2, 3, 2] (.raise 7784 7789 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 1669 [2] (.raise 7697 7699 [43, 2] (.exp 1 (.tooSmall) (.exp 2 (.prime 7703 [2, 3, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.tooSmall)) (.prime 7703 [2, 3, 2] (.above) (.tooSmall))))) (.prime 1693 [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (.raise 7634 7639 [2, 3, 2, 7, 2] (.exp 4 (.force 4 167 (.above)) (.raise 7655 7669 [5, 2, 13, 2, 3, 2, 47, 2, 79, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 1697 [2, 3, 2] (.raise 7169 7177 [67, 2, 71, 2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.raise 7187 7187 [] (.assume 0)))) (.assume 1))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked25
    · exact checked41
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked43 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1609 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,true⟩, ⟨47,4,false⟩, ⟨1621,2,false⟩, ⟨8861,1,true⟩],8863), ([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,true⟩, ⟨47,4,false⟩, ⟨1621,2,false⟩, ⟨8861,2,false⟩],8863), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1627)]) ?_ (tree := (.prime 1613 [2, 3, 2] (.raise 9203 9203 [] (.exp 4 (.force 4 7 (.above)) (.raise 9235 9239 [5, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 9241 [2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.tooSmall))))))) (.prime 1619 [2, 5, 2, 3, 2] (.raise 9074 9091 [2, 3, 2, 29, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 61, 2] (.exp 4 (.force 4 269 (.above)) (.raise 9106 9109 [2, 7, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 9127 [2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (.exp 5 (.force 5 911 (.above)) (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above)))) (.tooSmall))))))) (.prime 1621 [2] (.raise 8919 8923 [3, 2, 11, 2] (.tooSmall)) (.prime 1627 [2, 3, 2, 5, 2] (.raise 8829 8831 [3, 2] (.exp 4 (.force 4 811 (.above)) (.raise 8859 8861 [3, 2] (.exp 1 (.tooSmall) (.exp 2 (.prime 8863 [2] (.exp 5 (.assume 0) (.assume 1)) (.tooSmall)) (.prime 8863 [2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))))))) (.assume 2)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked23
    · exact checked24
    · exact checked42
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked44 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1571 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1607,2,false⟩],1609), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1609)]) ?_ (tree := (.prime 1579 [2, 11, 2, 3, 2, 19, 2] (.raise 10725 10729 [3, 2, 17, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 10733 [2, 3, 2] (.exp 5 (.force 5 29 (.above)) (.above)) (.tooSmall))))) (.prime 1583 [2, 3, 2] (.raise 10367 10369 [7, 2] (.exp 1 (.exp 2 (.tooSmall) (.prime 10391 [2, 3, 2, 11, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.force 5 17 (.above)) (.exp 3 (.force 3 11 (.above)) (.above))) (.tooSmall))) (.exp 2 (.prime 10391 [2, 3, 2, 11, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.force 5 17 (.above)) (.exp 1 (.above) (.above))) (.tooSmall)) (.raise 10370 10391 [2, 3, 2, 11, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall))))) (.prime 1597 [2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2] (.raise 10197 10211 [3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 59, 2, 3, 2] (.tooSmall)) (.prime 1601 [2, 3, 2] (.raise 9615 9619 [3, 2, 59, 2] (.exp 4 (.force 4 17 (.above)) (.raise 9652 9661 [2, 7, 2, 5, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 1607 [2, 7, 2, 3, 2] (.raise 9473 9473 [] (.exp 4 (.force 4 89 (.above)) (.raise 9508 9511 [2, 37, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 9521 [2, 3, 2, 5, 2, 31, 2, 3, 2] (.above) (.tooSmall))))))) (.prime 1609 [2] (.assume 0) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked22
    · exact checked43
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked45 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1531 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1571)]) ?_ (tree := (.prime 1543 [2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2] (.raise 13056 13063 [2, 11, 2, 3, 2, 37, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 13093 [2, 3, 2, 73, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 103, 2, 3, 2, 5, 2, 23, 2, 3, 2, 13, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.exp 2 (.above) (.exp 1 (.tooSmall) (.exp 4 (.force 4 19 (.above)) (.exp 1 (.force 1 29 (.above)) (.exp 2 (.force 2 61 (.above)) (.above)))))))) (.tooSmall))))) (.prime 1549 [2, 3, 2, 7, 2] (.raise 12243 12251 [3, 2, 5, 2, 37, 2, 3, 2] (.tooSmall)) (.prime 1553 [2, 3, 2] (.raise 11819 11821 [53, 2] (.exp 4 (.force 4 31 (.above)) (.raise 11878 11887 [2, 7, 2, 109, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 1559 [2, 5, 2, 3, 2] (.raise 11592 11593 [2] (.exp 4 (.force 4 7 (.above)) (.raise 11648 11657 [2, 3, 2, 61, 2, 43, 2, 3, 2] (.tooSmall)))) (.prime 1567 [2, 7, 2, 3, 2, 5, 2] (.raise 11321 11321 [] (.exp 1 (.exp 2 (.prime 11329 [2, 13, 2, 3, 2, 47, 2] (.exp 5 (.force 5 17 (.above)) (.above)) (.tooSmall)) (.raise 11322 11329 [2, 13, 2, 3, 2, 47, 2] (.tooSmall))) (.raise 11323 11329 [13, 2, 3, 2, 47, 2] (.tooSmall)))) (.prime 1571 [2, 3, 2] (.raise 10916 10937 [2, 3, 2, 61, 2, 67, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 13, 2, 3, 2] (.tooSmall)) (.assume 0)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked44
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked46 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1489 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,true⟩, ⟨47,4,false⟩, ⟨1523,2,false⟩],13669), ([⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,7,false⟩, ⟨47,4,false⟩, ⟨1523,2,false⟩],13669), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1531)]) ?_ (tree := (.prime 1493 [2, 3, 2] (.raise 17062 17077 [2, 113, 2, 5, 2, 3, 2, 13, 2, 43, 2, 3, 2, 5, 2] (.exp 4 (.force 4 149 (.above)) (.raise 17194 17203 [2, 5, 2, 29, 2, 3, 2, 103, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 17207 [2, 3, 2] (.above) (.tooSmall))))))) (.prime 1499 [2, 5, 2, 3, 2] (.raise 16554 16561 [2, 5, 2, 3, 2, 29, 2] (.exp 4 (.force 4 83 (.above)) (.raise 16678 16691 [2, 13, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 1511 [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 15963 15971 [3, 2, 5, 2, 7, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 15973 [2] (.above) (.prime 15991 [2, 3, 2, 13, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 59, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.exp 5 (.force 5 7 (.above)) (.above)))) (.tooSmall)))))) (.prime 1523 [2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2] (.raise 14718 14723 [2, 41, 2, 3, 2] (.exp 1 (.tooSmall) (.exp 2 (.prime 14731 [2, 5, 2, 3, 2, 11, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.tooSmall)) (.raise 14725 14731 [5, 2, 3, 2, 11, 2] (.tooSmall))))) (.prime 1531 [2, 5, 2, 3, 2, 11, 2] (.raise 13668 13669 [2] (.exp 1 (.exp 2 (.assume 0) (.assume 1)) (.raise 13671 13679 [3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)))) (.assume 2))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked20
    · exact checked21
    · exact checked45
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked47 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1471 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,7,false⟩, ⟨47,4,false⟩, ⟨1487,2,false⟩],17467), ([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1487,2,false⟩],17467), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1489)]) ?_ (tree := (.prime 1481 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 20025 20029 [3, 2, 7, 2] (.exp 1 (.exp 2 (.tooSmall) (.raise 20031 20047 [3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 20032 20047 [2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 1483 [2] (.raise 18187 18191 [13, 2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 18339 18341 [3, 2] (.exp 1 (.exp 2 (.tooSmall) (.raise 18344 18353 [2, 3, 2, 7, 2, 59, 2, 3, 2] (.tooSmall))) (.raise 18344 18353 [2, 3, 2, 7, 2, 59, 2, 3, 2] (.tooSmall)))))) (.prime 1487 [2, 3, 2] (.raise 18037 18041 [17, 2, 3, 2] (.exp 1 (.exp 2 (.tooSmall) (.raise 18042 18043 [2] (.prime 18047 [2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall)))) (.raise 18043 18043 [] (.exp 2 (.prime 18047 [2, 3, 2] (.above) (.tooSmall)) (.raise 18047 18047 [] (.prime 18049 [2] (.above) (.prime 18059 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.above))) (.tooSmall)))))))) (.prime 1489 [2] (.raise 17465 17467 [5, 2] (.exp 1 (.exp 2 (.prime 17471 [2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall)) (.assume 0)) (.assume 1))) (.assume 2)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked18
    · exact checked19
    · exact checked46
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked48 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1451 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1459,2,false⟩],22567), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1471)]) ?_ (tree := (.prime 1453 [2] (.raise 24655 24659 [5, 2, 3, 2] (.exp 1 (.exp 2 (.tooSmall) (.raise 24664 24671 [2, 5, 2, 17, 2, 3, 2] (.tooSmall))) (.raise 24665 24671 [5, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 24674 24677 [2, 3, 2] (.exp 1 (.above) (.prime 24683 [2, 23, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall)))))))) (.prime 1459 [2, 3, 2, 31, 2] (.raise 23819 23819 [] (.exp 4 (.force 4 727 (.above)) (.raise 24091 24091 [] (.exp 1 (.exp 2 (.prime 24097 [2, 3, 2, 5, 2] (.above) (.tooSmall)) (.raise 24100 24103 [2, 7, 2] (.prime 24107 [2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.exp 2 (.above) (.above))) (.tooSmall)))) (.raise 24101 24103 [7, 2] (.exp 2 (.exp 1 (.above) (.prime 24107 [2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall))) (.raise 24109 24109 [] (.exp 1 (.above) (.raise 24111 24113 [3, 2] (.prime 24121 [2, 5, 2, 3, 2, 89, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall))))))))))) (.prime 1471 [2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.raise 22552 22567 [2, 19, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2] (.assume 0)) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked17
    · exact checked47
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked49 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1433 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1447,2,false⟩],25873), ([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1447,2,false⟩],25889), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1451)]) ?_ (tree := (.prime 1439 [2, 5, 2, 3, 2] (.raise 30880 30881 [2] (.exp 4 (.force 4 239 (.above)) (.raise 31351 31357 [107, 2, 3, 2, 5, 2] (.exp 1 (.exp 2 (.tooSmall) (.raise 31365 31379 [3, 2, 7, 2, 13, 2, 3, 2, 137, 2, 5, 2, 3, 2] (.tooSmall))) (.raise 31367 31379 [7, 2, 13, 2, 3, 2, 137, 2, 5, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 31381 31387 [7, 2, 3, 2, 5, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.raise 31389 31391 [3, 2] (.prime 31393 [2] (.exp 2 (.above) (.exp 1 (.exp 4 (.force 4 158071 (.above)) (.exp 2 (.force 2 61 (.above)) (.above))) (.above))) (.tooSmall)))))))))))) (.prime 1447 [2, 11, 2, 3, 2, 5, 2] (.raise 28728 28729 [2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.raise 28732 28751 [2, 59, 2, 5, 2, 3, 2, 29, 2, 41, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall))) (.raise 28741 28751 [41, 2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall))) (.raise 28742 28751 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.exp 2 (.tooSmall) (.raise 28754 28759 [2, 3, 2, 149, 2] (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.raise 28760 28771 [2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2] (.tooSmall))))))))) (.prime 1451 [2, 3, 2] (.raise 25871 25873 [41, 2] (.exp 1 (.assume 0) (.raise 25882 25889 [2, 11, 2, 5, 2, 3, 2] (.assume 1)))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked15
    · exact checked16
    · exact checked48
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked50 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1423 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,true⟩, ⟨47,6,false⟩, ⟨1429,2,false⟩],33403), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1433)]) ?_ (tree := (.prime 1427 [2, 3, 2] (.raise 37051 37057 [7, 2, 3, 2, 5, 2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.prime 37061 [2, 3, 2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))) (.raise 37071 37087 [3, 2, 131, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 37074 37087 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 37094 37097 [2, 3, 2] (.exp 1 (.above) (.raise 37099 37117 [23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 43, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))))))) (.prime 1429 [2] (.raise 34529 34537 [11, 2, 7, 2, 3, 2, 5, 2] (.exp 1 (.exp 2 (.tooSmall) (.raise 34547 34549 [179, 2] (.exp 3 (.force 3 11 (.above)) (.raise 34552 34583 [2, 109, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 181, 2, 7, 2, 3, 2, 71, 2, 151, 2, 3, 2] (.tooSmall))))) (.raise 34549 34549 [] (.exp 2 (.exp 1 (.above) (.raise 34553 34583 [109, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 181, 2, 7, 2, 3, 2, 71, 2, 151, 2, 3, 2] (.tooSmall))) (.raise 34566 34583 [2, 13, 2, 3, 2, 181, 2, 7, 2, 3, 2, 71, 2, 151, 2, 3, 2] (.tooSmall)))))) (.prime 1433 [2, 3, 2] (.raise 32860 32869 [2, 17, 2, 59, 2, 3, 2, 23, 2] (.exp 4 (.force 4 11 (.above)) (.raise 33398 33403 [2, 3, 2, 127, 2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.assume 0)) (.raise 33414 33427 [2, 5, 2, 3, 2, 23, 2, 19, 2, 3, 2, 5, 2] (.tooSmall))) (.raise 33416 33427 [2, 3, 2, 23, 2, 19, 2, 3, 2, 5, 2] (.exp 2 (.tooSmall) (.raise 33432 33457 [2, 67, 2, 3, 2, 29, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)))))))) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked14
    · exact checked49
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked51 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1399 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,true⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1409,1,true⟩],48767), ([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1409,1,true⟩],48809), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1409,2,false⟩],48767), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1423)]) ?_ (tree := (.prime 1409 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.raise 66999 67003 [3, 2, 11, 2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.raise 67019 67021 [29, 2] (.prime 67033 [2, 3, 2, 5, 2, 97, 2, 3, 2, 17, 2] (.exp 4 (.force 4 181 (.above)) (.exp 5 (.force 5 23 (.above)) (.above))) (.tooSmall)))) (.raise 67066 67073 [2, 7, 2, 47, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 67085 67103 [5, 2, 73, 2, 3, 2, 23, 2, 13, 2, 3, 2, 229, 2, 17, 2, 3, 2] (.tooSmall))))) (.raise 67073 67073 [] (.exp 2 (.exp 1 (.above) (.raise 67088 67103 [2, 3, 2, 23, 2, 13, 2, 3, 2, 229, 2, 17, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 67107 67121 [3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.tooSmall))))) (.raise 67139 67139 [] (.exp 1 (.above) (.raise 67154 67157 [2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 67174 67181 [2, 5, 2, 11, 2, 3, 2] (.prime 67187 [2, 23, 2, 3, 2] (.exp 2 (.above) (.exp 1 (.exp 4 (.force 4 181 (.above)) (.exp 5 (.force 5 11197 (.above)) (.above))) (.above))) (.tooSmall))))))))))) (.prime 1423 [2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2] (.raise 48767 48767 [] (.exp 4 (.exp 1 (.assume 0) (.raise 48806 48809 [2, 3, 2] (.assume 1))) (.assume 2))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked11
    · exact checked12
    · exact checked13
    · exact checked50
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked52 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩] 1381 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,13,false⟩, ⟨13,8,false⟩, ⟨47,6,false⟩, ⟨1381,2,false⟩],179807), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1399)]) ?_ (tree := (.prime 1399 [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2] (.raise 163236 163243 [2, 239, 2, 3, 2, 13, 2] (.exp 4 (.force 4 691 (.above)) (.raise 178504 178513 [2, 5, 2, 7, 2, 3, 2, 137, 2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.raise 178643 178643 [] (.prime 178681 [2, 5, 2, 3, 2, 227, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 53, 2, 3, 2, 373, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 197, 2] (.above) (.tooSmall)))) (.raise 178974 178987 [2, 5, 2, 3, 2, 89, 2, 11, 2, 3, 2, 5, 2] (.exp 3 (.force 3 11 (.above)) (.raise 179113 179119 [11, 2, 3, 2, 37, 2] (.exp 2 (.above) (.raise 179150 179161 [2, 3, 2, 13, 2, 5, 2, 3, 2, 97, 2] (.prime 179167 [2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.above)) (.tooSmall)))))))) (.raise 179027 179029 [17, 2] (.exp 2 (.exp 1 (.above) (.raise 179132 179143 [2, 3, 2, 5, 2, 7, 2, 3, 2, 359, 2] (.exp 3 (.force 3 11 (.above)) (.raise 179272 179281 [2, 31, 2, 5, 2, 3, 2, 61, 2] (.exp 1 (.prime 179287 [2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.above)) (.tooSmall)) (.raise 179293 179317 [41, 2, 3, 2, 193, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2] (.tooSmall))))))) (.raise 179500 179519 [2, 7, 2, 17, 2, 3, 2, 73, 2, 11, 2, 3, 2, 89, 2, 5, 2, 3, 2] (.exp 1 (.above) (.raise 179606 179623 [2, 3, 2, 293, 2, 43, 2, 3, 2, 5, 2, 53, 2, 3, 2, 13, 2] (.exp 3 (.force 3 11 (.above)) (.raise 179746 179749 [2, 173, 2] (.exp 2 (.above) (.raise 179783 179801 [37, 2, 5, 2, 3, 2, 163, 2, 23, 2, 3, 2, 5, 2, 19, 2, 3, 2] (.exp 1 (.tooSmall) (.raise 179804 179807 [2, 3, 2] (.assume 0)))))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked10
    · exact checked51
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked53 : Closed 13 [⟨3,2,true⟩, ⟨5,12,true⟩, ⟨13,6,true⟩, ⟨53,1,true⟩, ⟨283,4,false⟩] 238181 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 238201 [2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 313, 2, 5, 2, 3, 2, 13, 2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked54 : Closed 13 [⟨3,2,true⟩, ⟨5,13,false⟩, ⟨13,6,true⟩, ⟨53,1,true⟩, ⟨283,4,false⟩] 238223 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 238229 [2, 5, 2, 3, 2] (.exp 1 (.force 1 29 (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked55 : Closed 13 [⟨3,2,true⟩, ⟨5,9,true⟩, ⟨13,6,false⟩, ⟨53,1,true⟩, ⟨389,2,false⟩] 1031 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 1 11 (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked56 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨53,1,true⟩, ⟨389,2,false⟩] 1031 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1033 [2] (.above) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked57 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨53,1,true⟩, ⟨449,2,false⟩, ⟨761,1,false⟩] 769 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 127 (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked58 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩] 541 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 547 [2, 3, 2, 5, 2] (.raise 589 593 [19, 2, 3, 2] (.tooSmall)) (.exp 2 (.force 2 7 (.above)) (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 583 587 [11, 2, 3, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 571 571 [] (.exp 4 (.force 4 31 (.above)) (.raise 572 577 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 569 [2, 5, 2, 3, 2] (.tooSmall) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked59 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩] 457 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩],541)]) ?_ (tree := (.prime 461 [2, 3, 2] (.raise 736 739 [2, 11, 2] (.exp 4 (.force 4 229 (.above)) (.exp 2 (.force 2 7 (.above)) (.prime 743 [2, 3, 2] (.above) (.tooSmall))))) (.prime 463 [2] (.raise 726 727 [2] (.exp 4 (.force 4 7 (.above)) (.raise 728 733 [2, 3, 2, 17, 2] (.tooSmall)))) (.prime 467 [2, 3, 2] (.raise 724 727 [2, 5, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 714 719 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 688 691 [2, 13, 2] (.tooSmall)) (.prime 491 [2, 3, 2] (.raise 672 673 [2] (.tooSmall)) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 664 673 [2, 5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 650 653 [2, 3, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 643 643 [] (.exp 2 (.force 2 7 (.above)) (.prime 647 [2, 3, 2] (.above) (.tooSmall)))) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 632 641 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 523 [2] (.raise 615 617 [3, 2] (.tooSmall)) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 613 613 [] (.exp 2 (.force 2 7 (.above)) (.prime 617 [2, 3, 2] (.exp 5 (.force 5 307 (.above)) (.above)) (.tooSmall)))) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked58
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked60 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩] 397 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨53,1,true⟩, ⟨449,2,false⟩, ⟨761,1,false⟩],769), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩],457)]) ?_ (tree := (.prime 401 [2, 3, 2] (.raise 972 977 [2, 7, 2, 3, 2] (.exp 4 (.force 4 199 (.above)) (.raise 978 983 [2, 11, 2, 3, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 949 953 [13, 2, 3, 2] (.exp 4 (.force 4 67 (.above)) (.raise 955 967 [5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 907 907 [] (.exp 4 (.force 4 41 (.above)) (.raise 912 919 [2, 11, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 421 [2] (.raise 866 877 [2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 853 853 [] (.exp 4 (.force 4 211 (.above)) (.raise 857 857 [] (.exp 2 (.force 2 7 (.above)) (.raise 858 859 [2] (.tooSmall)))))) (.prime 433 [2] (.raise 819 821 [3, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 808 809 [2] (.exp 4 (.force 4 7 (.above)) (.raise 812 821 [2, 3, 2, 5, 2, 19, 2, 3, 2] (.tooSmall)))) (.prime 443 [2, 3, 2] (.raise 791 797 [7, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 779 787 [19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 758 761 [2, 3, 2] (.exp 4 (.tooSmall) (.exp 2 (.force 2 7 (.above)) (.prime 769 [2, 7, 2, 3, 2, 13, 2] (.assume 0) (.tooSmall))))) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked57
    · exact checked59
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked61 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩] 349 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,true⟩, ⟨13,6,false⟩, ⟨53,1,true⟩, ⟨389,2,false⟩],1031), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨53,1,true⟩, ⟨389,2,false⟩],1031), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩],397)]) ?_ (tree := (.prime 353 [2, 3, 2] (.raise 1464 1471 [2, 5, 2, 3, 2, 13, 2] (.exp 4 (.force 4 7 (.above)) (.raise 1482 1483 [2] (.tooSmall)))) (.prime 359 [2, 5, 2, 3, 2] (.raise 1398 1399 [2] (.exp 4 (.force 4 59 (.above)) (.raise 1414 1423 [2, 5, 2, 13, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 1325 1327 [5, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 1226 1229 [2, 3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 1153 1153 [] (.exp 4 (.force 4 11 (.above)) (.raise 1163 1163 [] (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1171 [2, 5, 2, 3, 2, 7, 2] (.above) (.tooSmall))))))) (.prime 383 [2, 3, 2] (.raise 1108 1109 [2] (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1117 [2, 11, 2, 3, 2, 5, 2] (.exp 5 (.force 5 37 (.above)) (.above)) (.tooSmall))))) (.prime 389 [2, 5, 2, 3, 2] (.raise 1075 1087 [5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 1024 1031 [2, 5, 2, 13, 2, 3, 2] (.exp 4 (.tooSmall) (.exp 2 (.force 2 7 (.above)) (.exp 1 (.assume 0) (.assume 1))))) (.assume 2)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked55
    · exact checked56
    · exact checked60
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked62 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩] 293 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩],349)]) ?_ (tree := (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 7291 7297 [23, 2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.raise 7965 7993 [3, 2, 31, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 79, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2] (.tooSmall)))) (.prime 311 [2, 3, 2] (.raise 3550 3557 [2, 53, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 313 [2] (.raise 3089 3089 [] (.exp 2 (.force 2 7 (.above)) (.raise 3091 3109 [11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] (.tooSmall)))) (.prime 317 [2, 3, 2] (.raise 2821 2833 [7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] (.exp 4 (.force 4 157 (.above)) (.raise 2904 2909 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 2534 2539 [2, 3, 2, 43, 2] (.exp 4 (.tooSmall) (.raise 2599 2609 [23, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 337 [2, 3, 2, 5, 2] (.raise 1928 1931 [2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 1720 1721 [2] (.exp 4 (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1723 [2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall)))) (.raise 1746 1747 [2] (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1753 [2, 3, 2, 17, 2] (.above) (.tooSmall))))))) (.prime 349 [2] (.raise 1519 1523 [7, 2, 3, 2] (.tooSmall)) (.assume 0)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked61
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked63 : Closed 13 [⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨53,4,false⟩, ⟨317,3,false⟩] 35201 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 2 (.exp 1 (.above) (.raise 35205 35221 [3, 2, 17, 2, 137, 2, 3, 2, 23, 2, 5, 2, 3, 2, 41, 2] (.tooSmall))) (.raise 35219 35221 [41, 2] (.exp 1 (.above) (.raise 35223 35227 [3, 2, 5, 2] (.prime 35251 [2, 3, 2, 7, 2, 11, 2, 3, 2, 167, 2, 131, 2, 3, 2, 13, 2, 5, 2, 3, 2, 101, 2] (.exp 3 (.force 3 11 (.above)) (.exp 2 (.above) (.above))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked64 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩, ⟨353,1,false⟩] 2789 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 59 (.above)) (.raise 2845 2851 [5, 2, 3, 2, 7, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked65 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩, ⟨389,2,false⟩] 1613 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1628 1637 [2, 3, 2, 7, 2, 23, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked66 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨53,3,false⟩] 547 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.raise 736 739 [2, 11, 2] (.tooSmall)) (.prime 563 [2, 13, 2, 3, 2] (.raise 717 719 [3, 2] (.exp 4 (.force 4 31 (.above)) (.prime 727 [2, 7, 2, 3, 2, 5, 2] (.above) (.tooSmall)))) (.prime 569 [2, 5, 2, 3, 2] (.raise 709 709 [] (.prime 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.exp 5 (.force 5 71 (.above)) (.above)) (.tooSmall))) (.prime 571 [2] (.raise 698 701 [2, 3, 2] (.tooSmall)) (.prime 577 [2, 3, 2, 5, 2] (.raise 697 701 [17, 2, 3, 2] (.tooSmall)) (.prime 587 [2, 3, 2, 7, 2, 11, 2, 3, 2] (.raise 687 691 [3, 2, 13, 2] (.tooSmall)) (.prime 593 [2, 19, 2, 3, 2] (.raise 674 677 [2, 3, 2] (.tooSmall)) (.prime 599 [2, 5, 2, 3, 2] (.raise 665 673 [5, 2, 23, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 601 [2] (.raise 659 659 [] (.prime 661 [2] (.above) (.tooSmall))) (.prime 607 [2, 3, 2, 5, 2] (.raise 655 659 [5, 2, 3, 2] (.tooSmall)) (.prime 613 [2, 3, 2, 13, 2] (.raise 650 653 [2, 3, 2] (.tooSmall)) (.prime 617 [2, 3, 2] (.raise 642 643 [2] (.exp 4 (.force 4 307 (.above)) (.prime 647 [2, 3, 2] (.above) (.tooSmall)))) (.prime 619 [2] (.raise 637 641 [7, 2, 3, 2] (.tooSmall)) (.prime 631 [2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2] (.raise 636 641 [2, 7, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked67 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩] 461 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨53,3,false⟩],547)]) ?_ (tree := (.prime 463 [2] (.raise 979 983 [11, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.exp 2 (.force 2 7 (.above)) (.raise 984 991 [2, 5, 2, 3, 2, 23, 2] (.tooSmall))))) (.prime 467 [2, 3, 2] (.raise 974 977 [2, 3, 2] (.tooSmall)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 957 967 [3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 487 [2, 13, 2, 3, 2, 5, 2] (.raise 910 911 [2] (.exp 2 (.force 2 7 (.above)) (.prime 919 [2, 11, 2, 3, 2, 7, 2] (.exp 3 (.above) (.above)) (.tooSmall)))) (.prime 491 [2, 3, 2] (.raise 883 883 [] (.exp 2 (.force 2 7 (.above)) (.prime 887 [2, 3, 2] (.above) (.tooSmall)))) (.prime 499 [2, 17, 2, 3, 2, 7, 2] (.raise 870 877 [2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 503 [2, 3, 2] (.raise 846 853 [2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 509 [2, 5, 2, 3, 2] (.raise 834 839 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 521 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 816 821 [2, 19, 2, 3, 2] (.tooSmall)) (.prime 523 [2] (.raise 787 787 [] (.exp 4 (.force 4 29 (.above)) (.raise 789 797 [3, 2, 7, 2, 13, 2, 3, 2] (.tooSmall)))) (.prime 541 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.raise 785 787 [5, 2] (.tooSmall)) (.prime 547 [2, 3, 2, 5, 2] (.raise 745 751 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.exp 2 (.force 2 7 (.above)) (.assume 0))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked66
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked68 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩] 397 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩],461)]) ?_ (tree := (.prime 401 [2, 3, 2] (.raise 1487 1487 [] (.exp 4 (.force 4 199 (.above)) (.raise 1501 1511 [19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 409 [2, 13, 2, 3, 2, 11, 2] (.raise 1433 1433 [] (.exp 4 (.force 4 67 (.above)) (.raise 1446 1447 [2] (.exp 2 (.force 2 7 (.above)) (.exp 3 (.above) (.exp 1 (.force 1 11 (.above)) (.prime 1451 [2, 3, 2] (.above) (.tooSmall)))))))) (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.raise 1340 1361 [2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.tooSmall)) (.prime 421 [2] (.raise 1252 1259 [2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 431 [2, 3, 2, 5, 2, 7, 2, 3, 2] (.raise 1226 1229 [2, 3, 2] (.exp 4 (.force 4 211 (.above)) (.raise 1234 1237 [2, 5, 2] (.tooSmall)))) (.prime 433 [2] (.raise 1155 1163 [3, 2, 13, 2, 19, 2, 3, 2] (.tooSmall)) (.prime 439 [2, 3, 2, 19, 2] (.raise 1134 1151 [2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (.tooSmall)) (.prime 443 [2, 3, 2] (.raise 1101 1103 [3, 2] (.tooSmall)) (.prime 449 [2, 5, 2, 3, 2] (.raise 1077 1087 [3, 2, 13, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 457 [2, 11, 2, 3, 2, 5, 2] (.raise 1038 1039 [2] (.exp 4 (.tooSmall) (.raise 1043 1049 [7, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 461 [2, 3, 2] (.raise 997 997 [] (.exp 4 (.force 4 229 (.above)) (.raise 1002 1009 [2, 17, 2, 3, 2, 19, 2] (.tooSmall)))) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked67
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked69 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩] 359 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩, ⟨389,2,false⟩],1613), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩],397)]) ?_ (tree := (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 2506 2521 [2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 2174 2179 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 1957 1973 [19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 1985 1987 [5, 2] (.exp 2 (.force 2 7 (.above)) (.exp 3 (.above) (.exp 1 (.force 1 11 (.above)) (.prime 1993 [2, 3, 2, 11, 2] (.exp 1 (.tooSmall) (.exp 4 (.force 4 7 (.above)) (.exp 2 (.exp 1 (.above) (.exp 3 (.force 3 11 (.above)) (.exp 1 (.exp 5 (.force 5 19 (.above)) (.exp 4 (.above) (.above))) (.above)))) (.above)))) (.tooSmall)))))))) (.prime 383 [2, 3, 2] (.raise 1830 1831 [2] (.exp 2 (.force 2 7 (.above)) (.exp 3 (.above) (.exp 1 (.force 1 11 (.above)) (.raise 1832 1847 [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (.tooSmall)))))) (.prime 389 [2, 5, 2, 3, 2] (.raise 1742 1747 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 397 [2, 17, 2, 3, 2, 5, 2] (.raise 1610 1613 [2, 3, 2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked65
    · exact checked68
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked70 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩] 331 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩, ⟨353,1,false⟩],2789), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩],359)]) ?_ (tree := (.prime 337 [2, 3, 2, 5, 2] (.raise 6147 6151 [3, 2, 11, 2] (.exp 2 (.force 2 7 (.above)) (.raise 6154 6163 [2, 5, 2, 47, 2, 3, 2, 61, 2] (.exp 3 (.above) (.exp 1 (.force 1 11 (.above)) (.exp 4 (.force 4 7 (.above)) (.exp 1 (.prime 6173 [2, 3, 2, 7, 2, 31, 2, 3, 2] (.above) (.tooSmall)) (.prime 6173 [2, 3, 2, 7, 2, 31, 2, 3, 2] (.above) (.tooSmall))))))))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 4436 4441 [2, 3, 2, 23, 2] (.exp 4 (.exp 2 (.force 2 7 (.above)) (.exp 3 (.above) (.raise 4442 4447 [2, 3, 2, 5, 2] (.tooSmall)))) (.raise 4616 4621 [2, 3, 2, 31, 2] (.exp 2 (.force 2 7 (.above)) (.exp 3 (.above) (.raise 4623 4637 [3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 41, 2, 3, 2] (.tooSmall))))))) (.prime 349 [2] (.raise 3307 3307 [] (.exp 2 (.force 2 7 (.above)) (.raise 3309 3313 [3, 2, 7, 2] (.tooSmall)))) (.prime 353 [2, 3, 2] (.raise 3057 3061 [3, 2, 7, 2] (.exp 4 (.force 4 7 (.above)) (.raise 3135 3137 [3, 2] (.exp 2 (.force 2 7 (.above)) (.exp 3 (.above) (.raise 3138 3163 [2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] (.tooSmall))))))) (.prime 359 [2, 5, 2, 3, 2] (.raise 2781 2789 [3, 2, 11, 2, 5, 2, 3, 2] (.assume 0)) (.assume 1))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked64
    · exact checked69
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked71 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨53,2,false⟩] 283 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨53,4,false⟩, ⟨317,3,false⟩],35201), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,3,false⟩],331)]) ?_ (tree := (.raise 313 313 [] (.exp 3 (.force 3 7 (.above)) (.raise 314 317 [2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 25791 25793 [3, 2] (.exp 4 (.exp 2 (.force 2 7 (.above)) (.raise 25918 25919 [2] (.exp 3 (.above) (.raise 26002 26003 [2] (.exp 1 (.force 1 11 (.above)) (.raise 26058 26083 [2, 11, 2, 3, 2, 67, 2, 5, 2, 3, 2, 131, 2, 29, 2, 3, 2, 5, 2, 89, 2, 3, 2, 11, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.exp 1 (.above) (.prime 26099 [2, 3, 2, 19, 2, 7, 2, 3, 2, 97, 2, 5, 2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.above)) (.tooSmall))))))))))) (.raise 34657 34667 [7, 2, 3, 2, 11, 2, 17, 2, 3, 2] (.exp 2 (.force 2 7 (.above)) (.raise 34889 34897 [139, 2, 23, 2, 3, 2, 5, 2] (.exp 3 (.above) (.raise 35041 35051 [67, 2, 3, 2, 5, 2, 101, 2, 3, 2] (.exp 1 (.force 1 11 (.above)) (.raise 35141 35141 [] (.exp 4 (.force 4 7 (.above)) (.raise 35180 35201 [2, 3, 2, 151, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 61, 2, 3, 2] (.exp 1 (.exp 2 (.tooSmall) (.prime 35221 [2, 7, 2, 3, 2, 17, 2, 137, 2, 3, 2, 23, 2, 5, 2, 3, 2, 41, 2] (.exp 3 (.force 3 11 (.above)) (.exp 2 (.above) (.above))) (.tooSmall))) (.assume 0))))))))))))) (.assume 1))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked63
    · exact checked70
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked72 : Closed 13 [⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨59,4,false⟩, ⟨211,4,false⟩] 2557 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 2579 [2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2] (.exp 5 (.force 5 1279 (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked73 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩, ⟨269,1,false⟩] 701 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 705 709 [3, 2, 7, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked74 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩, ⟨337,2,false⟩] 461 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 463 [2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked75 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩] 347 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 349 [2] (.raise 443 443 [] (.prime 449 [2, 5, 2, 3, 2] (.above) (.tooSmall))) (.prime 353 [2, 3, 2] (.raise 438 439 [2] (.exp 4 (.force 4 7 (.above)) (.raise 440 443 [2, 3, 2] (.tooSmall)))) (.prime 359 [2, 5, 2, 3, 2] (.raise 432 433 [2] (.exp 4 (.tooSmall) (.raise 434 439 [2, 3, 2, 19, 2] (.tooSmall)))) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.raise 425 431 [5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 373 [2, 3, 2, 7, 2] (.raise 414 419 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 379 [2, 3, 2, 13, 2] (.raise 406 409 [2, 11, 2] (.tooSmall)) (.prime 383 [2, 3, 2] (.raise 400 401 [2] (.tooSmall)) (.prime 389 [2, 5, 2, 3, 2] (.raise 396 397 [2] (.tooSmall)) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked76 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩] 271 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩, ⟨337,2,false⟩],461), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩],347)]) ?_ (tree := (.prime 277 [2, 3, 2, 5, 2] (.raise 692 701 [2, 3, 2, 5, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 650 653 [2, 3, 2] (.exp 4 (.force 4 139 (.above)) (.raise 656 659 [2, 3, 2] (.tooSmall)))) (.prime 283 [2] (.raise 629 631 [17, 2] (.exp 4 (.force 4 47 (.above)) (.raise 634 641 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 624 631 [2, 5, 2, 3, 2, 17, 2] (.tooSmall)) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 576 577 [2] (.exp 4 (.force 4 7 (.above)) (.raise 580 587 [2, 7, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 311 [2, 3, 2] (.raise 532 541 [2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 313 [2] (.raise 520 521 [2] (.prime 523 [2] (.exp 5 (.force 5 29 (.above)) (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.above)))) (.tooSmall))) (.prime 317 [2, 3, 2] (.raise 512 521 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 502 503 [2] (.exp 4 (.force 4 53 (.above)) (.raise 504 509 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 337 [2, 3, 2, 5, 2] (.raise 473 479 [11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 459 461 [3, 2] (.exp 4 (.tooSmall) (.assume 0))) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked74
    · exact checked75
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked77 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩] 223 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩, ⟨269,1,false⟩],701), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩],271)]) ?_ (tree := (.prime 227 [2, 3, 2] (.raise 1544 1549 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 229 [2] (.raise 1375 1381 [5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 1274 1277 [2, 3, 2] (.exp 4 (.force 4 23 (.above)) (.raise 1306 1307 [2] (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1319 [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 4 (.force 4 97 (.above)) (.above)) (.tooSmall))))))) (.prime 239 [2, 5, 2, 3, 2] (.raise 1164 1171 [2, 5, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 1189 1193 [29, 2, 3, 2] (.tooSmall)))) (.prime 241 [2] (.raise 1054 1061 [2, 5, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 999 1009 [3, 2, 7, 2, 17, 2, 3, 2, 19, 2] (.exp 4 (.force 4 11 (.above)) (.raise 1016 1019 [2, 3, 2] (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 870 877 [2, 13, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 795 797 [3, 2] (.exp 4 (.force 4 43 (.above)) (.raise 804 809 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 269 [2, 5, 2, 3, 2] (.raise 750 751 [2] (.exp 2 (.force 2 7 (.above)) (.prime 757 [2, 3, 2, 5, 2] (.above) (.tooSmall)))) (.prime 271 [2] (.raise 699 701 [3, 2] (.assume 0)) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked73
    · exact checked76
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked78 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,true⟩, ⟨61,3,false⟩, ⟨193,2,false⟩] 1951 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 2 7 (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked79 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨61,3,false⟩, ⟨193,2,false⟩] 1951 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 1952 1973 [2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked80 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨61,3,false⟩, ⟨239,2,false⟩, ⟨661,2,false⟩] 673 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.force 1 11 (.above)) (.exp 4 (.force 4 19 (.above)) (.exp 3 (.above) (.above))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked81 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩, ⟨313,1,false⟩] 397 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 157 (.above)) (.raise 399 401 [3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked82 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩] 317 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.raise 391 397 [17, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 337 [2, 3, 2, 5, 2] (.raise 373 373 [] (.prime 379 [2, 3, 2, 13, 2] (.exp 5 (.force 5 11 (.above)) (.above)) (.tooSmall))) (.prime 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.raise 364 367 [2, 5, 2] (.tooSmall)) (.prime 349 [2] (.raise 354 359 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 353 [2, 3, 2] (.tooSmall) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked83 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩] 241 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩, ⟨313,1,false⟩],397), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩],317)]) ?_ (tree := (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 638 641 [2, 3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 645 647 [3, 2] (.tooSmall)))) (.prime 257 [2, 11, 2, 3, 2] (.raise 583 587 [11, 2, 3, 2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 548 557 [2, 3, 2, 19, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 527 541 [17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 271 [2] (.raise 501 503 [3, 2] (.exp 4 (.tooSmall) (.raise 504 509 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 277 [2, 3, 2, 5, 2] (.raise 497 499 [7, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.raise 475 479 [5, 2, 3, 2] (.tooSmall)) (.prime 283 [2] (.raise 464 467 [2, 3, 2] (.exp 4 (.force 4 47 (.above)) (.prime 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall)))) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 461 461 [] (.prime 463 [2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))) (.prime 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.raise 435 439 [3, 2, 19, 2] (.tooSmall)) (.prime 311 [2, 3, 2] (.raise 409 409 [] (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 5 (.force 5 41 (.above)) (.above)) (.tooSmall))) (.prime 313 [2] (.raise 402 409 [2, 13, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 317 [2, 3, 2] (.raise 397 397 [] (.assume 0)) (.assume 1))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked81
    · exact checked82
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked84 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩] 197 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨61,3,false⟩, ⟨239,2,false⟩, ⟨661,2,false⟩],673), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩],241)]) ?_ (tree := (.prime 199 [2] (.raise 1553 1553 [] (.exp 4 (.force 4 11 (.above)) (.raise 1617 1619 [3, 2] (.exp 2 (.force 2 7 (.above)) (.exp 4 (.force 4 19 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1621 [2] (.exp 3 (.above) (.above)) (.tooSmall)))))))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 1494 1499 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 1045 1049 [5, 2, 3, 2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 824 827 [2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 774 787 [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 741 743 [3, 2] (.exp 4 (.force 4 23 (.above)) (.raise 751 751 [] (.exp 2 (.force 2 7 (.above)) (.prime 757 [2, 3, 2, 5, 2] (.above) (.tooSmall)))))) (.prime 239 [2, 5, 2, 3, 2] (.raise 702 709 [2, 19, 2, 3, 2, 7, 2] (.exp 4 (.tooSmall) (.raise 711 719 [3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 241 [2] (.raise 660 661 [2] (.exp 2 (.force 2 7 (.above)) (.prime 673 [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2] (.exp 5 (.force 5 331 (.above)) (.assume 0)) (.tooSmall)))) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked80
    · exact checked83
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked85 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,true⟩, ⟨67,4,false⟩, ⟨167,2,false⟩] 839 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 2 7 (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked86 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨67,4,false⟩, ⟨167,2,false⟩] 839 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 28057 (.tooSmall)) (.prime 853 [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked87 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨67,4,false⟩, ⟨229,1,false⟩] 353 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 23 (.above)) (.raise 354 359 [2, 5, 2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked88 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨67,4,false⟩] 233 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 239 [2, 5, 2, 3, 2] (.raise 343 347 [7, 2, 3, 2] (.tooSmall)) (.prime 241 [2] (.raise 333 337 [3, 2, 5, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 327 331 [3, 2, 7, 2] (.tooSmall)) (.prime 257 [2, 11, 2, 3, 2] (.raise 312 313 [2] (.tooSmall)) (.prime 263 [2, 7, 2, 3, 2] (.raise 302 307 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 269 [2, 5, 2, 3, 2] (.raise 295 307 [5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 271 [2] (.raise 287 293 [7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 277 [2, 3, 2, 5, 2] (.raise 286 293 [2, 7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 281 [2, 3, 2] (.tooSmall) (.tooSmall))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked89 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨67,4,false⟩] 173 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨67,4,false⟩, ⟨229,1,false⟩],353), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨67,4,false⟩],233)]) ?_ (tree := (.prime 179 [2, 5, 2, 3, 2] (.raise 697 701 [17, 2, 3, 2] (.exp 4 (.force 4 29 (.above)) (.raise 713 719 [23, 2, 5, 2, 3, 2] (.tooSmall)))) (.prime 181 [2] (.raise 626 631 [2, 3, 2, 17, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 592 593 [2] (.exp 4 (.force 4 7 (.above)) (.raise 603 607 [3, 2, 5, 2] (.tooSmall)))) (.prime 193 [2] (.raise 513 521 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 492 499 [2, 17, 2, 3, 2, 7, 2] (.exp 4 (.force 4 97 (.above)) (.prime 503 [2, 3, 2] (.above) (.tooSmall)))) (.prime 199 [2] (.raise 468 479 [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 463 463 [] (.prime 467 [2, 3, 2] (.above) (.tooSmall))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 408 409 [2] (.prime 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.exp 5 (.force 5 41 (.above)) (.exp 2 (.force 2 7 (.above)) (.above))) (.tooSmall))) (.prime 227 [2, 3, 2] (.raise 370 373 [2, 7, 2] (.tooSmall)) (.prime 229 [2] (.raise 359 359 [] (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 233 [2, 3, 2] (.raise 352 353 [2] (.assume 0)) (.assume 1)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked87
    · exact checked88
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked90 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨71,4,false⟩, ⟨149,1,false⟩] 739 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.tooSmall) (.raise 758 761 [2, 3, 2] (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked91 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨71,4,false⟩] 199 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 332 337 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 303 307 [3, 2, 5, 2] (.tooSmall)) (.prime 227 [2, 3, 2] (.raise 281 281 [] (.prime 283 [2] (.exp 5 (.force 5 47 (.above)) (.above)) (.tooSmall))) (.prime 229 [2] (.raise 275 277 [5, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 271 271 [] (.exp 4 (.force 4 23 (.above)) (.raise 272 277 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 239 [2, 5, 2, 3, 2] (.raise 265 269 [5, 2, 3, 2] (.tooSmall)) (.prime 241 [2] (.raise 259 263 [7, 2, 3, 2] (.tooSmall)) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.raise 256 257 [2] (.exp 4 (.force 4 11 (.above)) (.prime 263 [2, 7, 2, 3, 2] (.exp 5 (.force 5 43 (.above)) (.above)) (.tooSmall)))) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked92 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨71,4,false⟩] 151 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨71,4,false⟩],199)]) ?_ (tree := (.prime 157 [2, 3, 2, 5, 2] (.raise 710 719 [2, 3, 2, 23, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 587 587 [] (.exp 4 (.force 4 79 (.above)) (.raise 601 601 [] (.exp 1 (.force 1 19 (.above)) (.raise 602 607 [2, 3, 2, 5, 2] (.tooSmall)))))) (.prime 167 [2, 3, 2] (.raise 527 541 [17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 489 491 [3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 437 439 [19, 2] (.exp 4 (.force 4 29 (.above)) (.raise 443 443 [] (.exp 1 (.force 1 19 (.above)) (.prime 449 [2, 5, 2, 3, 2] (.above) (.tooSmall)))))) (.prime 181 [2] (.raise 408 409 [2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 393 397 [3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.raise 398 401 [2, 3, 2] (.tooSmall)))) (.prime 193 [2] (.raise 357 359 [3, 2] (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 347 347 [] (.exp 4 (.force 4 97 (.above)) (.raise 350 353 [2, 3, 2] (.tooSmall)))) (.prime 199 [2] (.raise 335 337 [5, 2] (.exp 4 (.force 4 11 (.above)) (.raise 338 347 [2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)))) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked91
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked93 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨73,3,false⟩, ⟨173,1,true⟩] 373 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 29 (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked94 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨73,3,false⟩, ⟨173,2,false⟩] 373 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 378 379 [2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked95 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨73,3,false⟩] 179 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 181 [2] (.raise 352 353 [2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 341 347 [11, 2, 7, 2, 3, 2] (.tooSmall)) (.prime 193 [2] (.raise 313 313 [] (.exp 1 (.force 1 19 (.above)) (.prime 317 [2, 3, 2] (.exp 5 (.force 5 157 (.above)) (.above)) (.tooSmall)))) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 305 307 [5, 2] (.exp 4 (.force 4 97 (.above)) (.raise 308 311 [2, 3, 2] (.tooSmall)))) (.prime 199 [2] (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 294 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 271 271 [] (.prime 277 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.prime 227 [2, 3, 2] (.raise 253 257 [11, 2, 3, 2] (.tooSmall)) (.prime 229 [2] (.raise 248 251 [2, 3, 2] (.tooSmall)) (.prime 233 [2, 3, 2] (.raise 245 251 [5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 239 [2, 5, 2, 3, 2] (.raise 240 241 [2] (.exp 4 (.tooSmall) (.prime 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.exp 5 (.force 5 11 (.above)) (.above)) (.tooSmall)))) (.tooSmall)))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked96 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩, ⟨131,2,false⟩] 137 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 545 547 [5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked97 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩, ⟨179,2,false⟩, ⟨257,1,false⟩] 263 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 43 (.above)) (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked98 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 251 251 [] (.exp 4 (.force 4 7 (.above)) (.raise 253 257 [11, 2, 3, 2] (.tooSmall)))) (.prime 193 [2] (.raise 235 239 [5, 2, 3, 2] (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 231 233 [3, 2] (.tooSmall)) (.prime 199 [2] (.raise 226 227 [2] (.exp 4 (.force 4 11 (.above)) (.prime 229 [2] (.above) (.tooSmall)))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 224 227 [2, 3, 2] (.tooSmall)) (.tooSmall)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked99 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩] 137 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩, ⟨179,2,false⟩, ⟨257,1,false⟩],263), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩],181)]) ?_ (tree := (.prime 139 [2] (.raise 449 449 [] (.exp 4 (.force 4 23 (.above)) (.raise 460 461 [2] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 7 (.above)) (.prime 463 [2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall))))))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 439 439 [] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 499 (.tooSmall)) (.prime 443 [2, 3, 2] (.above) (.tooSmall))))) (.prime 151 [2] (.raise 356 359 [2, 3, 2] (.exp 4 (.tooSmall) (.raise 362 367 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 350 353 [2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 318 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 299 307 [13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 286 293 [2, 7, 2, 17, 2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 268 269 [2] (.exp 4 (.force 4 29 (.above)) (.raise 270 271 [2] (.tooSmall)))) (.prime 181 [2] (.raise 257 257 [] (.exp 1 (.force 1 19 (.above)) (.prime 263 [2, 7, 2, 3, 2] (.assume 0) (.tooSmall)))) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked97
    · exact checked98
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked100 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨83,4,false⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 217 223 [7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 193 [2] (.raise 205 211 [5, 2, 3, 2, 11, 2] (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 199 [2] (.exp 4 (.force 4 11 (.above)) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.above) (.tooSmall))) (.tooSmall))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked101 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨83,4,false⟩] 109 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨83,4,false⟩],181)]) ?_ (tree := (.prime 113 [2, 3, 2] (.raise 1017 1019 [3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 1112 1117 [2, 3, 2, 5, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 766 769 [2, 13, 2] (.exp 4 (.force 4 19 (.above)) (.raise 815 821 [5, 2, 19, 2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 452 457 [2, 3, 2, 5, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 408 409 [2] (.tooSmall)) (.prime 139 [2] (.raise 352 353 [2] (.exp 4 (.force 4 23 (.above)) (.raise 358 359 [2] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 7 (.above)) (.prime 367 [2, 19, 2, 3, 2, 5, 2] (.above) (.tooSmall))))))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 345 347 [3, 2] (.tooSmall)) (.prime 151 [2] (.raise 292 293 [2] (.exp 4 (.tooSmall) (.raise 296 307 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 288 293 [2, 17, 2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 266 269 [2, 3, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 252 257 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 243 251 [3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 230 233 [2, 3, 2] (.tooSmall)) (.prime 181 [2] (.raise 222 223 [2] (.tooSmall)) (.assume 0))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked100
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked102 : Closed 13 [⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨89,1,true⟩, ⟨127,4,false⟩] 317 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 5 (.force 5 53 (.above)) (.above)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked103 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,1,true⟩] 131 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 137 [2, 7, 2, 3, 2] (.raise 294 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 139 [2] (.raise 264 269 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 260 263 [2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 229 229 [] (.exp 4 (.exp 1 (.force 1 19 (.above)) (.prime 233 [2, 3, 2] (.exp 5 (.force 5 23 (.above)) (.above)) (.tooSmall))) (.raise 231 233 [3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 226 227 [2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 212 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 204 211 [2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 198 199 [2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 189 191 [3, 2] (.tooSmall)) (.prime 181 [2] (.raise 183 191 [3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.tooSmall)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked104 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,3,false⟩, ⟨137,1,true⟩] 277 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 23 (.above))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked105 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,3,false⟩, ⟨137,2,false⟩] 277 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.force 1 19 (.above)) (.prime 281 [2, 3, 2] (.exp 5 (.force 5 139 (.above)) (.above)) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked106 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,3,false⟩] 139 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 269 269 [] (.exp 1 (.force 1 19 (.above)) (.prime 271 [2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 151 [2] (.raise 235 239 [5, 2, 3, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.raise 233 233 [] (.exp 1 (.force 1 19 (.above)) (.prime 239 [2, 5, 2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall)))) (.prime 163 [2, 3, 2, 7, 2] (.raise 218 223 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 167 [2, 3, 2] (.raise 209 211 [11, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 203 211 [7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 193 193 [] (.exp 4 (.force 4 29 (.above)) (.raise 195 197 [3, 2] (.tooSmall)))) (.prime 181 [2] (.raise 187 191 [11, 2, 3, 2] (.tooSmall)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall) (.tooSmall))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked107 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,2,false⟩] 97 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,3,false⟩, ⟨137,1,true⟩],277), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,3,false⟩, ⟨137,2,false⟩],277), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,3,false⟩],139)]) ?_ (tree := (.exp 3 (.force 3 8011 (.tooSmall)) (.prime 101 [2, 3, 2] (.raise 1469 1471 [13, 2] (.exp 4 (.force 4 7 (.above)) (.raise 1737 1741 [3, 2, 37, 2] (.exp 4 (.force 4 3169 (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.raise 1742 1747 [2, 3, 2, 5, 2] (.tooSmall))))))) (.prime 103 [2] (.raise 922 929 [2, 13, 2, 5, 2, 3, 2] (.exp 4 (.force 4 17 (.above)) (.raise 1012 1013 [2] (.exp 4 (.force 4 10303 (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.raise 1014 1019 [2, 5, 2, 3, 2] (.tooSmall))))))) (.prime 107 [2, 3, 2] (.raise 846 853 [2, 7, 2, 3, 2, 23, 2] (.tooSmall)) (.prime 109 [2] (.raise 646 647 [2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 554 557 [2, 3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 581 587 [7, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 470 479 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 488 491 [2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 330 331 [2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 305 307 [5, 2] (.tooSmall)) (.prime 139 [2] (.raise 273 277 [3, 2, 5, 2] (.exp 4 (.assume 0) (.assume 1))) (.assume 2)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked104
    · exact checked105
    · exact checked106
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked108 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨97,3,false⟩, ⟨151,2,false⟩] 157 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 191 191 [] (.prime 193 [2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked109 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨97,3,false⟩] 157 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 163 [2, 3, 2, 7, 2] (.raise 181 181 [] (.exp 4 (.force 4 79 (.above)) (.raise 182 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))) (.prime 167 [2, 3, 2] (.raise 175 179 [5, 2, 3, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.tooSmall) (.tooSmall))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked110 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨101,3,false⟩, ⟨151,2,false⟩] 157 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 177 179 [3, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked111 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨101,3,false⟩] 157 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 163 [2, 3, 2, 7, 2] (.raise 168 173 [2, 13, 2, 3, 2] (.tooSmall)) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked112 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨107,2,false⟩, ⟨109,2,false⟩] 269 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 275 277 [5, 2] (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked113 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨107,2,false⟩] 113 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 248 251 [2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 253 257 [11, 2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 193 193 [] (.exp 3 (.force 3 7 (.above)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.exp 5 (.force 5 97 (.above)) (.above)) (.tooSmall))))) (.prime 139 [2] (.raise 179 179 [] (.exp 4 (.force 4 23 (.above)) (.raise 181 181 [] (.exp 3 (.force 3 7 (.above)) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.exp 5 (.force 5 7 (.above)) (.above)) (.tooSmall)))))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 178 179 [2] (.tooSmall)) (.prime 151 [2] (.raise 162 163 [2] (.exp 4 (.tooSmall) (.raise 164 167 [2, 3, 2] (.tooSmall)))) (.exp 3 (.force 3 7 (.above)) (.prime 157 [2, 3, 2, 5, 2] (.raise 161 163 [7, 2] (.tooSmall)) (.tooSmall)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked114 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨113,2,false⟩, ⟨139,2,false⟩] 149 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 163 163 [] (.prime 167 [2, 3, 2] (.above) (.tooSmall)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked115 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨113,2,false⟩] 149 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 151 [2] (.exp 4 (.tooSmall) (.prime 157 [2, 3, 2, 5, 2] (.above) (.tooSmall))) (.tooSmall))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked116 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 109 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨113,2,false⟩, ⟨139,2,false⟩],149), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨113,2,false⟩],149)]) ?_ (tree := (.prime 113 [2, 3, 2] (.exp 3 (.force 3 11 (.above)) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 238 239 [2] (.exp 4 (.force 4 19 (.above)) (.raise 242 251 [2, 3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 195 197 [3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 187 191 [11, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 174 179 [2, 5, 2, 3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 172 173 [2] (.tooSmall)) (.prime 151 [2] (.raise 158 163 [2, 3, 2, 7, 2] (.tooSmall)) (.prime 157 [2, 3, 2, 5, 2] (.prime 163 [2, 3, 2, 7, 2] (.exp 5 (.force 5 79 (.above)) (.above)) (.tooSmall)) (.tooSmall))))))))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 3 (.force 3 19 (.above)) (.prime 131 [2, 3, 2] (.raise 184 191 [2, 5, 2, 11, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 176 179 [2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 165 167 [3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.assume 0) (.assume 1)))))) (.prime 131 [2, 3, 2] (.prime 137 [2, 7, 2, 3, 2] (.raise 150 151 [2] (.tooSmall)) (.prime 139 [2] (.raise 142 149 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall) (.tooSmall)))) (.prime 137 [2, 7, 2, 3, 2] (.tooSmall) (.tooSmall)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked114
    · exact checked115
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked117 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 103 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨107,2,false⟩, ⟨109,2,false⟩],269), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨107,2,false⟩],113), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],109)]) ?_ (tree := (.prime 107 [2, 3, 2] (.prime 109 [2] (.raise 323 331 [17, 2, 5, 2, 3, 2, 7, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 299 307 [13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 272 277 [2, 3, 2, 5, 2] (.exp 4 (.force 4 19 (.above)) (.raise 278 281 [2, 3, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 218 223 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 208 211 [2, 11, 2] (.tooSmall)) (.exp 3 (.force 3 3571 (.tooSmall)) (.prime 139 [2] (.raise 192 193 [2] (.exp 4 (.force 4 23 (.above)) (.raise 194 197 [2, 3, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 190 191 [2] (.tooSmall)) (.prime 151 [2] (.raise 173 173 [] (.exp 4 (.prime 179 [2, 5, 2, 3, 2] (.exp 5 (.force 5 29 (.above)) (.above)) (.tooSmall)) (.raise 174 179 [2, 5, 2, 3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 171 173 [3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.exp 4 (.force 4 79 (.above)) (.raise 164 167 [2, 3, 2] (.tooSmall))) (.tooSmall)))))))))))) (.prime 109 [2] (.prime 113 [2, 3, 2] (.raise 269 269 [] (.exp 4 (.force 4 11 (.above)) (.assume 0))) (.assume 1)) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked112
    · exact checked113
    · exact checked116
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked118 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 101 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨101,3,false⟩, ⟨151,2,false⟩],157), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨101,3,false⟩],157), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],103)]) ?_ (tree := (.prime 103 [2] (.exp 3 (.force 3 17 (.above)) (.prime 107 [2, 3, 2] (.raise 395 397 [5, 2] (.tooSmall)) (.prime 109 [2] (.raise 345 347 [3, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 317 317 [] (.exp 4 (.force 4 11 (.above)) (.raise 326 331 [2, 3, 2, 7, 2] (.tooSmall)))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 288 293 [2, 17, 2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 294 307 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.tooSmall)))) (.exp 3 (.force 3 10303 (.tooSmall)) (.prime 131 [2, 3, 2] (.raise 228 229 [2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 216 223 [2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 139 [2] (.raise 199 199 [] (.exp 4 (.force 4 23 (.above)) (.raise 202 211 [2, 7, 2, 5, 2, 3, 2, 11, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 197 197 [] (.exp 1 (.force 1 19 (.above)) (.prime 199 [2] (.exp 5 (.force 5 11 (.above)) (.above)) (.tooSmall)))) (.prime 151 [2] (.raise 179 179 [] (.exp 4 (.prime 181 [2] (.above) (.tooSmall)) (.raise 180 181 [2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.assume 0) (.assume 1))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked110
    · exact checked111
    · exact checked117
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked119 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 97 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨97,3,false⟩, ⟨151,2,false⟩],157), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨97,3,false⟩],157), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],101)]) ?_ (tree := (.prime 101 [2, 3, 2] (.exp 3 (.force 3 7 (.above)) (.prime 103 [2] (.raise 494 499 [2, 3, 2, 7, 2] (.exp 4 (.force 4 17 (.above)) (.raise 519 521 [3, 2] (.tooSmall)))) (.prime 107 [2, 3, 2] (.raise 472 479 [2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 109 [2] (.raise 402 409 [2, 13, 2, 3, 2, 11, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 365 367 [5, 2] (.exp 4 (.force 4 11 (.above)) (.raise 376 379 [2, 13, 2] (.tooSmall)))) (.exp 3 (.force 3 3169 (.tooSmall)) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 326 331 [2, 3, 2, 7, 2] (.exp 4 (.force 4 19 (.above)) (.raise 335 337 [5, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 252 257 [2, 11, 2, 3, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 237 239 [3, 2] (.tooSmall)) (.prime 139 [2] (.raise 217 223 [7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 215 223 [5, 2, 7, 2, 3, 2, 13, 2] (.tooSmall)) (.prime 151 [2] (.raise 193 193 [] (.exp 4 (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))) (.raise 195 197 [3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.assume 0) (.assume 1)))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked108
    · exact checked109
    · exact checked118
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked120 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 89 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨89,1,true⟩, ⟨127,4,false⟩],317), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,1,true⟩],131), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨89,2,false⟩],97), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],97)]) ?_ (tree := (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.exp 3 (.prime 101 [2, 3, 2] (.raise 1239 1249 [3, 2, 17, 2, 11, 2, 3, 2, 29, 2] (.exp 4 (.force 4 7 (.above)) (.raise 1425 1427 [3, 2] (.exp 4 (.force 4 3169 (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.raise 1428 1429 [2] (.tooSmall))))))) (.prime 103 [2] (.raise 826 827 [2] (.exp 4 (.force 4 17 (.above)) (.raise 898 907 [2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 107 [2, 3, 2] (.raise 764 769 [2, 3, 2, 13, 2] (.tooSmall)) (.prime 109 [2] (.raise 597 599 [3, 2] (.tooSmall)) (.prime 113 [2, 3, 2] (.raise 518 521 [2, 3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 541 541 [] (.exp 4 (.force 4 7 (.above)) (.exp 1 (.force 1 19 (.above)) (.raise 542 547 [2, 3, 2, 5, 2] (.tooSmall))))))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 444 449 [2, 5, 2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 460 461 [2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 317 317 [] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 5419 (.tooSmall)) (.assume 0)))) (.assume 1)))))))) (.assume 2)) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked102
    · exact checked103
    · exact checked107
    · exact checked119
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked121 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 83 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨83,4,false⟩],109), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],89)]) ?_ (tree := (.prime 89 [2, 5, 2, 3, 2] (.raise 99 101 [3, 2] (.exp 3 (.force 3 19 (.above)) (.prime 103 [2] (.raise 3799 3803 [29, 2, 3, 2] (.exp 4 (.force 4 17 (.above)) (.raise 6019 6029 [13, 2, 3, 2, 19, 2, 5, 2, 3, 2] (.exp 4 (.force 4 10303 (.tooSmall)) (.raise 6054 6067 [2, 5, 2, 3, 2, 73, 2, 11, 2, 3, 2, 5, 2] (.exp 1 (.force 1 19 (.above)) (.raise 6069 6073 [3, 2, 13, 2] (.exp 2 (.force 2 7 (.above)) (.raise 6076 6079 [2, 59, 2] (.exp 1 (.force 1 11 (.above)) (.exp 1 (.prime 6089 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.above) (.tooSmall)) (.raise 6080 6089 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall))))))))))))) (.prime 107 [2, 3, 2] (.raise 2776 2777 [2] (.exp 4 (.force 4 3571 (.tooSmall)) (.raise 2783 2789 [11, 2, 5, 2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 2791 [2] (.exp 5 (.force 5 31 (.above)) (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.above)))) (.tooSmall)))))))) (.prime 109 [2] (.raise 1376 1381 [2, 3, 2, 7, 2] (.tooSmall)) (.assume 0)))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked101
    · exact checked120
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked122 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 79 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩, ⟨131,2,false⟩],137), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨79,4,false⟩],137), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],83)]) ?_ (tree := (.prime 83 [2, 3, 2] (.raise 105 107 [3, 2] (.exp 3 (.force 3 7 (.above)) (.prime 109 [2] (.raise 9182 9187 [2, 3, 2, 5, 2] (.exp 4 (.force 4 7 (.above)) (.raise 9251 9257 [11, 2, 19, 2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.raise 9286 9293 [2, 37, 2, 7, 2, 3, 2] (.exp 2 (.force 2 7 (.above)) (.raise 9303 9311 [3, 2, 5, 2, 41, 2, 3, 2] (.exp 1 (.force 1 11 (.above)) (.exp 1 (.exp 2 (.tooSmall) (.prime 9319 [2, 67, 2, 3, 2, 7, 2] (.above) (.tooSmall))) (.exp 2 (.prime 9319 [2, 67, 2, 3, 2, 7, 2] (.above) (.tooSmall)) (.raise 9313 9319 [67, 2, 3, 2, 7, 2] (.tooSmall)))))))))))) (.prime 113 [2, 3, 2] (.raise 2737 2741 [7, 2, 3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 3547 3547 [] (.exp 4 (.force 4 7 (.above)) (.raise 3556 3557 [2] (.exp 1 (.force 1 19 (.above)) (.raise 3562 3571 [2, 7, 2, 5, 2, 3, 2, 43, 2] (.tooSmall)))))))) (.prime 127 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.raise 1455 1459 [3, 2, 31, 2] (.exp 4 (.force 4 19 (.above)) (.raise 1640 1657 [2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 131 [2, 3, 2] (.raise 628 631 [2, 17, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.assume 0) (.assume 1)))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked96
    · exact checked99
    · exact checked121
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked123 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 73 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨73,3,false⟩, ⟨173,1,true⟩],373), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨73,3,false⟩, ⟨173,2,false⟩],373), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨73,3,false⟩],179), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],79)]) ?_ (tree := (.prime 79 [2, 3, 2, 7, 2] (.raise 116 127 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.exp 3 (.force 3 37 (.above)) (.exp 3 (.force 3 1801 (.prime 131 [2, 3, 2] (.above) (.tooSmall))) (.prime 131 [2, 3, 2] (.raise 1856 1861 [2, 3, 2, 11, 2] (.tooSmall)) (.prime 137 [2, 7, 2, 3, 2] (.raise 1280 1283 [2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 854 857 [2, 3, 2] (.exp 4 (.force 4 23 (.above)) (.raise 895 907 [5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 817 821 [19, 2, 3, 2] (.tooSmall)) (.prime 151 [2] (.raise 570 571 [2] (.exp 4 (.tooSmall) (.raise 585 587 [3, 2] (.tooSmall)))) (.prime 157 [2, 3, 2, 5, 2] (.raise 556 557 [2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 477 479 [3, 2] (.exp 4 (.force 4 79 (.above)) (.raise 487 487 [] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 8269 (.tooSmall)) (.prime 491 [2, 3, 2] (.above) (.tooSmall))))))) (.prime 167 [2, 3, 2] (.raise 437 439 [19, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 410 419 [2, 3, 2, 7, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 179 [2, 5, 2, 3, 2] (.raise 373 373 [] (.exp 4 (.assume 0) (.assume 1))) (.assume 2)))))))))))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked93
    · exact checked94
    · exact checked95
    · exact checked122
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked124 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 71 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨71,4,false⟩, ⟨149,1,false⟩],739), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨71,4,false⟩],151), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],73)]) ?_ (tree := (.prime 73 [2] (.raise 124 127 [2, 5, 2] (.exp 3 (.force 3 5113 (.prime 131 [2, 3, 2] (.above) (.tooSmall))) (.prime 131 [2, 3, 2] (.raise 6778 6779 [2] (.exp 1 (.force 1 19 (.above)) (.raise 6797 6803 [7, 2, 13, 2, 3, 2] (.exp 4 (.force 4 5419 (.above)) (.raise 6820 6823 [2, 19, 2] (.exp 2 (.force 2 7 (.above)) (.raise 6828 6829 [2] (.exp 1 (.force 1 11 (.above)) (.raise 6832 6833 [2] (.exp 1 (.prime 6841 [2, 5, 2, 3, 2, 7, 2] (.exp 5 (.force 5 17 (.above)) (.exp 2 (.tooSmall) (.above))) (.tooSmall)) (.prime 6841 [2, 5, 2, 3, 2, 7, 2] (.exp 5 (.force 5 17 (.above)) (.above)) (.tooSmall)))))))))))) (.prime 137 [2, 7, 2, 3, 2] (.raise 2565 2579 [3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 139 [2] (.raise 1283 1283 [] (.exp 4 (.force 4 23 (.above)) (.raise 1376 1381 [2, 3, 2, 7, 2] (.tooSmall)))) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.raise 1201 1201 [] (.exp 1 (.force 1 19 (.above)) (.raise 1202 1213 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2] (.tooSmall)))) (.prime 151 [2] (.raise 734 739 [2, 3, 2, 11, 2] (.assume 0)) (.assume 1)))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked90
    · exact checked92
    · exact checked123
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked125 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 67 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,true⟩, ⟨67,4,false⟩, ⟨167,2,false⟩],839), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨67,4,false⟩, ⟨167,2,false⟩],839), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨67,4,false⟩],173), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],71)]) ?_ (tree := (.prime 71 [2, 3, 2] (.raise 139 139 [] (.exp 3 (.force 3 7 (.above)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.prime 151 [2] (.raise 1961 1973 [37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 2149 2153 [7, 2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 7 (.above)) (.exp 2 (.force 2 7 (.above)) (.raise 2154 2161 [2, 5, 2, 3, 2, 17, 2] (.tooSmall)))))))) (.prime 157 [2, 3, 2, 5, 2] (.raise 1803 1811 [3, 2, 5, 2, 13, 2, 3, 2] (.tooSmall)) (.prime 163 [2, 3, 2, 7, 2] (.raise 1177 1181 [11, 2, 3, 2] (.exp 4 (.force 4 79 (.above)) (.raise 1235 1237 [5, 2] (.exp 1 (.force 1 19 (.above)) (.exp 4 (.force 4 8269 (.tooSmall)) (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1249 [2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2] (.exp 5 (.force 5 619 (.above)) (.above)) (.tooSmall))))))))) (.prime 167 [2, 3, 2] (.raise 957 967 [3, 2, 7, 2, 31, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 173 [2, 13, 2, 3, 2] (.raise 838 839 [2] (.exp 1 (.force 1 19 (.above)) (.exp 2 (.assume 0) (.assume 1)))) (.assume 2))))))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked85
    · exact checked86
    · exact checked89
    · exact checked124
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked126 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 61 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,true⟩, ⟨61,3,false⟩, ⟨193,2,false⟩],1951), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,6,false⟩, ⟨61,3,false⟩, ⟨193,2,false⟩],1951), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨61,3,false⟩],197), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],67)]) ?_ (tree := (.prime 67 [2, 3, 2, 5, 2] (.raise 167 167 [] (.exp 3 (.force 3 31 (.above)) (.raise 175 179 [5, 2, 3, 2] (.exp 3 (.force 3 97 (.above)) (.prime 181 [2] (.raise 9474 9479 [2, 5, 2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.raise 9511 9511 [] (.exp 2 (.force 2 7 (.above)) (.raise 9528 9533 [2, 13, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 9544 9547 [2, 5, 2] (.exp 1 (.force 1 11 (.above)) (.raise 9552 9587 [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2] (.tooSmall)))))))))) (.prime 191 [2, 3, 2, 5, 2, 11, 2, 3, 2] (.raise 5051 5051 [] (.exp 4 (.force 4 7 (.above)) (.raise 5966 5981 [2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.exp 2 (.force 2 7 (.above)) (.raise 5987 5987 [] (.exp 4 (.force 4 79 (.above)) (.raise 5993 6007 [13, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2] (.tooSmall))))))))) (.prime 193 [2] (.raise 2181 2203 [3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2] (.tooSmall)) (.exp 1 (.force 1 19 (.above)) (.prime 197 [2, 3, 2] (.raise 1854 1861 [2, 5, 2, 3, 2, 11, 2] (.exp 4 (.force 4 97 (.above)) (.raise 1951 1951 [] (.exp 2 (.assume 0) (.assume 1))))) (.assume 2)))))))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked78
    · exact checked79
    · exact checked84
    · exact checked125
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked127 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 59 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨59,4,false⟩, ⟨211,4,false⟩],2557), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨59,4,false⟩],223), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],61)]) ?_ (tree := (.prime 61 [2] (.raise 194 197 [2, 3, 2] (.exp 3 (.force 3 3541 (.raise 206 211 [2, 3, 2, 11, 2] (.tooSmall))) (.exp 1 (.force 1 19 (.above)) (.prime 199 [2] (.raise 12704 12713 [2, 3, 2, 97, 2, 71, 2, 3, 2] (.exp 4 (.force 4 11 (.above)) (.raise 18839 18839 [] (.exp 2 (.force 2 7 (.above)) (.raise 18907 18911 [7, 2, 3, 2] (.exp 4 (.force 4 19 (.above)) (.raise 18954 18959 [2, 5, 2, 3, 2] (.exp 1 (.force 1 11 (.above)) (.raise 18984 19001 [2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2] (.tooSmall)))))))))) (.prime 211 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.raise 9583 9587 [7, 2, 3, 2] (.exp 2 (.force 2 7 (.above)) (.raise 9601 9601 [] (.exp 1 (.force 1 11 (.above)) (.raise 9608 9613 [2, 3, 2, 7, 2] (.exp 4 (.force 4 13267 (.tooSmall)) (.raise 9620 9623 [2, 3, 2] (.exp 1 (.tooSmall) (.exp 2 (.tooSmall) (.prime 9629 [2, 5, 2, 3, 2] (.above) (.tooSmall))))))))))) (.prime 223 [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2] (.raise 2554 2557 [2, 5, 2] (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.exp 4 (.force 4 31 (.above)) (.assume 0))))) (.assume 1))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked72
    · exact checked77
    · exact checked126
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked128 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 53 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,12,true⟩, ⟨13,6,true⟩, ⟨53,1,true⟩, ⟨283,4,false⟩],238181), ([⟨3,2,true⟩, ⟨5,13,false⟩, ⟨13,6,true⟩, ⟨53,1,true⟩, ⟨283,4,false⟩],238223), ([⟨3,2,true⟩, ⟨5,9,false⟩, ⟨13,5,false⟩, ⟨53,1,true⟩],293), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩, ⟨53,2,false⟩],283), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],59)]) ?_ (tree := (.prime 59 [2, 5, 2, 3, 2] (.raise 282 283 [2] (.exp 3 (.exp 1 (.force 1 19 (.above)) (.prime 293 [2, 3, 2, 7, 2, 17, 2, 3, 2] (.raise 220486 220511 [2, 29, 2, 79, 2, 3, 2, 7, 2, 5, 2, 3, 2, 311, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 2 (.force 2 7 (.above)) (.raise 230193 230203 [3, 2, 5, 2, 11, 2, 3, 2, 211, 2] (.exp 1 (.force 1 11 (.above)) (.raise 234617 234629 [17, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2] (.exp 4 (.force 4 73 (.above)) (.raise 237071 237071 [] (.exp 1 (.exp 2 (.prime 237073 [2] (.above) (.tooSmall)) (.raise 237901 237901 [] (.exp 2 (.above) (.raise 237965 237967 [5, 2] (.prime 237971 [2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.tooSmall)))))) (.raise 237995 237997 [5, 2] (.exp 2 (.exp 1 (.above) (.raise 238181 238181 [] (.exp 1 (.assume 0) (.raise 238218 238223 [2, 211, 2, 3, 2] (.assume 1))))) (.raise 238832 238837 [2, 3, 2, 5, 2] (.exp 1 (.above) (.raise 239019 239023 [3, 2, 479, 2] (.exp 2 (.above) (.raise 239083 239087 [13, 2, 3, 2] (.exp 1 (.prime 239119 [2, 47, 2, 3, 2, 373, 2, 5, 2, 3, 2, 7, 2, 181, 2, 3, 2, 5, 2, 11, 2, 3, 2, 157, 2, 7, 2, 3, 2, 487, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.tooSmall)) (.raise 239121 239137 [3, 2, 43, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2] (.tooSmall)))))))))))))))))) (.assume 2))) (.assume 3))) (.assume 4))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked53
    · exact checked54
    · exact checked62
    · exact checked71
    · exact checked127
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked129 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩] 47 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,11,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩, ⟨1373,2,false⟩],724721), ([⟨3,2,true⟩, ⟨5,10,false⟩, ⟨13,6,false⟩, ⟨47,4,false⟩],1381), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],53)]) ?_ (tree := (.prime 53 [2, 7, 2, 3, 2] (.raise 1351 1361 [7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (.exp 3 (.force 3 37 (.above)) (.raise 1369 1373 [37, 2, 3, 2] (.exp 1 (.force 1 19 (.above)) (.exp 2 (.force 2 7 (.above)) (.exp 1 (.force 1 11 (.above)) (.prime 1381 [2, 5, 2, 3, 2, 7, 2] (.raise 523563 523571 [3, 2, 5, 2, 11, 2, 3, 2] (.exp 4 (.force 4 229 (.above)) (.raise 724687 724721 [31, 2, 3, 2, 11, 2, 17, 2, 3, 2, 59, 2, 281, 2, 3, 2, 7, 2, 5, 2, 3, 2, 353, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2] (.exp 1 (.exp 2 (.exp 3 (.force 3 11 (.above)) (.raise 726983 726983 [] (.exp 4 (.force 4 1886503 (.tooSmall)) (.raise 727187 727189 [19, 2] (.tooSmall))))) (.raise 732495 732497 [3, 2] (.exp 3 (.force 3 11 (.above)) (.raise 734841 734849 [3, 2, 41, 2, 5, 2, 3, 2] (.exp 2 (.above) (.raise 735453 735461 [3, 2, 5, 2, 127, 2, 3, 2] (.exp 4 (.force 4 1886503 (.tooSmall)) (.raise 735662 735673 [2, 3, 2, 5, 2, 433, 2, 3, 2, 37, 2] (.prime 735689 [2, 3, 2, 223, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 735697 [2, 11, 2, 3, 2, 5, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.prime 735719 [2, 3, 2, 23, 2, 199, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.exp 2 (.force 2 61 (.above)) (.above)) (.tooSmall)))))))))))) (.assume 0))))) (.assume 1)))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked9
    · exact checked52
    · exact checked128
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked130 : Closed 13 [⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,4,false⟩] 47 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,5,false⟩],47)]) ?_ (tree := (.exp 2 (.force 2 30941 (.prime 53 [2, 7, 2, 3, 2] (.raise 1408 1409 [2] (.exp 4 (.force 4 37 (.above)) (.raise 1427 1427 [] (.exp 1 (.force 1 19 (.above)) (.raise 1428 1429 [2] (.tooSmall)))))) (.prime 59 [2, 5, 2, 3, 2] (.raise 285 293 [3, 2, 7, 2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 316 317 [2] (.exp 4 (.force 4 7 (.above)) (.exp 1 (.force 1 19 (.above)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 5 (.tooSmall) (.above)) (.tooSmall))))))) (.prime 61 [2] (.raise 195 197 [3, 2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 168 173 [2, 13, 2, 3, 2] (.exp 4 (.force 4 31 (.above)) (.raise 176 179 [2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 139 139 [] (.exp 4 (.force 4 7 (.above)) (.prime 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.above) (.tooSmall)))) (.prime 73 [2] (.raise 125 127 [5, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 116 127 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 83 [2, 3, 2] (.raise 106 107 [2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 99 101 [3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.tooSmall) (.tooSmall)))))))))))) (.assume 0))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked129
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked131 : Closed 13 [⟨3,2,true⟩, ⟨5,6,false⟩, ⟨13,3,false⟩] 47 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,4,false⟩],47)]) ?_ (tree := (.exp 2 (.above) (.exp 1 (.force 1 19531 (.exp 2 (.force 2 30941 (.tooSmall)) (.prime 53 [2, 7, 2, 3, 2] (.raise 1426 1427 [2] (.exp 4 (.force 4 37 (.above)) (.raise 1446 1447 [2] (.tooSmall)))) (.prime 59 [2, 5, 2, 3, 2] (.raise 285 293 [3, 2, 7, 2, 17, 2, 3, 2] (.exp 4 (.tooSmall) (.raise 317 317 [] (.exp 4 (.force 4 7 (.above)) (.prime 331 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.exp 5 (.exp 2 (.force 2 7 (.above)) (.exp 4 (.above) (.above))) (.above)) (.tooSmall)))))) (.prime 61 [2] (.raise 196 197 [2] (.tooSmall)) (.prime 67 [2, 3, 2, 5, 2] (.raise 168 173 [2, 13, 2, 3, 2] (.exp 4 (.force 4 31 (.above)) (.raise 176 179 [2, 3, 2] (.tooSmall)))) (.prime 71 [2, 3, 2] (.raise 140 149 [2, 3, 2, 11, 2, 5, 2, 3, 2] (.tooSmall)) (.prime 73 [2] (.raise 125 127 [5, 2] (.tooSmall)) (.prime 79 [2, 3, 2, 7, 2] (.raise 116 127 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.tooSmall)) (.prime 83 [2, 3, 2] (.raise 106 107 [2] (.tooSmall)) (.prime 89 [2, 5, 2, 3, 2] (.raise 99 101 [3, 2] (.tooSmall)) (.prime 97 [2, 7, 2, 3, 2, 5, 2] (.tooSmall) (.tooSmall))))))))))))) (.exp 1 (.above) (.assume 0))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked130
  · decide +kernel

set_option maxRecDepth 1000 in
private theorem checked_two : Closed 13 [⟨3,2,true⟩, ⟨5,6,false⟩, ⟨13,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩, ⟨167,2,false⟩],6379), ([⟨3,2,true⟩, ⟨5,8,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩],173), ([⟨3,2,true⟩, ⟨5,6,false⟩, ⟨13,3,false⟩],47)]) ?_ (tree := (.raise 35 37 [5, 2] (.exp 2 (.force 2 7 (.above)) (.raise 44 47 [2, 3, 2] (.exp 2 (.force 2 61 (.raise 155 157 [5, 2] (.exp 3 (.force 3 31 (.above)) (.raise 162 163 [2] (.exp 1 (.force 1 19531 (.exp 3 (.force 3 97 (.above)) (.prime 167 [2, 3, 2] (.above) (.tooSmall)))) (.exp 3 (.force 3 97 (.above)) (.exp 1 (.above) (.prime 167 [2, 3, 2] (.raise 110390 110419 [2, 3, 2, 101, 2, 5, 2, 3, 2, 53, 2, 113, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 109, 2] (.exp 1 (.force 1 19 (.above)) (.raise 115618 115631 [2, 7, 2, 11, 2, 3, 2, 5, 2, 43, 2, 3, 2] (.exp 4 (.force 4 7 (.above)) (.raise 118789 118799 [11, 2, 3, 2, 211, 2, 5, 2, 3, 2] (.exp 1 (.force 1 11 (.above)) (.raise 119956 119963 [2, 139, 2, 7, 2, 3, 2] (.exp 3 (.above) (.raise 120987 120997 [3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.exp 1 (.exp 3 (.force 3 131 (.above)) (.raise 121004 121007 [2, 3, 2] (.tooSmall))) (.raise 121227 121229 [3, 2] (.exp 1 (.above) (.raise 121276 121283 [2, 13, 2, 23, 2, 3, 2] (.exp 3 (.force 3 131 (.above)) (.raise 121293 121309 [3, 2, 5, 2, 11, 2, 3, 2, 101, 2, 7, 2, 3, 2, 29, 2] (.tooSmall)))))))))))))))) (.prime 173 [2, 13, 2, 3, 2] (.raise 6374 6379 [2, 3, 2, 7, 2] (.assume 0)) (.assume 1)))))))))) (.assume 2)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked1
    · exact checked5
    · exact checked131
  · decide +kernel

private theorem two_excluded {n : ℕ} (odd : Odd n) (card : n.primeFactors.card = 6)
    (no7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 2) (e5 : 6 ≤ n.factorization 5)
    (d13 : 13 ∣ n) (no11 : ¬ 11 ∣ n) (perf : Nat.Perfect n) : False := by
  have d3 := (Nat.prime_three.dvd_iff_one_le_factorization perf.2.ne').mpr (by omega)
  have p5 : Nat.Prime 5 := by decide
  have d5 := (p5.dvd_iff_one_le_factorization perf.2.ne').mpr (by omega)
  have p13 : Nat.Prime 13 := by decide
  have m3 := member_of_dvd perf Nat.prime_three d3
  have m5 := member_of_dvd perf p5 d5
  have m13 := member_of_dvd perf p13 d13
  have pos13 := exponent_pos_of_dvd perf p13 d13
  apply upper_model perf odd card _ _ _ _ _ checked_two
  · decide
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m13
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, e3.ge, fun _ => e3, valid_exp perf odd m3⟩
    · exact ⟨by decide, e5, by simp, valid_exp perf odd m5⟩
    · exact ⟨by decide, pos13, by simp, valid_exp perf odd m13⟩
  · decide
  · intro p hp hnew
    have h := lower_floor odd no7 hp (fun h => hnew (by simp [h])) (fun h => hnew (by simp [h]))
    have d := Nat.dvd_of_mem_primeFactors hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hn11 : p ≠ 11 := fun h => no11 (h ▸ d)
    have hn13 : p ≠ 13 := fun h => hnew (by simp [h])
    have hn15 : p ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ pp)
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    omega

end SixPrimeChains

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1.H1 := by
  intro n odd card no7 e3 e5 d13 no11 perf
  exact SixPrimeChains.two_excluded odd card no7 e3 e5 d13 no11 perf
