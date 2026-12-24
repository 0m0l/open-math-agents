import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_516513_R2_H1_R3_H1_R1_H4_R1_H2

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

private def ValidExp (p e : ℕ) : Prop := p % 4 = 3 → Even e

private def firstExp (p : ℕ) : ℕ := if p % 4 = 3 then 2 else 1

private theorem nextExp_le {p e a : ℕ} (valid : ValidExp p a)
    (checked : p % 4 = 3 → e % 2 = 0) (lb : e ≤ a) (ne : a ≠ e) :
    e + firstExp p ≤ a := by
  unfold firstExp
  split
  next h =>
    have ha := Nat.even_iff.mp (valid h)
    have he := checked h
    omega
  next => omega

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
  p.Prime ∧ p % 2 = 1 ∧ p ≠ skip ∧ lo ≤ p ∧ firstExp p ≤ f p ∧ ValidExp p (f p)

private def geom (p e : ℕ) : ℕ := ∑ i ∈ range (e+1), p^i

private structure SupportClosed (f : ℕ → ℕ) (ps : List ℕ) : Prop where
  factor : ∀ p ∈ ps, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ geom p (f p) → q ∈ ps
  four : ∀ p ∈ ps, ¬ 4 ∣ geom p (f p)

private theorem SupportClosed.perm {f : ℕ → ℕ} {ps qs : List ℕ}
    (h : SupportClosed f ps) (perm : ps.Perm qs) : SupportClosed f qs := by
  constructor
  · intro p hp q qp ne2 hd
    exact perm.subset (h.factor p (perm.symm.subset hp) q qp ne2 hd)
  · intro p hp
    exact h.four p (perm.symm.subset hp)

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


private def checkOddGap (skip a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
      decide (a = skip ∨ 2 ≤ d ∧ d < a ∧ a % d = 0) && checkOddGap skip (a+2) ds

private def gap (skip a b : ℕ) (ds : List ℕ) : Bool :=
  let first := a + (if a % 2 = 0 then 1 else 0)
  decide (b ≤ first+2*ds.length) && checkOddGap skip first ds

private theorem checkOddGap_sound {skip a q : ℕ} {ds : List ℕ}
    (verified : checkOddGap skip a ds = true)
    (ha : a % 2 = 1) (hq : q % 2 = 1) (lo : a ≤ q) (hi : q < a+2*ds.length)
    (hp : q.Prime) (hn : q ≠ skip) : False := by
  induction ds generalizing a with
  | nil => simp at hi; omega
  | cons d ds ih =>
    simp only [checkOddGap, Bool.and_eq_true, decide_eq_true_eq] at verified
    by_cases eq : q = a
    · subst q
      obtain ⟨hl, hu, hd⟩ := verified.1.resolve_left hn
      have eq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)
      omega
    · apply ih verified.2 (by omega) (by omega)
      simp only [List.length_cons] at hi
      omega

private theorem gap_sound {skip a b q : ℕ} {ds : List ℕ} (verified : gap skip a b ds = true)
    (lo : a ≤ q) (hi : q < b) (hp : q.Prime) (hn : q ≠ skip) (odd : q % 2 = 1) : False := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at verified
  apply checkOddGap_sound verified.2 _ odd _ (lt_of_lt_of_le hi verified.1) hp hn
  · split <;> omega
  · split <;> omega

private theorem split_exp {rs ts : List Row} {skip p e lo : ℕ}
    (he : p % 4 = 3 → e % 2 = 0)
    (same : Closed skip (rs ++ ⟨p,e,true⟩ :: ts) lo)
    (higher : Closed skip (rs ++ ⟨p,e+firstExp p,false⟩ :: ts) lo) :
    Closed skip (rs ++ ⟨p,e,false⟩ :: ts) lo := by
  intro f ps m
  have hr := m.rows ⟨p,e,false⟩ (by simp)
  obtain ⟨hp, hle, _, hev⟩ := hr
  have hf := hev
  rcases eq_or_ne (f p) e with eq | ne
  · apply same f ps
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
        · exact ⟨hp.two_le, he, by simp, even⟩
      · intro q hq
        obtain ⟨qp, qo, qne, _, exp, ev⟩ := m.remain q (by simp [hq])
        have lt := before q hq
        exact ⟨qp, qo, qne, by
          by_contra! h
          exact gap_sound hg (by omega) h qp qne qo, exp, ev⟩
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
      exact gap_sound hg (by omega) h qp qne qo, exp, ev⟩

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
    have qexp : primeRatio q 1 ≤ primeRatio q (f q) := primeRatio_mono hp.two_le (by unfold firstExp at he; split at he <;> omega)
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
    exact gap_sound hg lb h hp hne ho, he, hev⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private def forcedPrimes : List {q : ℕ // q.Prime} :=
  [⟨5, by norm_num⟩,
   ⟨7, by norm_num⟩,
   ⟨11, by norm_num⟩,
   ⟨13, by norm_num⟩,
   ⟨17, by norm_num⟩,
   ⟨19, by norm_num⟩,
   ⟨23, by norm_num⟩,
   ⟨29, by norm_num⟩,
   ⟨31, by norm_num⟩,
   ⟨37, by norm_num⟩,
   ⟨41, by norm_num⟩,
   ⟨43, by norm_num⟩,
   ⟨47, by norm_num⟩,
   ⟨53, by norm_num⟩,
   ⟨59, by norm_num⟩,
   ⟨61, by norm_num⟩,
   ⟨67, by norm_num⟩,
   ⟨73, by norm_num⟩,
   ⟨79, by norm_num⟩,
   ⟨97, by norm_num⟩,
   ⟨103, by norm_num⟩,
   ⟨107, by norm_num⟩,
   ⟨109, by norm_num⟩,
   ⟨113, by norm_num⟩,
   ⟨127, by norm_num⟩,
   ⟨137, by norm_num⟩,
   ⟨139, by norm_num⟩,
   ⟨151, by norm_num⟩,
   ⟨157, by norm_num⟩,
   ⟨199, by norm_num⟩,
   ⟨211, by norm_num⟩,
   ⟨229, by norm_num⟩,
   ⟨269, by norm_num⟩,
   ⟨271, by norm_num⟩,
   ⟨307, by norm_num⟩,
   ⟨313, by norm_num⟩,
   ⟨331, by norm_num⟩,
   ⟨337, by norm_num⟩,
   ⟨367, by norm_num⟩,
   ⟨379, by norm_num⟩,
   ⟨397, by norm_num⟩,
   ⟨409, by norm_num⟩,
   ⟨439, by norm_num⟩,
   ⟨499, by norm_num⟩,
   ⟨569, by norm_num⟩,
   ⟨571, by norm_num⟩,
   ⟨577, by norm_num⟩,
   ⟨619, by norm_num⟩,
   ⟨631, by norm_num⟩,
   ⟨691, by norm_num⟩,
   ⟨701, by norm_num⟩,
   ⟨757, by norm_num⟩,
   ⟨811, by norm_num⟩,
   ⟨911, by norm_num⟩,
   ⟨991, by norm_num⟩,
   ⟨1093, by norm_num⟩,
   ⟨1123, by norm_num⟩,
   ⟨1373, by norm_num⟩,
   ⟨1597, by norm_num⟩,
   ⟨1723, by norm_num⟩,
   ⟨1801, by norm_num⟩,
   ⟨1871, by norm_num⟩,
   ⟨2801, by norm_num⟩,
   ⟨3169, by norm_num⟩,
   ⟨3541, by norm_num⟩,
   ⟨3571, by norm_num⟩,
   ⟨3851, by norm_num⟩,
   ⟨4733, by norm_num⟩,
   ⟨5113, by norm_num⟩,
   ⟨5419, by norm_num⟩,
   ⟨6343, by norm_num⟩,
   ⟨8011, by norm_num⟩,
   ⟨10303, by norm_num⟩,
   ⟨13267, by norm_num⟩,
   ⟨13963, by norm_num⟩,
   ⟨17293, by norm_num⟩,
   ⟨24571, by norm_num⟩,
   ⟨28099, by norm_num⟩,
   ⟨30941, by norm_num⟩,
   ⟨45319, by norm_num⟩,
   ⟨88741, by norm_num⟩,
   ⟨292561, by norm_num⟩,
   ⟨732541, by norm_num⟩,
   ⟨797161, by norm_num⟩,
   ⟨5229043, by norm_num⟩]

private def primeCheck (q : ℕ) : Bool := decide (q ∈ forcedPrimes.map Subtype.val)

private theorem primeCheck_sound {q : ℕ} (h : primeCheck q = true) : q.Prime := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true h)
  exact r.property

private theorem force_prime {rs : List Row} {r : Row} {skip lo q : ℕ}
    (hr : r ∈ rs) (fixed : r.fixed = true) (qp : q.Prime) (ne2 : q ≠ 2)
    (fresh : q ∉ rs.map Row.prime) (hd : q ∣ geom r.prime r.exp)
    (later : ¬ (q < lo ∨ 6 ≤ rs.length) → Closed skip (rs ++ [⟨q,firstExp q,false⟩]) lo) :
    Closed skip rs lo := by
  intro f ps m
  have hrEq := (m.rows r hr).2.2.1 fixed
  have seen : q ∈ ps := by
    have link := m.support.factor r.prime (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r,hr,rfl⟩)))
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
    · exact ⟨qp.two_le, qgood.2.2.2.2.1, by simp, qgood.2.2.2.2.2⟩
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
  | high
  | low
  | exp (index : ℕ) (same higher : Tree)
  | prime (next : ℕ) (ds : List ℕ) (hit miss : Tree)
  | raise (cutoff next : ℕ) (ds : List ℕ) (later : Tree)
  | four (index : ℕ)
  | force (index q : ℕ) (later : Tree)
  | assume (index : ℕ)

private abbrev State := List Row × ℕ

private def check (skip : ℕ) (hyp : List State) : Tree → List Row → ℕ → Bool
  | .high, rs, _ => decide (2 * (boundsFrac false rs).den < (boundsFrac false rs).num)
  | .low, rs, p =>
      let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
      decide (2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den)
  | .exp i same higher, rs, p =>
      if h : i < rs.length then
        let r := rs[i]
        decide (r.fixed = false ∧ (r.prime % 4 = 3 → r.exp % 2 = 0)) &&
        check skip hyp same (rs.take i ++ {r with fixed := true} :: rs.drop (i+1)) p &&
        check skip hyp higher (rs.take i ++ {r with exp := r.exp+firstExp r.prime} :: rs.drop (i+1)) p
      else false
  | .prime next ds hit miss, rs, p =>
      gap skip (p+1) next ds && check skip hyp hit (rs ++ [⟨p,firstExp p,false⟩]) next &&
        check skip hyp miss rs next
  | .raise cutoff next ds later, rs, p =>
      let b := (boundsFrac false rs).mul (limitFrac cutoff)
      decide (2 ≤ cutoff ∧ 2*b.den < b.num) &&
      gap skip cutoff next ds && check skip hyp later rs next
  | .four i, rs, _ =>
      if h : i < rs.length then
        let r := rs[i]
        decide (r.fixed = true ∧ geom r.prime r.exp % 4 = 0)
      else false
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
  | high =>
    intro f ps m
    obtain ⟨pos, val⟩ := boundsFrac_sound m.rows false
    have h := Fraction.more pos (of_decide_eq_true verified)
    rw [val] at h
    exact close_over h f ps m
  | low =>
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
      obtain ⟨⟨⟨fix, even⟩, hs⟩, hh⟩ := verified
      have shape : rs.take i ++ rs[i] :: rs.drop (i+1) = rs := by
        have hd : rs.drop i = rs[i] :: rs.drop (i+1) := List.drop_eq_getElem_cons h
        rw [← hd, List.take_append_drop]
      have splitResult := split_exp (rs := rs.take i) (ts := rs.drop (i+1)) even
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
  | four i =>
    simp only [check] at verified
    split at verified
    next hi =>
      obtain ⟨fixed, hd⟩ : rs[i].fixed = true ∧ geom rs[i].prime rs[i].exp % 4 = 0 :=
        of_decide_eq_true verified
      intro f ps m
      have row := List.getElem_mem (l := rs) hi
      have h := m.support.four rs[i].prime
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨rs[i], row, rfl⟩)))
      rw [(m.rows _ row).2.2.1 fixed] at h
      exact h (Nat.dvd_of_mod_eq_zero hd)
    next _ => simp at verified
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


private theorem upper_model {n skip lo : ℕ} {rs : List Row}
    (perf : Nat.Perfect n) (odd : Odd n) (card : n.primeFactors.card = 6)
    (nd : (rs.map Row.prime).Nodup)
    (mem : ∀ r ∈ rs, r.prime ∈ n.primeFactors)
    (fits : ∀ r ∈ rs, r.Fits n.factorization)
    (skipAbsent : ∀ p ∈ n.primeFactors, p ∉ rs.map Row.prime → p ≠ skip)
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
    have valid : ValidExp p (n.factorization p) := even_prime_exp perf odd
    have positive := pp.factorization_pos_of_dvd perf.2.ne' pd
    have lowerExp : firstExp p ≤ n.factorization p := by
      unfold firstExp
      split
      next h =>
        have he := Nat.even_iff.mp (valid h)
        omega
      next => omega
    exact ⟨pp, Nat.odd_iff.mp (pp.odd_of_ne_two pne2),
      skipAbsent p member pnew, floor p member pnew, lowerExp, valid⟩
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
    constructor
    · intro p hp q qp ne2 hd
      exact (contains q).2 (Nat.mem_primeFactors.mpr ⟨qp,
        factor_from_geom perf ((contains p).1 hp) qp ne2 hd, perf.2.ne'⟩)
    · intro p hp
      exact four_geom_impossible perf odd ((contains p).1 hp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked0 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,1,false⟩] 47 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.low) (.raise 58 59 [] (.exp 4 (.force 4 61 (.low)) (.exp 4 (.four 4) (.exp 4 (.force 4 30941 (.low)) (.prime 61 [] (.high) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked1 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩] 17 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 19 [] (.raise 25 29 [5, 3] (.low)) (.prime 23 [3] (.exp 4 (.force 4 127 (.low)) (.prime 29 [5, 3] (.high) (.low))) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked2 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,10,false⟩, ⟨11,8,false⟩, ⟨557,2,false⟩] 17657 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 17659 17659 [] (.exp 4 (.force 4 6343 (.high)) (.raise 17660 17669 [3, 17, 5, 3] (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked3 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨593,2,false⟩] 6029 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.force 3 43 (.high)) (.raise 6030 6037 [37, 3, 5] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked4 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨653,1,false⟩] 3109 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 109 (.high)) (.raise 3114 3119 [5, 3] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked5 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨727,2,false⟩] 733 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 2096 2099 [3] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked6 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,8,false⟩, ⟨773,2,false⟩] 1789 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1801 [3, 11, 5, 3, 7] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked7 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 997 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1009 [3, 7, 17, 3, 19] (.raise 1175 1181 [5, 11, 3] (.low)) (.prime 1013 [3] (.raise 1159 1163 [19, 3] (.low)) (.prime 1019 [5, 3] (.raise 1153 1153 [] (.exp 4 (.prime 1163 [3, 13, 19, 3] (.exp 5 (.force 5 577 (.high)) (.high)) (.low)) (.raise 1155 1163 [3, 13, 19, 3] (.low)))) (.prime 1021 [] (.raise 1147 1151 [31, 3] (.low)) (.prime 1031 [3, 5, 13, 3] (.raise 1143 1151 [3, 5, 31, 3] (.low)) (.prime 1033 [] (.raise 1132 1151 [11, 5, 3, 17, 7, 3, 5, 31, 3] (.low)) (.prime 1039 [3, 17] (.raise 1129 1129 [] (.exp 4 (.force 4 47 (.high)) (.raise 1130 1151 [3, 11, 5, 3, 17, 7, 3, 5, 31, 3] (.low)))) (.prime 1049 [3, 7, 5, 3] (.raise 1123 1123 [] (.prime 1129 [3, 7] (.high) (.low))) (.prime 1051 [] (.raise 1110 1117 [11, 3, 5] (.low)) (.prime 1061 [3, 5, 7, 3] (.raise 1109 1109 [] (.prime 1117 [11, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.prime 1063 [] (.raise 1097 1097 [] (.exp 4 (.force 4 59 (.high)) (.raise 1098 1103 [7, 3] (.low)))) (.prime 1069 [3, 11] (.raise 1096 1097 [] (.low)) (.prime 1087 [3, 29, 5, 3, 13, 23, 3, 5] (.raise 1089 1091 [3] (.low)) (.low))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked8 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 857 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],997)]) ?_ (tree := (.prime 859 [] (.raise 1455 1459 [3, 31] (.low)) (.prime 863 [3] (.raise 1452 1453 [] (.low)) (.prime 877 [5, 3, 11, 13, 3, 5] (.raise 1440 1447 [11, 3, 5] (.low)) (.prime 881 [3] (.raise 1400 1409 [3, 23, 5, 3] (.low)) (.prime 883 [] (.raise 1390 1399 [13, 7, 3, 11] (.low)) (.prime 887 [3] (.raise 1388 1399 [3, 13, 7, 3, 11] (.low)) (.prime 907 [7, 3, 19, 5, 3, 29, 17, 3, 5] (.raise 1378 1381 [7] (.low)) (.prime 911 [3] (.raise 1332 1361 [31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3] (.low)) (.prime 919 [11, 3, 7] (.raise 1324 1327 [5] (.low)) (.prime 929 [3, 13, 5, 3] (.raise 1307 1307 [] (.prime 1319 [7, 3, 13, 5, 3] (.high) (.low))) (.prime 937 [7, 3, 5] (.raise 1286 1289 [3] (.low)) (.prime 941 [3] (.raise 1271 1277 [31, 19, 3] (.low)) (.prime 947 [23, 3] (.raise 1263 1277 [3, 5, 7, 3, 31, 19, 3] (.low)) (.prime 953 [13, 3] (.raise 1255 1259 [5, 3] (.low)) (.prime 967 [5, 3, 7, 31, 3, 5] (.raise 1242 1249 [11, 3, 29] (.low)) (.prime 971 [3] (.raise 1221 1223 [3] (.low)) (.prime 977 [7, 3] (.raise 1215 1217 [3] (.low)) (.prime 983 [11, 3] (.raise 1204 1213 [5, 17, 3, 7] (.low)) (.prime 991 [5, 3, 23] (.raise 1196 1201 [3, 11] (.low)) (.prime 997 [3, 5] (.raise 1185 1187 [3] (.low)) (.assume 0)))))))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked7
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked9 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 787 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],857)]) ?_ (tree := (.prime 797 [3, 7, 13, 3] (.raise 1718 1721 [3] (.low)) (.prime 809 [17, 3, 11, 5, 3] (.raise 1667 1667 [] (.exp 4 (.force 4 19 (.high)) (.raise 1672 1693 [7, 5, 3, 23, 41, 3, 5, 7, 3, 19] (.low)))) (.prime 811 [] (.raise 1617 1619 [3] (.exp 4 (.force 4 5 (.high)) (.raise 1621 1621 [] (.prime 1627 [3, 5] (.exp 5 (.force 5 811 (.high)) (.high)) (.low))))) (.prime 821 [3, 5, 19, 3] (.raise 1613 1613 [] (.prime 1619 [5, 3] (.exp 5 (.force 5 269 (.high)) (.high)) (.low))) (.prime 823 [] (.raise 1571 1571 [] (.exp 4 (.force 4 137 (.high)) (.raise 1575 1579 [3, 19] (.low)))) (.prime 827 [3] (.raise 1568 1571 [3] (.low)) (.prime 829 [] (.raise 1553 1553 [] (.prime 1559 [5, 3] (.exp 5 (.force 5 37 (.high)) (.high)) (.low))) (.prime 839 [3, 7, 5, 3] (.raise 1543 1543 [] (.exp 4 (.force 4 5 (.high)) (.raise 1546 1549 [7] (.low)))) (.prime 853 [29, 3, 5, 7, 3, 23] (.raise 1513 1523 [17, 3, 37, 7, 3] (.low)) (.prime 857 [3] (.raise 1466 1471 [3, 13] (.low)) (.assume 0)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked8
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked10 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 733 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,8,false⟩, ⟨773,2,false⟩],1789), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],787)]) ?_ (tree := (.prime 739 [3, 11] (.raise 2039 2039 [] (.exp 4 (.force 4 367 (.high)) (.raise 2047 2053 [23, 3, 7] (.low)))) (.prime 743 [3] (.raise 2002 2003 [] (.low)) (.prime 751 [5, 3, 7] (.raise 1973 1973 [] (.exp 3 (.force 3 43 (.high)) (.prime 1979 [5, 3] (.exp 5 (.force 5 47 (.high)) (.high)) (.low)))) (.prime 757 [3, 5] (.raise 1919 1931 [19, 17, 3, 5, 41, 3] (.low)) (.prime 761 [3] (.raise 1874 1877 [3] (.exp 4 (.force 4 379 (.high)) (.raise 1881 1889 [3, 7, 5, 3] (.low)))) (.prime 769 [7, 3, 13] (.raise 1850 1861 [3, 17, 5, 3, 11] (.low)) (.prime 773 [3] (.raise 1805 1811 [5, 13, 3] (.exp 4 (.force 4 5 (.high)) (.exp 3 (.force 3 43 (.high)) (.prime 1823 [7, 3, 23, 17, 3] (.exp 2 (.force 2 19 (.high)) (.exp 4 (.force 4 31 (.high)) (.high))) (.low))))) (.prime 787 [5, 3, 19, 11, 3, 5] (.raise 1783 1783 [] (.exp 4 (.force 4 43 (.high)) (.raise 1788 1789 [] (.exp 3 (.force 3 43 (.high)) (.assume 0))))) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked6
    · exact checked9
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked11 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 659 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨727,2,false⟩],733), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],733)]) ?_ (tree := (.prime 661 [] (.raise 2985 2999 [3, 29, 7, 3, 41, 5, 3] (.low)) (.prime 673 [3, 5, 23, 3, 11] (.raise 2925 2927 [3] (.exp 4 (.force 4 331 (.high)) (.raise 2944 2953 [5, 7, 3, 13] (.low)))) (.prime 677 [3] (.raise 2711 2711 [] (.exp 4 (.force 4 337 (.high)) (.raise 2727 2729 [3] (.low)))) (.prime 683 [7, 3] (.raise 2648 2657 [3, 11, 7, 3] (.exp 4 (.force 4 113 (.high)) (.raise 2663 2663 [] (.exp 3 (.force 3 43 (.high)) (.raise 2664 2671 [5, 3, 17] (.low)))))) (.prime 691 [5, 3, 13] (.raise 2574 2579 [5, 3] (.low)) (.prime 701 [3, 5, 17, 3] (.raise 2467 2467 [] (.exp 3 (.force 3 43 (.high)) (.prime 2473 [3, 7] (.high) (.low)))) (.prime 709 [19, 3, 7] (.raise 2336 2339 [3] (.exp 4 (.low) (.raise 2347 2347 [] (.exp 3 (.force 3 43 (.high)) (.prime 2351 [3] (.high) (.low)))))) (.prime 719 [3, 23, 5, 3] (.raise 2251 2251 [] (.exp 4 (.force 4 5 (.high)) (.raise 2261 2267 [7, 31, 3] (.low)))) (.prime 727 [7, 3, 5] (.raise 2165 2179 [5, 11, 3, 13, 41, 3, 7] (.low)) (.prime 733 [3, 17] (.assume 0) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked5
    · exact checked10
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked12 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 599 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨653,1,false⟩],3109), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],659)]) ?_ (tree := (.prime 601 [] (.raise 5470 5471 [] (.exp 3 (.force 3 43 (.high)) (.raise 5472 5477 [13, 3] (.low)))) (.prime 607 [3, 5] (.raise 5232 5233 [] (.exp 4 (.force 4 43 (.high)) (.raise 5309 5309 [] (.exp 3 (.force 3 43 (.high)) (.raise 5310 5323 [47, 3, 5, 13, 3, 17] (.low)))))) (.prime 613 [3, 13] (.raise 4882 4889 [19, 5, 3] (.low)) (.prime 617 [3] (.raise 4471 4481 [17, 3, 5, 11, 3] (.exp 4 (.force 4 307 (.high)) (.raise 4525 4547 [5, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3] (.low)))) (.prime 619 [] (.raise 4270 4271 [] (.exp 4 (.force 4 103 (.high)) (.raise 4318 4327 [7, 29, 3, 5] (.low)))) (.prime 631 [3, 7, 5, 3, 17] (.raise 4222 4229 [41, 5, 3] (.low)) (.prime 641 [3, 5, 7, 3] (.raise 3737 3739 [37] (.low)) (.prime 643 [] (.raise 3392 3407 [3, 5, 43, 3, 19, 41, 3] (.exp 4 (.force 4 107 (.high)) (.raise 3420 3433 [11, 3, 5, 23, 3, 47] (.low)))) (.prime 647 [3] (.raise 3364 3371 [5, 7, 3] (.low)) (.prime 653 [11, 3] (.raise 3259 3259 [] (.exp 3 (.force 3 43 (.high)) (.prime 3271 [3, 13, 5, 3, 7] (.high) (.low)))) (.prime 659 [5, 3] (.raise 3092 3109 [3, 5, 19, 3, 7, 29, 3, 13] (.assume 0)) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked4
    · exact checked11
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked13 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩] 563 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨593,2,false⟩],6029), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],599)]) ?_ (tree := (.prime 569 [5, 3] (.raise 13180 13183 [7] (.exp 3 (.force 3 43 (.high)) (.raise 13189 13217 [11, 3, 79, 5, 3, 67, 43, 3, 5, 47, 3, 11, 73, 3] (.low)))) (.prime 571 [] (.raise 10234 10243 [5, 29, 3, 7] (.exp 4 (.force 4 5 (.high)) (.raise 10567 10567 [] (.exp 3 (.force 3 43 (.high)) (.raise 10573 10589 [97, 3, 7, 71, 3, 19, 5, 3] (.low)))))) (.prime 577 [3, 5] (.raise 9921 9923 [3] (.exp 3 (.force 3 43 (.high)) (.raise 9926 9929 [3] (.exp 2 (.force 2 19 (.high)) (.prime 9931 [] (.exp 5 (.force 5 5 (.high)) (.exp 4 (.force 4 103 (.high)) (.exp 2 (.force 2 1123 (.high)) (.exp 3 (.force 3 19 (.high)) (.high))))) (.low)))))) (.prime 587 [3, 7, 11, 3] (.raise 8194 8209 [5, 7, 3, 59, 13, 3, 29] (.exp 4 (.force 4 17 (.high)) (.raise 8400 8419 [31, 3, 5, 7, 3, 13, 47, 3, 19] (.low)))) (.prime 593 [19, 3] (.raise 6729 6733 [3, 53] (.low)) (.prime 599 [5, 3] (.raise 5927 5927 [] (.exp 4 (.exp 3 (.force 3 43 (.high)) (.raise 5929 5939 [7, 3, 17, 5, 3] (.low))) (.raise 6028 6029 [] (.assume 0)))) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked3
    · exact checked12
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked14 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨11,2,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,10,false⟩, ⟨11,8,false⟩, ⟨557,2,false⟩],17657), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨11,6,false⟩],563)]) ?_ (tree := (.raise 384 389 [5, 3] (.exp 3 (.force 3 19 (.high)) (.raise 537 541 [3, 7] (.exp 3 (.force 3 5 (.high)) (.exp 2 (.force 2 29 (.high)) (.prime 547 [3, 5] (.raise 144464 144479 [3, 73, 13, 3, 7, 5, 3] (.exp 4 (.force 4 271 (.high)) (.raise 284756 284759 [3] (.exp 3 (.force 3 43 (.high)) (.raise 288944 288947 [3] (.exp 2 (.force 2 19 (.high)) (.raise 290985 290987 [3] (.exp 4 (.force 4 13963 (.high)) (.raise 291519 291521 [3] (.exp 2 (.force 2 1123 (.high)) (.raise 291562 291563 [] (.exp 3 (.force 3 19 (.high)) (.raise 291597 291619 [3, 7, 17, 3, 5, 163, 3, 331, 7, 3, 23] (.low)))))))))))))) (.prime 557 [3, 19, 7, 3] (.raise 41974 41981 [5, 13, 3] (.exp 3 (.force 3 43 (.high)) (.raise 42064 42071 [5, 23, 3] (.exp 2 (.force 2 19 (.high)) (.raise 42107 42131 [13, 17, 3, 23, 5, 3, 7, 73, 3, 5, 103, 3] (.low)))))) (.prime 563 [13, 3] (.raise 16688 16691 [3] (.exp 4 (.force 4 31 (.high)) (.raise 17635 17657 [5, 3, 31, 13, 3, 5, 7, 3, 19, 127, 3] (.exp 3 (.force 3 43 (.high)) (.exp 2 (.force 2 19 (.high)) (.assume 0)))))) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked2
    · exact checked13
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked15 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨73,1,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 106 107 [] (.exp 4 (.force 4 37 (.high)) (.raise 108 109 [] (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked16 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨13,1,true⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [3] (.raise 97 97 [] (.exp 4 (.force 4 43 (.high)) (.prime 101 [3] (.exp 5 (.low) (.high)) (.low)))) (.prime 89 [5, 3] (.raise 91 97 [7, 3, 5] (.low)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked17 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨13,5,false⟩] 71 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 73 [] (.raise 340 347 [11, 7, 3] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 284 293 [3, 7, 17, 3] (.exp 4 (.force 4 37 (.high)) (.raise 300 307 [7, 3, 5] (.low)))) (.prime 83 [3] (.raise 228 229 [] (.low)) (.prime 89 [5, 3] (.raise 200 211 [3, 7, 5, 3, 11] (.low)) (.prime 97 [7, 3, 5] (.raise 168 173 [13, 3] (.low)) (.prime 101 [3] (.raise 146 149 [3] (.low)) (.prime 103 [] (.raise 138 139 [] (.exp 4 (.force 4 17 (.high)) (.exp 4 (.force 4 10303 (.low)) (.prime 149 [3, 11, 5, 3] (.high) (.low))))) (.prime 107 [3] (.raise 136 137 [] (.low)) (.prime 109 [] (.raise 129 131 [3] (.low)) (.prime 113 [3] (.raise 125 127 [5] (.exp 4 (.force 4 5 (.high)) (.prime 131 [3] (.exp 4 (.force 4 571 (.high)) (.high)) (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.low) (.low)))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked18 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨13,2,false⟩] 43 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨13,5,false⟩],71)]) ?_ (tree := (.raise 57 59 [3] (.exp 3 (.force 3 61 (.raise 759 761 [3] (.exp 4 (.force 4 31 (.high)) (.raise 950 953 [3] (.exp 4 (.force 4 97 (.high)) (.raise 954 967 [5, 3, 7, 31, 3, 5] (.low))))))) (.exp 3 (.four 3) (.exp 3 (.force 3 30941 (.prime 61 [] (.exp 5 (.force 5 3541 (.high)) (.high)) (.low))) (.prime 61 [] (.raise 30397 30403 [113, 3, 7] (.exp 4 (.force 4 3541 (.high)) (.raise 35676 35677 [] (.exp 2 (.force 2 29 (.high)) (.raise 37257 37273 [3, 19, 7, 3, 5, 83, 3, 13] (.exp 3 (.force 3 61 (.high)) (.raise 37524 37529 [5, 3] (.exp 2 (.force 2 19 (.high)) (.raise 37558 37561 [23] (.exp 3 (.force 3 5229043 (.low)) (.raise 37579 37579 [] (.prime 37589 [3, 7, 5, 3] (.high) (.low))))))))))))) (.prime 67 [3, 5] (.raise 1160 1163 [3] (.exp 4 (.force 4 31 (.high)) (.raise 1673 1693 [7, 5, 3, 23, 41, 3, 5, 7, 3, 19] (.low)))) (.prime 71 [3] (.raise 479 479 [] (.exp 4 (.force 4 31 (.high)) (.raise 480 487 [13, 3, 5] (.low)))) (.assume 0))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked17
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked19 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨29,1,false⟩] 379 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 5 (.high)) (.raise 671 673 [11] (.exp 4 (.force 4 67 (.high)) (.raise 689 691 [13] (.exp 4 (.four 4) (.exp 2 (.force 2 4733 (.low)) (.exp 3 (.force 3 88741 (.low)) (.prime 701 [3, 5, 17, 3] (.high) (.low)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked20 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨17,4,false⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [3, 5] (.raise 264 269 [5, 3] (.low)) (.prime 41 [3] (.raise 101 101 [] (.exp 4 (.force 4 19 (.high)) (.raise 109 109 [] (.exp 4 (.force 4 67 (.high)) (.exp 2 (.force 2 29 (.high)) (.prime 113 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))))))) (.prime 43 [] (.raise 80 83 [3] (.exp 4 (.low) (.raise 84 89 [5, 3] (.low)))) (.prime 47 [3] (.raise 77 79 [7] (.low)) (.prime 53 [7, 3] (.raise 66 67 [] (.exp 4 (.force 4 37 (.high)) (.prime 71 [3] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)))) (.prime 59 [5, 3] (.low) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked21 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨17,1,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨29,1,false⟩],379), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨17,4,false⟩],31)]) ?_ (tree := (.raise 25 29 [5, 3] (.exp 3 (.prime 31 [] (.raise 164 167 [3] (.exp 4 (.force 4 5 (.high)) (.raise 202 211 [7, 5, 3, 11] (.low)))) (.prime 37 [3, 5] (.raise 138 139 [] (.exp 4 (.force 4 331 (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 149 [3, 11, 5, 3] (.high) (.low))))) (.prime 41 [3] (.raise 75 79 [3, 7] (.exp 4 (.force 4 19 (.high)) (.exp 4 (.force 4 67 (.high)) (.exp 2 (.force 2 29 (.high)) (.prime 83 [3] (.high) (.low)))))) (.prime 43 [] (.raise 63 67 [3, 5] (.low)) (.prime 47 [3] (.raise 61 61 [] (.exp 4 (.force 4 631 (.low)) (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)))) (.prime 53 [7, 3] (.raise 54 59 [5, 3] (.low)) (.low))))))) (.exp 3 (.force 3 307 (.raise 30 31 [] (.low))) (.exp 3 (.four 3) (.prime 31 [] (.raise 379 379 [] (.assume 0)) (.assume 1))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked19
    · exact checked20
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked22 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨37,1,true⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked23 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨37,2,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 64 67 [5] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked24 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨19,4,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [] (.raise 53 53 [] (.exp 4 (.prime 59 [5, 3] (.exp 5 (.low) (.high)) (.low)) (.raise 54 59 [5, 3] (.low)))) (.prime 47 [3] (.raise 51 53 [3] (.low)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked25 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨17,1,false⟩],19), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨37,1,true⟩],61), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨37,2,false⟩],61), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨19,4,false⟩],41)]) ?_ (tree := (.prime 19 [] (.assume 0) (.prime 23 [3] (.exp 3 (.force 3 127 (.raise 28 29 [] (.low))) (.prime 29 [5, 3] (.high) (.prime 31 [] (.raise 109 109 [] (.exp 4 (.force 4 5 (.high)) (.raise 124 127 [5] (.low)))) (.prime 37 [3, 5] (.raise 97 97 [] (.exp 4 (.force 4 331 (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 101 [3] (.exp 5 (.low) (.high)) (.low))))) (.prime 41 [3] (.raise 61 61 [] (.exp 4 (.assume 1) (.assume 2))) (.assume 3)))))) (.prime 29 [5, 3] (.exp 3 (.force 3 79 (.low)) (.prime 31 [] (.raise 53 53 [] (.exp 4 (.force 4 5 (.high)) (.raise 57 59 [3] (.low)))) (.prime 37 [3, 5] (.raise 50 53 [3] (.low)) (.prime 41 [3] (.low) (.low))))) (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 67 (.low)) (.prime 37 [3, 5] (.low) (.low)))) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked21
    · exact checked22
    · exact checked23
    · exact checked24
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked26 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨11,2,false⟩],13), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨73,1,false⟩],79), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,8,false⟩, ⟨13,1,true⟩],79), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩, ⟨13,2,false⟩],43), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩],17)]) ?_ (tree := (.prime 13 [] (.assume 0) (.prime 17 [3] (.raise 43 43 [] (.exp 3 (.prime 47 [3] (.high) (.prime 53 [7, 3] (.raise 641 641 [] (.exp 4 (.force 4 37 (.high)) (.raise 645 647 [3] (.low)))) (.prime 59 [5, 3] (.raise 229 229 [] (.exp 4 (.exp 2 (.force 2 29 (.high)) (.prime 233 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.raise 249 251 [3] (.low)))) (.prime 61 [] (.raise 168 173 [13, 3] (.low)) (.prime 67 [3, 5] (.raise 147 149 [3] (.exp 4 (.force 4 31 (.high)) (.raise 153 157 [3, 5] (.low)))) (.prime 71 [3] (.raise 125 127 [5] (.low)) (.prime 73 [] (.raise 113 113 [] (.exp 4 (.force 4 5113 (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 127 [5, 3, 7, 11, 3, 5] (.exp 5 (.force 5 19 (.high)) (.high)) (.low))))) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.assume 1) (.assume 2)))))))))) (.assume 3))) (.assume 4)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked14
    · exact checked15
    · exact checked16
    · exact checked18
    · exact checked25
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked27 : Closed 5 [⟨3,2,true⟩, ⟨13,1,true⟩] 7 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,1,false⟩],47), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩],17), ([⟨3,2,true⟩, ⟨13,1,true⟩, ⟨7,6,false⟩],11)]) ?_ (tree := (.force 1 7 (.raise 10 11 [] (.exp 2 (.force 2 19 (.raise 22 23 [] (.exp 3 (.force 3 127 (.raise 26 29 [3] (.low))) (.prime 29 [5, 3] (.raise 607 607 [] (.exp 4 (.force 4 79 (.high)) (.raise 639 641 [3] (.low)))) (.prime 31 [] (.raise 83 83 [] (.exp 4 (.force 4 5 (.high)) (.raise 91 97 [7, 3, 5] (.low)))) (.prime 37 [3, 5] (.raise 75 79 [3, 7] (.low)) (.prime 41 [3] (.raise 52 53 [] (.exp 4 (.low) (.raise 54 59 [5, 3] (.low)))) (.prime 43 [] (.raise 46 47 [] (.exp 4 (.low) (.exp 4 (.force 4 1723 (.low)) (.prime 53 [7, 3] (.high) (.low))))) (.low))))))))) (.exp 2 (.force 2 2801 (.prime 13 [] (.raise 433 433 [] (.exp 4 (.force 4 19 (.high)) (.raise 640 641 [] (.exp 4 (.force 4 5 (.high)) (.raise 643 643 [] (.prime 647 [3] (.high) (.low))))))) (.prime 17 [3] (.raise 44 47 [3] (.assume 0)) (.assume 1)))) (.assume 2)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked0
    · exact checked1
    · exact checked26
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked28 : Closed 5 [⟨3,2,true⟩, ⟨13,2,true⟩, ⟨61,2,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 17 [3] (.exp 5 (.low) (.high)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked29 : Closed 5 [⟨3,2,true⟩, ⟨13,2,true⟩, ⟨61,2,false⟩, ⟨7,6,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 17 [3] (.raise 950 953 [3] (.exp 4 (.exp 2 (.force 2 97 (.high)) (.raise 954 967 [5, 3, 7, 31, 3, 5] (.low))) (.high))) (.prime 19 [] (.raise 56 59 [3] (.exp 4 (.low) (.raise 68 71 [3] (.low)))) (.prime 23 [3] (.raise 47 47 [] (.exp 4 (.force 4 127 (.low)) (.exp 2 (.force 2 97 (.low)) (.prime 53 [7, 3] (.high) (.low))))) (.prime 29 [5, 3] (.raise 32 37 [3, 5] (.low)) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked30 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩] 13 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 17 [3] (.raise 59 59 [] (.exp 4 (.exp 1 (.force 1 30941 (.low)) (.prime 61 [] (.high) (.low))) (.raise 88 89 [] (.exp 4 (.force 4 61 (.high)) (.raise 92 97 [3, 5] (.low)))))) (.prime 19 [] (.raise 30 31 [] (.exp 4 (.low) (.raise 33 37 [3, 5] (.low)))) (.prime 23 [3] (.raise 27 29 [3] (.low)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked31 : Closed 5 [⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨73,1,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 284 293 [3, 7, 17, 3] (.exp 4 (.force 4 37 (.high)) (.raise 300 307 [7, 3, 5] (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked32 : Closed 5 [⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [3] (.raise 228 229 [] (.low)) (.prime 89 [5, 3] (.raise 200 211 [3, 7, 5, 3, 11] (.low)) (.prime 97 [7, 3, 5] (.raise 168 173 [13, 3] (.low)) (.prime 101 [3] (.raise 146 149 [3] (.low)) (.prime 103 [] (.raise 138 139 [] (.exp 4 (.force 4 17 (.high)) (.exp 4 (.force 4 10303 (.low)) (.prime 149 [3, 11, 5, 3] (.high) (.low))))) (.prime 107 [3] (.raise 136 137 [] (.low)) (.prime 109 [] (.raise 129 131 [3] (.low)) (.prime 113 [3] (.raise 125 127 [5] (.exp 4 (.force 4 5 (.high)) (.prime 131 [3] (.exp 4 (.force 4 571 (.high)) (.high)) (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.low) (.low))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked33 : Closed 5 [⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨107,2,true⟩] 557 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 127 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked34 : Closed 5 [⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨107,4,false⟩] 557 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.force 3 61 (.high)) (.exp 1 (.force 1 61 (.high)) (.prime 563 [13, 3] (.exp 5 (.force 5 31 (.high)) (.high)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked35 : Closed 5 [⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩] 109 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 113 [3] (.raise 487 487 [] (.exp 4 (.force 4 5 (.high)) (.raise 507 509 [3] (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 421 421 [] (.exp 4 (.force 4 19 (.high)) (.raise 435 439 [3, 19] (.low)))) (.prime 131 [3] (.raise 305 307 [5] (.low)) (.prime 137 [7, 3] (.raise 284 293 [3, 7, 17, 3] (.low)) (.prime 139 [] (.raise 255 257 [3] (.exp 4 (.force 4 23 (.high)) (.raise 259 263 [7, 3] (.low)))) (.prime 149 [3, 11, 5, 3] (.raise 252 257 [11, 3] (.low)) (.prime 151 [] (.raise 222 223 [] (.exp 4 (.force 4 5 (.high)) (.raise 225 227 [3] (.low)))) (.prime 157 [3, 5] (.raise 220 223 [13] (.low)) (.prime 163 [3, 7] (.raise 207 211 [3, 11] (.low)) (.prime 167 [3] (.raise 199 199 [] (.prime 211 [3, 7, 5, 3, 11] (.high) (.low))) (.prime 173 [13, 3] (.raise 193 193 [] (.prime 197 [3] (.exp 5 (.force 5 97 (.high)) (.high)) (.low))) (.prime 179 [5, 3] (.raise 184 191 [5, 11, 3] (.low)) (.low)))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked36 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨13,2,false⟩] 59 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨107,2,true⟩],557), ([⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨107,4,false⟩],557), ([⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩],109)]) ?_ (tree := (.raise 86 89 [3] (.exp 3 (.force 3 61 (.high)) (.exp 3 (.four 3) (.exp 3 (.force 3 30941 (.raise 90 97 [7, 3, 5] (.low))) (.exp 1 (.force 1 30941 (.raise 90 97 [7, 3, 5] (.low))) (.exp 2 (.force 2 29 (.high)) (.prime 97 [7, 3, 5] (.raise 74384 74411 [3, 73, 7, 3, 11, 5, 3, 13, 47, 3, 5, 37, 3] (.exp 4 (.force 4 5 (.high)) (.high))) (.prime 101 [3] (.raise 1075 1087 [5, 3, 13, 23, 3, 5] (.exp 4 (.low) (.raise 1212 1213 [] (.exp 4 (.force 4 3169 (.low)) (.raise 1214 1217 [3] (.low)))))) (.prime 103 [] (.raise 749 751 [7] (.exp 4 (.force 4 17 (.high)) (.raise 808 809 [] (.exp 4 (.force 4 10303 (.low)) (.exp 3 (.force 3 61 (.high)) (.exp 1 (.force 1 61 (.high)) (.prime 811 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))))))) (.prime 107 [3] (.raise 699 701 [3] (.low)) (.prime 109 [] (.raise 556 557 [] (.exp 4 (.assume 0) (.assume 1))) (.assume 2))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked33
    · exact checked34
    · exact checked35
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked37 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨31,2,false⟩] 37 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 759 761 [3] (.exp 4 (.force 4 331 (.high)) (.raise 778 787 [19, 11, 3, 5] (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked38 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩] 37 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.force 1 30941 (.low)) (.prime 41 [3] (.raise 135 137 [3] (.exp 4 (.force 4 19 (.high)) (.raise 149 149 [] (.exp 4 (.force 4 67 (.high)) (.raise 150 151 [] (.low)))))) (.prime 43 [] (.raise 100 101 [] (.exp 4 (.low) (.raise 106 107 [] (.exp 4 (.force 4 1723 (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 109 [] (.high) (.low))))))) (.prime 47 [3] (.raise 95 97 [5] (.low)) (.prime 53 [7, 3] (.raise 80 83 [3] (.low)) (.prime 59 [5, 3] (.raise 65 67 [5] (.exp 4 (.low) (.exp 4 (.force 4 409 (.low)) (.prime 71 [3] (.high) (.low))))) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked39 : Closed 5 [⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨19,4,false⟩, ⟨43,4,false⟩] 73 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 79 [3, 7] (.exp 5 (.force 5 37 (.high)) (.high)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked40 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨19,2,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨19,4,false⟩, ⟨43,4,false⟩],73)]) ?_ (tree := (.exp 3 (.force 3 127 (.raise 34 37 [5] (.low))) (.prime 31 [] (.raise 306 307 [] (.exp 4 (.force 4 5 (.high)) (.raise 473 479 [11, 5, 3] (.exp 4 (.force 4 67 (.high)) (.raise 482 487 [3, 5] (.low)))))) (.prime 37 [3, 5] (.raise 227 227 [] (.exp 4 (.force 4 331 (.low)) (.raise 229 229 [] (.exp 1 (.force 1 30941 (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 233 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))))))) (.exp 1 (.force 1 30941 (.low)) (.prime 41 [3] (.raise 95 97 [5] (.exp 4 (.low) (.raise 102 103 [] (.low)))) (.prime 43 [] (.raise 77 79 [7] (.exp 4 (.low) (.raise 80 83 [3] (.low)))) (.prime 47 [3] (.raise 73 73 [] (.exp 4 (.force 4 631 (.low)) (.exp 2 (.force 2 29 (.high)) (.assume 0)))) (.prime 53 [7, 3] (.raise 64 67 [5] (.low)) (.prime 59 [5, 3] (.low) (.low))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked39
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked41 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨19,2,false⟩],29)]) ?_ (tree := (.prime 23 [3] (.raise 27 29 [3] (.assume 0)) (.prime 29 [5, 3] (.exp 3 (.force 3 79 (.prime 31 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.prime 31 [] (.raise 78 79 [] (.exp 4 (.force 4 5 (.high)) (.raise 85 89 [5, 3] (.low)))) (.prime 37 [3, 5] (.raise 71 71 [] (.exp 4 (.force 4 331 (.low)) (.exp 1 (.force 1 30941 (.low)) (.prime 73 [] (.high) (.low))))) (.exp 1 (.force 1 30941 (.low)) (.prime 41 [3] (.raise 50 53 [3] (.low)) (.prime 43 [] (.raise 44 47 [3] (.low)) (.low))))))) (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 67 (.low)) (.prime 37 [3, 5] (.raise 43 43 [] (.exp 4 (.force 4 331 (.low)) (.exp 1 (.force 1 30941 (.low)) (.prime 47 [3] (.high) (.low))))) (.low)))) (.prime 37 [3, 5] (.low) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked40
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked42 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨31,2,false⟩],37), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩],37), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩],19)]) ?_ (tree := (.prime 19 [] (.raise 29 29 [] (.exp 3 (.prime 31 [] (.raise 5782 5783 [] (.exp 4 (.force 4 5 (.high)) (.high))) (.prime 37 [3, 5] (.assume 0) (.assume 1))) (.raise 32 37 [3, 5] (.exp 3 (.force 3 307 (.low)) (.exp 3 (.four 3) (.exp 1 (.force 1 30941 (.low)) (.prime 41 [3] (.raise 254 257 [3] (.exp 4 (.force 4 19 (.high)) (.raise 310 311 [] (.exp 4 (.force 4 67 (.high)) (.raise 312 313 [] (.low)))))) (.prime 43 [] (.raise 154 157 [5] (.exp 4 (.low) (.raise 169 173 [13, 3] (.low)))) (.prime 47 [3] (.raise 141 149 [3, 11, 5, 3] (.low)) (.prime 53 [7, 3] (.raise 110 113 [3] (.low)) (.prime 59 [5, 3] (.raise 84 89 [5, 3] (.low)) (.prime 61 [] (.raise 74 79 [3, 7] (.low)) (.prime 67 [3, 5] (.raise 70 71 [] (.exp 4 (.force 4 31 (.high)) (.exp 4 (.force 4 97 (.low)) (.prime 73 [] (.high) (.low))))) (.low)))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked37
    · exact checked38
    · exact checked41
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked43 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨73,1,false⟩],79), ([⟨3,2,true⟩, ⟨13,5,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩],79), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩, ⟨13,2,false⟩],59), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩],17)]) ?_ (tree := (.prime 13 [] (.high) (.prime 17 [3] (.raise 58 59 [] (.exp 3 (.exp 1 (.force 1 30941 (.prime 61 [] (.exp 5 (.force 5 3541 (.high)) (.high)) (.low))) (.prime 61 [] (.raise 30397 30403 [113, 3, 7] (.exp 4 (.force 4 3541 (.high)) (.raise 35676 35677 [] (.exp 2 (.force 2 29 (.high)) (.raise 37257 37273 [3, 19, 7, 3, 5, 83, 3, 13] (.exp 1 (.force 1 61 (.high)) (.raise 37524 37529 [5, 3] (.exp 2 (.force 2 19 (.high)) (.raise 37558 37561 [23] (.exp 1 (.force 1 5229043 (.low)) (.raise 37579 37579 [] (.prime 37589 [3, 7, 5, 3] (.high) (.low))))))))))))) (.prime 67 [3, 5] (.raise 1160 1163 [3] (.exp 4 (.force 4 31 (.high)) (.raise 1673 1693 [7, 5, 3, 23, 41, 3, 5, 7, 3, 19] (.low)))) (.prime 71 [3] (.raise 479 479 [] (.exp 4 (.force 4 31 (.high)) (.raise 480 487 [13, 3, 5] (.low)))) (.prime 73 [] (.raise 340 347 [11, 7, 3] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.assume 0) (.assume 1)))))))) (.assume 2))) (.assume 3)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked31
    · exact checked32
    · exact checked36
    · exact checked42
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked44 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩],13), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,6,false⟩],11)]) ?_ (tree := (.exp 2 (.force 2 19 (.raise 25 29 [5, 3] (.exp 3 (.force 3 127 (.raise 31 31 [] (.prime 37 [3, 5] (.high) (.low)))) (.prime 31 [] (.raise 162 163 [] (.exp 4 (.force 4 5 (.high)) (.raise 199 199 [] (.exp 4 (.force 4 67 (.high)) (.raise 200 211 [3, 7, 5, 3, 11] (.low)))))) (.prime 37 [3, 5] (.raise 136 137 [] (.exp 4 (.force 4 331 (.low)) (.exp 1 (.force 1 30941 (.low)) (.prime 139 [] (.exp 5 (.force 5 23 (.high)) (.high)) (.low))))) (.exp 1 (.force 1 30941 (.low)) (.prime 41 [3] (.raise 75 79 [3, 7] (.exp 4 (.low) (.exp 4 (.force 4 67 (.high)) (.prime 83 [3] (.high) (.low))))) (.prime 43 [] (.raise 63 67 [3, 5] (.low)) (.prime 47 [3] (.raise 60 61 [] (.low)) (.prime 53 [7, 3] (.raise 54 59 [5, 3] (.low)) (.low))))))))))) (.exp 2 (.force 2 2801 (.prime 13 [] (.high) (.assume 0))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked30
    · exact checked43
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked45 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨19,2,false⟩] 23 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 62 67 [3, 5] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked46 : Closed 5 [⟨3,2,true⟩, ⟨13,4,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩] 23 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 29 [5, 3] (.raise 39 41 [3] (.low)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked47 : Closed 5 [⟨3,2,true⟩, ⟨13,3,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨7,2,false⟩],11), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨19,2,false⟩],23), ([⟨3,2,true⟩, ⟨13,4,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩],23)]) ?_ (tree := (.exp 1 (.four 1) (.prime 11 [3] (.assume 0) (.prime 13 [] (.exp 2 (.force 2 7 (.high)) (.prime 17 [3] (.exp 3 (.force 3 7 (.high)) (.exp 3 (.force 3 61 (.raise 18 19 [] (.exp 4 (.force 4 31 (.low)) (.exp 2 (.force 2 5 (.high)) (.prime 23 [3] (.exp 5 (.force 5 127 (.high)) (.high)) (.low)))))) (.exp 3 (.four 3) (.exp 2 (.force 2 5 (.high)) (.prime 19 [] (.raise 78 79 [] (.exp 4 (.low) (.raise 104 107 [3] (.low)))) (.prime 23 [3] (.assume 1) (.assume 2))))))) (.exp 2 (.force 2 5 (.high)) (.prime 19 [] (.exp 3 (.prime 23 [3] (.raise 26 29 [3] (.low)) (.low)) (.exp 3 (.force 3 307 (.low)) (.exp 3 (.four 3) (.prime 23 [3] (.raise 28 29 [] (.low)) (.low))))) (.low))))) (.prime 17 [3] (.low) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked44
    · exact checked45
    · exact checked46
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked48 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨29,4,false⟩, ⟨139,4,false⟩] 29863 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.force 1 43 (.high)) (.raise 29908 29917 [11, 7, 3, 5] (.exp 3 (.force 3 732541 (.low)) (.raise 29950 29959 [61, 7, 3, 29] (.exp 2 (.force 2 19 (.high)) (.raise 29972 29983 [3, 5, 31, 3, 7] (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked49 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨29,4,false⟩] 199 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 211 [3, 7, 5, 3, 11] (.raise 451 457 [11, 3, 5] (.low)) (.prime 223 [3, 5, 7, 3, 13] (.raise 399 401 [3] (.low)) (.prime 227 [3] (.raise 362 367 [3, 5] (.low)) (.prime 229 [] (.raise 352 353 [] (.low)) (.prime 233 [3] (.raise 345 347 [3] (.exp 4 (.force 4 5 (.high)) (.raise 348 349 [] (.low)))) (.prime 239 [5, 3] (.raise 337 337 [] (.exp 4 (.force 4 13 (.high)) (.raise 339 347 [3, 11, 7, 3] (.low)))) (.prime 241 [] (.raise 327 331 [3, 7] (.low)) (.prime 251 [3, 5, 13, 3] (.raise 321 331 [3, 17, 5, 3, 7] (.low)) (.prime 257 [11, 3] (.raise 307 307 [] (.prime 311 [3] (.high) (.low))) (.prime 263 [7, 3] (.raise 297 307 [3, 13, 7, 3, 5] (.low)) (.prime 269 [5, 3] (.raise 290 293 [3] (.low)) (.prime 271 [] (.raise 282 283 [] (.exp 4 (.force 4 5 (.high)) (.prime 293 [3, 7, 17, 3] (.high) (.low)))) (.prime 277 [3, 5] (.raise 281 281 [] (.prime 283 [] (.exp 5 (.force 5 47 (.high)) (.high)) (.low))) (.low))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked50 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨29,4,false⟩] 149 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨29,4,false⟩],199)]) ?_ (tree := (.prime 151 [] (.raise 1771 1777 [7, 3, 5] (.exp 4 (.force 4 5 (.high)) (.raise 1923 1931 [3, 5, 41, 3] (.low)))) (.prime 157 [3, 5] (.raise 1641 1657 [3, 31, 5, 3, 17, 13, 3, 5] (.low)) (.prime 163 [3, 7] (.raise 1106 1109 [3] (.exp 4 (.force 4 79 (.high)) (.raise 1157 1163 [13, 19, 3] (.low)))) (.prime 167 [3] (.raise 909 911 [3] (.low)) (.prime 173 [13, 3] (.raise 801 809 [3, 11, 5, 3] (.low)) (.prime 179 [5, 3] (.raise 671 673 [11] (.exp 4 (.low) (.raise 686 691 [3, 13] (.low)))) (.prime 181 [] (.raise 605 607 [5] (.low)) (.prime 191 [3, 5, 11, 3] (.raise 573 577 [3, 5] (.exp 4 (.force 4 13 (.high)) (.raise 584 587 [3] (.low)))) (.prime 193 [] (.raise 499 499 [] (.prime 503 [3] (.high) (.low))) (.prime 197 [3] (.raise 479 479 [] (.exp 4 (.force 4 97 (.high)) (.raise 486 487 [] (.low)))) (.prime 199 [] (.raise 457 457 [] (.exp 4 (.prime 461 [3] (.exp 5 (.force 5 229 (.high)) (.high)) (.low)) (.raise 462 463 [] (.low)))) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked49
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked51 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨31,4,false⟩, ⟨137,1,true⟩] 439 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 23 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked52 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨31,4,false⟩, ⟨137,2,false⟩] 439 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 449 449 [] (.exp 4 (.force 4 37 (.high)) (.prime 457 [11, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked53 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨31,4,false⟩] 139 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 149 [3, 11, 5, 3] (.raise 428 431 [3] (.low)) (.prime 151 [] (.raise 349 349 [] (.exp 4 (.force 4 5 (.high)) (.raise 354 359 [5, 3] (.low)))) (.prime 157 [3, 5] (.raise 344 347 [3] (.low)) (.prime 163 [3, 7] (.raise 312 313 [] (.exp 4 (.force 4 79 (.high)) (.raise 316 317 [] (.low)))) (.prime 167 [3] (.raise 294 307 [5, 3, 13, 7, 3, 5] (.low)) (.prime 173 [13, 3] (.raise 282 283 [] (.low)) (.prime 179 [5, 3] (.raise 264 269 [5, 3] (.low)) (.prime 181 [] (.raise 253 257 [11, 3] (.low)) (.prime 191 [3, 5, 11, 3] (.raise 247 251 [13, 3] (.low)) (.prime 193 [] (.raise 232 233 [] (.low)) (.prime 197 [3] (.raise 228 229 [] (.exp 4 (.force 4 97 (.high)) (.prime 233 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))) (.prime 199 [] (.raise 223 223 [] (.exp 4 (.prime 227 [3] (.high) (.low)) (.raise 224 227 [3] (.low)))) (.prime 211 [3, 7, 5, 3, 11] (.raise 221 223 [13] (.low)) (.low))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked54 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨37,4,false⟩, ⟨103,4,false⟩, ⟨193,1,true⟩] 197 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 5 97 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked55 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨37,3,false⟩] 107 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 109 [] (.raise 180 181 [] (.low)) (.prime 113 [3] (.raise 172 173 [] (.exp 4 (.force 4 5 (.high)) (.raise 174 179 [5, 3] (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 163 163 [] (.exp 4 (.force 4 19 (.high)) (.raise 165 167 [3] (.low)))) (.prime 131 [3] (.raise 142 149 [11, 5, 3] (.low)) (.prime 137 [7, 3] (.prime 139 [] (.exp 5 (.force 5 23 (.high)) (.high)) (.low)) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked56 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,1,true⟩, ⟨97,1,false⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 125 127 [5] (.exp 4 (.low) (.exp 4 (.force 4 3169 (.low)) (.prime 131 [3] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked57 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,1,true⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 103 [] (.raise 119 127 [7, 11, 3, 5] (.low)) (.prime 107 [3] (.raise 118 127 [7, 11, 3, 5] (.low)) (.prime 109 [] (.raise 113 113 [] (.prime 127 [5, 3, 7, 11, 3, 5] (.exp 5 (.force 5 19 (.high)) (.high)) (.low))) (.prime 113 [3] (.low) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked58 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,3,false⟩, ⟨89,1,true⟩] 157 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 5 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked59 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,3,false⟩, ⟨89,2,false⟩] 157 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 8011 (.low)) (.prime 163 [3, 7] (.exp 5 (.force 5 79 (.high)) (.high)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked60 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,3,false⟩] 97 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 101 [3] (.raise 135 137 [3] (.exp 4 (.low) (.exp 4 (.force 4 3169 (.low)) (.prime 139 [] (.exp 5 (.force 5 23 (.high)) (.high)) (.low))))) (.prime 103 [] (.raise 128 131 [3] (.low)) (.prime 107 [3] (.raise 127 127 [] (.exp 4 (.force 4 3571 (.low)) (.prime 131 [3] (.high) (.low)))) (.prime 109 [] (.raise 121 127 [11, 3, 5] (.low)) (.prime 113 [3] (.raise 117 127 [3, 7, 11, 3, 5] (.low)) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked61 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩, ⟨41,2,false⟩] 59 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,3,false⟩, ⟨89,1,true⟩],157), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,3,false⟩, ⟨89,2,false⟩],157), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,3,false⟩],97)]) ?_ (tree := (.exp 3 (.force 3 1723 (.prime 61 [] (.high) (.low))) (.prime 61 [] (.raise 1772 1777 [3, 5] (.exp 4 (.force 4 3541 (.low)) (.raise 1787 1787 [] (.exp 2 (.force 2 29 (.high)) (.raise 1791 1801 [3, 11, 5, 3, 7] (.low)))))) (.prime 67 [3, 5] (.raise 718 719 [] (.exp 4 (.force 4 31 (.high)) (.raise 886 887 [] (.exp 4 (.force 4 13 (.high)) (.raise 889 907 [7, 3, 19, 5, 3, 29, 17, 3, 5] (.low)))))) (.prime 71 [3] (.raise 382 383 [] (.low)) (.prime 73 [] (.raise 288 293 [17, 3] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 247 251 [13, 3] (.exp 4 (.force 4 37 (.high)) (.raise 259 263 [7, 3] (.low)))) (.prime 83 [3] (.raise 203 211 [7, 5, 3, 11] (.low)) (.prime 89 [5, 3] (.raise 181 181 [] (.exp 4 (.force 4 19 (.high)) (.prime 191 [3, 5, 11, 3] (.exp 5 (.force 5 13 (.high)) (.high)) (.low)))) (.prime 97 [7, 3, 5] (.raise 154 157 [5] (.exp 4 (.assume 0) (.assume 1))) (.assume 2)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked58
    · exact checked59
    · exact checked60
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked62 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨43,4,false⟩, ⟨83,4,false⟩, ⟨149,1,false⟩] 151 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 5 (.high)) (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked63 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨43,4,false⟩] 89 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 97 [7, 3, 5] (.raise 131 131 [] (.exp 4 (.force 4 5 (.high)) (.raise 133 137 [7, 3] (.low)))) (.prime 101 [3] (.raise 117 127 [3, 7, 11, 3, 5] (.low)) (.prime 103 [] (.raise 112 113 [] (.exp 4 (.force 4 17 (.high)) (.exp 4 (.force 4 10303 (.low)) (.prime 127 [5, 3, 7, 11, 3, 5] (.exp 5 (.force 5 19 (.high)) (.high)) (.low))))) (.prime 107 [3] (.raise 110 113 [3] (.low)) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked64 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨53,3,false⟩, ⟨73,1,false⟩] 103 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 37 (.high)) (.raise 105 107 [3] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked65 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨53,3,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [3] (.raise 95 97 [5] (.low)) (.prime 89 [5, 3] (.exp 4 (.force 4 19 (.high)) (.prime 97 [7, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked66 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩, ⟨53,1,false⟩] 59 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨53,3,false⟩, ⟨73,1,false⟩],103), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨53,3,false⟩],79)]) ?_ (tree := (.exp 3 (.prime 61 [] (.raise 152 157 [3, 5] (.low)) (.prime 67 [3, 5] (.raise 135 137 [3] (.exp 4 (.force 4 31 (.high)) (.raise 140 149 [3, 11, 5, 3] (.low)))) (.prime 71 [3] (.raise 116 127 [3, 7, 11, 3, 5] (.low)) (.prime 73 [] (.raise 106 107 [] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 100 101 [] (.exp 4 (.force 4 37 (.high)) (.exp 4 (.force 4 1801 (.low)) (.prime 103 [] (.exp 5 (.force 5 17 (.high)) (.high)) (.low))))) (.prime 83 [3] (.raise 92 97 [3, 5] (.low)) (.prime 89 [5, 3] (.low) (.low))))))))) (.exp 3 (.force 3 409 (.low)) (.prime 61 [] (.raise 161 163 [7] (.low)) (.prime 67 [3, 5] (.raise 142 149 [11, 5, 3] (.low)) (.prime 71 [3] (.raise 121 127 [11, 3, 5] (.low)) (.prime 73 [] (.raise 110 113 [3] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 103 103 [] (.assume 0)) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked64
    · exact checked65
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked67 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩, ⟨59,4,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [3, 5] (.raise 111 113 [3] (.exp 4 (.force 4 31 (.high)) (.raise 115 127 [5, 3, 7, 11, 3, 5] (.low)))) (.prime 71 [3] (.raise 98 101 [3] (.low)) (.prime 73 [] (.raise 90 97 [7, 3, 5] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 86 89 [3] (.low)) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked68 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [3, 5] (.exp 3 (.force 3 31 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 71 [3] (.raise 93 97 [3, 5] (.low)) (.prime 73 [] (.raise 86 89 [3] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 82 83 [] (.exp 4 (.force 4 37 (.high)) (.exp 4 (.force 4 1801 (.low)) (.prime 89 [5, 3] (.high) (.low))))) (.low))))))) (.prime 71 [3] (.exp 3 (.force 3 31 (.high)) (.prime 73 [] (.raise 76 79 [7] (.low)) (.low))) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked69 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩] 47 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩, ⟨53,1,false⟩],59), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩, ⟨59,4,false⟩],61), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩],61)]) ?_ (tree := (.prime 53 [7, 3] (.exp 3 (.force 3 37 (.high)) (.prime 59 [5, 3] (.raise 466 467 [] (.exp 4 (.low) (.raise 556 557 [] (.exp 4 (.force 4 409 (.high)) (.raise 558 563 [13, 3] (.low)))))) (.prime 61 [] (.raise 267 269 [3] (.low)) (.prime 67 [3, 5] (.raise 218 223 [3, 13] (.exp 4 (.force 4 31 (.high)) (.raise 232 233 [] (.low)))) (.prime 71 [3] (.raise 172 173 [] (.low)) (.prime 73 [] (.raise 150 151 [] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 138 139 [] (.exp 4 (.force 4 37 (.high)) (.raise 142 149 [11, 5, 3] (.low)))) (.prime 83 [3] (.raise 123 127 [3, 5] (.low)) (.prime 89 [5, 3] (.raise 115 127 [5, 3, 7, 11, 3, 5] (.low)) (.prime 97 [7, 3, 5] (.raise 103 103 [] (.exp 4 (.force 4 5 (.high)) (.raise 105 107 [3] (.low)))) (.low)))))))))))) (.prime 59 [5, 3] (.assume 0) (.prime 61 [] (.exp 3 (.force 3 3541 (.low)) (.assume 1)) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked66
    · exact checked67
    · exact checked68
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked70 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩] 43 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨43,4,false⟩, ⟨83,4,false⟩, ⟨149,1,false⟩],151), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨43,4,false⟩],89), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩],47)]) ?_ (tree := (.prime 47 [3] (.raise 53 53 [] (.exp 3 (.force 3 631 (.raise 58 59 [] (.low))) (.prime 59 [5, 3] (.raise 8092 8093 [] (.exp 4 (.exp 2 (.force 2 29 (.high)) (.raise 8171 8171 [] (.exp 1 (.force 1 45319 (.low)) (.raise 8175 8179 [3, 13] (.low))))) (.high))) (.prime 61 [] (.raise 579 587 [3, 7, 11, 3] (.low)) (.prime 67 [3, 5] (.raise 391 397 [17, 3, 5] (.exp 4 (.force 4 31 (.high)) (.raise 437 439 [19] (.low)))) (.prime 71 [3] (.raise 264 269 [5, 3] (.low)) (.prime 73 [] (.raise 216 223 [7, 3, 13] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 192 193 [] (.exp 4 (.force 4 37 (.high)) (.raise 199 199 [] (.exp 4 (.force 4 1801 (.low)) (.prime 211 [3, 7, 5, 3, 11] (.high) (.low)))))) (.prime 83 [3] (.raise 165 167 [3] (.low)) (.prime 89 [5, 3] (.raise 149 149 [] (.exp 4 (.force 4 19 (.high)) (.prime 151 [] (.assume 0) (.low)))) (.assume 1)))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked62
    · exact checked63
    · exact checked69
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked71 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩] 41 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,1,true⟩, ⟨97,1,false⟩],101), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨41,1,true⟩],101), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩, ⟨41,2,false⟩],59), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩],43)]) ?_ (tree := (.prime 43 [] (.raise 55 59 [5, 3] (.exp 3 (.prime 61 [] (.raise 863 863 [] (.exp 4 (.force 4 3541 (.low)) (.raise 866 877 [3, 11, 13, 3, 5] (.low)))) (.prime 67 [3, 5] (.raise 503 503 [] (.exp 4 (.force 4 31 (.high)) (.raise 580 587 [7, 11, 3] (.low)))) (.prime 71 [3] (.raise 311 311 [] (.exp 4 (.force 4 31 (.high)) (.exp 2 (.force 2 29 (.high)) (.raise 312 313 [] (.low))))) (.prime 73 [] (.raise 246 251 [13, 3] (.low)) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 215 223 [5, 7, 3, 13] (.exp 4 (.force 4 37 (.high)) (.raise 224 227 [3] (.low)))) (.prime 83 [3] (.raise 181 181 [] (.exp 4 (.force 4 43 (.high)) (.raise 182 191 [3, 5, 11, 3] (.low)))) (.prime 89 [5, 3] (.raise 163 163 [] (.exp 4 (.force 4 19 (.high)) (.prime 167 [3] (.high) (.low)))) (.prime 97 [7, 3, 5] (.raise 141 149 [3, 11, 5, 3] (.low)) (.prime 101 [3] (.assume 0) (.assume 1))))))))))) (.assume 2))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked56
    · exact checked57
    · exact checked61
    · exact checked70
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked72 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨37,4,false⟩, ⟨103,4,false⟩, ⟨193,1,true⟩],197), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨37,3,false⟩],107), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩],41)]) ?_ (tree := (.prime 41 [3] (.raise 64 67 [5] (.exp 3 (.force 3 19 (.high)) (.exp 3 (.force 3 67 (.high)) (.prime 71 [3] (.high) (.prime 73 [] (.raise 1306 1307 [] (.exp 4 (.force 4 5113 (.low)) (.raise 1310 1319 [3, 13, 5, 3] (.low)))) (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.raise 746 751 [3, 7] (.exp 4 (.low) (.raise 865 877 [5, 3, 11, 13, 3, 5] (.low)))) (.prime 83 [3] (.raise 453 457 [3, 5] (.low)) (.prime 89 [5, 3] (.raise 354 359 [5, 3] (.low)) (.prime 97 [7, 3, 5] (.raise 265 269 [5, 3] (.exp 4 (.force 4 5 (.high)) (.raise 274 277 [5] (.low)))) (.prime 101 [3] (.raise 213 223 [3, 5, 7, 3, 13] (.low)) (.prime 103 [] (.raise 196 197 [] (.exp 4 (.force 4 17 (.high)) (.raise 200 211 [3, 7, 5, 3, 11] (.low)))) (.prime 107 [3] (.raise 193 193 [] (.exp 4 (.force 4 3571 (.low)) (.exp 3 (.four 3) (.prime 197 [3] (.exp 5 (.assume 0) (.high)) (.low))))) (.assume 1)))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked54
    · exact checked55
    · exact checked71
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked73 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨31,4,false⟩, ⟨137,1,true⟩],439), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨31,4,false⟩, ⟨137,2,false⟩],439), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨31,4,false⟩],139), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩],37)]) ?_ (tree := (.prime 37 [3, 5] (.raise 104 107 [3] (.exp 3 (.force 3 331 (.raise 152 157 [3, 5] (.low))) (.exp 2 (.force 2 29 (.high)) (.prime 109 [] (.raise 6013 6029 [7, 3, 11, 13, 3, 19, 5, 3] (.exp 4 (.force 4 13 (.high)) (.raise 6043 6043 [] (.exp 1 (.force 1 43 (.high)) (.raise 6045 6047 [3] (.exp 3 (.force 3 5 (.high)) (.exp 2 (.force 2 19 (.high)) (.prime 6053 [23, 3] (.high) (.low))))))))) (.prime 113 [3] (.raise 2366 2371 [3, 23] (.exp 4 (.force 4 5 (.high)) (.raise 2947 2953 [7, 3, 13] (.exp 4 (.force 4 571 (.high)) (.raise 2954 2957 [3] (.low)))))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 1343 1361 [17, 5, 3, 19, 7, 3, 5, 23, 3] (.exp 4 (.force 4 19 (.high)) (.raise 1499 1499 [] (.exp 4 (.force 4 13 (.high)) (.raise 1501 1511 [19, 3, 5, 11, 3] (.low)))))) (.prime 131 [3] (.raise 606 607 [] (.low)) (.prime 137 [7, 3] (.raise 528 541 [23, 3, 13, 5, 3, 7] (.low)) (.prime 139 [] (.raise 438 439 [] (.exp 4 (.assume 0) (.assume 1))) (.assume 2)))))))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked51
    · exact checked52
    · exact checked53
    · exact checked72
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked74 : Closed 5 [⟨3,4,true⟩, ⟨11,4,false⟩, ⟨7,2,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨29,4,false⟩, ⟨139,4,false⟩],29863), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,8,false⟩, ⟨29,4,false⟩],149), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨7,6,false⟩],31)]) ?_ (tree := (.exp 2 (.force 2 19 (.high)) (.raise 24 29 [5, 3] (.exp 2 (.force 2 2801 (.exp 1 (.force 1 5 (.high)) (.prime 31 [] (.raise 123 127 [3, 5] (.exp 4 (.force 4 5 (.high)) (.raise 143 149 [11, 5, 3] (.low)))) (.prime 37 [3, 5] (.raise 108 109 [] (.low)) (.prime 41 [3] (.raise 65 67 [5] (.exp 4 (.force 4 19 (.high)) (.raise 68 71 [3] (.low)))) (.prime 43 [] (.raise 56 59 [3] (.low)) (.prime 47 [3] (.raise 54 59 [5, 3] (.low)) (.prime 53 [7, 3] (.low) (.low))))))))) (.exp 1 (.force 1 5 (.high)) (.prime 31 [] (.raise 118 127 [7, 11, 3, 5] (.exp 3 (.force 3 5 (.high)) (.raise 137 137 [] (.exp 3 (.force 3 13 (.high)) (.raise 138 139 [] (.exp 3 (.four 3) (.exp 2 (.force 2 4733 (.raise 142 149 [11, 5, 3] (.low))) (.prime 149 [3, 11, 5, 3] (.raise 29534 29537 [3] (.exp 4 (.force 4 13 (.high)) (.raise 29862 29863 [] (.assume 0)))) (.assume 1))))))))) (.assume 2))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked48
    · exact checked50
    · exact checked73
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked75 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨11,6,false⟩, ⟨13,5,false⟩] 67 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 71 [3] (.raise 164 167 [3] (.low)) (.prime 73 [] (.raise 144 149 [5, 3] (.low)) (.prime 79 [3, 7] (.raise 133 137 [7, 3] (.low)) (.prime 83 [3] (.raise 119 127 [7, 11, 3, 5] (.low)) (.prime 89 [5, 3] (.raise 111 113 [3] (.low)) (.prime 97 [7, 3, 5] (.raise 100 101 [] (.exp 4 (.force 4 5 (.high)) (.raise 102 103 [] (.low)))) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked76 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨11,6,false⟩, ⟨17,1,true⟩] 23 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 29 [5, 3] (.high) (.prime 31 [] (.raise 99 101 [3] (.exp 4 (.force 4 5 (.high)) (.raise 111 113 [3] (.low)))) (.prime 37 [3, 5] (.raise 89 89 [] (.exp 4 (.force 4 331 (.low)) (.prime 97 [7, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))) (.prime 41 [3] (.raise 58 59 [] (.exp 4 (.force 4 19 (.high)) (.raise 60 61 [] (.low)))) (.prime 43 [] (.raise 50 53 [3] (.low)) (.prime 47 [3] (.raise 49 53 [7, 3] (.low)) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked77 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨11,6,false⟩, ⟨17,2,false⟩] 29 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.force 3 307 (.low)) (.exp 3 (.four 3) (.prime 31 [] (.raise 150 151 [] (.exp 4 (.force 4 5 (.high)) (.raise 181 181 [] (.exp 4 (.force 4 13 (.high)) (.raise 183 191 [3, 5, 11, 3] (.low)))))) (.prime 37 [3, 5] (.raise 128 131 [3] (.low)) (.prime 41 [3] (.raise 72 73 [] (.exp 4 (.force 4 19 (.high)) (.raise 76 79 [7] (.low)))) (.prime 43 [] (.raise 61 61 [] (.exp 4 (.force 4 7 (.high)) (.raise 63 67 [3, 5] (.low)))) (.prime 47 [3] (.raise 59 59 [] (.exp 4 (.force 4 631 (.low)) (.prime 61 [] (.high) (.low)))) (.prime 53 [7, 3] (.low) (.low)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked78 : Closed 5 [⟨3,4,true⟩, ⟨11,4,false⟩, ⟨11,4,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨11,6,false⟩, ⟨17,1,true⟩],23), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨11,6,false⟩, ⟨17,2,false⟩],29)]) ?_ (tree := (.exp 2 (.force 2 5 (.high)) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.raise 23 23 [] (.exp 3 (.assume 0) (.raise 25 29 [5, 3] (.assume 1)))) (.prime 23 [3] (.exp 3 (.force 3 127 (.raise 25 29 [5, 3] (.low))) (.prime 29 [5, 3] (.raise 364 367 [5] (.exp 4 (.force 4 7 (.high)) (.raise 375 379 [3, 13] (.low)))) (.prime 31 [] (.raise 76 79 [7] (.exp 4 (.force 4 5 (.high)) (.raise 83 83 [] (.exp 4 (.force 4 13 (.high)) (.exp 4 (.four 4) (.prime 89 [5, 3] (.high) (.low))))))) (.prime 37 [3, 5] (.raise 70 71 [] (.low)) (.prime 41 [3] (.raise 49 53 [7, 3] (.low)) (.prime 43 [] (.exp 4 (.force 4 7 (.high)) (.raise 45 47 [3] (.low))) (.low))))))) (.prime 29 [5, 3] (.exp 3 (.force 3 7 (.high)) (.prime 31 [] (.raise 44 47 [3] (.low)) (.prime 37 [3, 5] (.raise 42 43 [] (.low)) (.low)))) (.low))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked76
    · exact checked77
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked79 : Closed 5 [⟨3,4,true⟩, ⟨11,4,false⟩, ⟨11,2,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨11,6,false⟩, ⟨13,5,false⟩],67), ([⟨3,4,true⟩, ⟨11,4,false⟩, ⟨11,4,false⟩],17)]) ?_ (tree := (.exp 2 (.force 2 7 (.high)) (.prime 17 [3] (.raise 37 37 [] (.exp 3 (.force 3 7 (.high)) (.raise 46 47 [] (.exp 3 (.force 3 61 (.raise 187 191 [11, 3] (.exp 4 (.force 4 31 (.high)) (.raise 197 197 [] (.exp 2 (.force 2 5 (.high)) (.exp 1 (.force 1 5 (.high)) (.exp 4 (.force 4 97 (.high)) (.prime 199 [] (.exp 5 (.low) (.high)) (.low))))))))) (.exp 3 (.four 3) (.exp 2 (.force 2 5 (.high)) (.exp 1 (.force 1 5 (.high)) (.exp 3 (.force 3 30941 (.prime 53 [7, 3] (.high) (.low))) (.prime 53 [7, 3] (.high) (.prime 59 [5, 3] (.raise 408 409 [] (.exp 4 (.low) (.raise 476 479 [3] (.low)))) (.prime 61 [] (.raise 247 251 [13, 3] (.low)) (.prime 67 [3, 5] (.raise 205 211 [5, 3, 11] (.exp 4 (.force 4 31 (.high)) (.raise 217 223 [7, 3, 13] (.low)))) (.assume 0))))))))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked75
    · exact checked78
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked80 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨17,1,true⟩] 19 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 23 [3] (.raise 186 191 [11, 3] (.exp 4 (.force 4 127 (.high)) (.exp 2 (.force 2 30941 (.low)) (.prime 193 [] (.high) (.low))))) (.prime 29 [5, 3] (.raise 67 67 [] (.exp 4 (.force 4 7 (.high)) (.exp 2 (.force 2 30941 (.low)) (.prime 71 [3] (.high) (.low))))) (.prime 31 [] (.raise 39 41 [3] (.exp 4 (.force 4 5 (.high)) (.exp 4 (.force 4 67 (.low)) (.exp 2 (.force 2 30941 (.low)) (.prime 43 [] (.exp 5 (.force 5 7 (.high)) (.high)) (.low)))))) (.prime 37 [3, 5] (.raise 38 41 [3] (.low)) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked81 : Closed 5 [⟨3,4,true⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨17,4,false⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [3, 5] (.raise 43 43 [] (.exp 4 (.force 4 331 (.low)) (.exp 2 (.force 2 30941 (.low)) (.prime 47 [3] (.high) (.low))))) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked82 : Closed 5 [⟨3,4,true⟩, ⟨11,4,false⟩, ⟨13,3,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨17,1,true⟩],19), ([⟨3,4,true⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨17,4,false⟩],31)]) ?_ (tree := (.exp 2 (.four 2) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.exp 3 (.assume 0) (.exp 3 (.force 3 307 (.prime 23 [3] (.high) (.low))) (.exp 3 (.four 3) (.prime 23 [3] (.raise 523 523 [] (.exp 4 (.force 4 127 (.high)) (.raise 567 569 [3] (.low)))) (.prime 29 [5, 3] (.raise 87 89 [3] (.low)) (.prime 31 [] (.raise 46 47 [] (.exp 4 (.force 4 5 (.high)) (.raise 48 53 [7, 3] (.low)))) (.assume 1))))))) (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.raise 55 59 [5, 3] (.low)) (.prime 31 [] (.raise 35 37 [5] (.exp 4 (.force 4 5 (.high)) (.exp 4 (.force 4 67 (.low)) (.exp 2 (.force 2 30941 (.low)) (.prime 41 [3] (.exp 5 (.low) (.high)) (.low)))))) (.prime 37 [3, 5] (.low) (.low))))) (.prime 29 [5, 3] (.low) (.low))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked80
    · exact checked81
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked83 : Closed 5 [⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,1,false⟩] 19 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 40 41 [] (.exp 4 (.low) (.raise 47 47 [] (.exp 4 (.force 4 307 (.low)) (.exp 4 (.four 4) (.prime 53 [7, 3] (.high) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked84 : Closed 5 [⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨41,1,false⟩] 73 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.exp 2 (.force 2 29 (.high)) (.prime 79 [3, 7] (.exp 5 (.force 5 37 (.high)) (.high)) (.low))) (.raise 76 79 [7] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked85 : Closed 5 [⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨29,1,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 5 (.high)) (.raise 42 43 [] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked86 : Closed 5 [⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩, ⟨13,2,false⟩] 19 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 3 (.force 3 61 (.raise 27 29 [3] (.low))) (.exp 3 (.four 3) (.prime 23 [3] (.high) (.prime 29 [5, 3] (.raise 115 127 [5, 3, 7, 11, 3, 5] (.low)) (.prime 31 [] (.raise 52 53 [] (.exp 4 (.force 4 5 (.high)) (.raise 56 59 [3] (.low)))) (.prime 37 [3, 5] (.raise 49 53 [7, 3] (.low)) (.exp 3 (.force 3 30941 (.low)) (.prime 41 [3] (.low) (.low)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked87 : Closed 5 [⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨29,1,false⟩],41), ([⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩, ⟨13,2,false⟩],19)]) ?_ (tree := (.prime 17 [3] (.exp 3 (.prime 19 [] (.raise 553 557 [7, 3] (.exp 4 (.low) (.high))) (.prime 23 [3] (.raise 198 199 [] (.exp 4 (.force 4 127 (.high)) (.raise 204 211 [5, 3, 11] (.low)))) (.prime 29 [5, 3] (.raise 69 71 [3] (.low)) (.prime 31 [] (.raise 40 41 [] (.assume 0)) (.prime 37 [3, 5] (.raise 38 41 [3] (.low)) (.low)))))) (.raise 19 19 [] (.assume 1))) (.prime 19 [] (.exp 3 (.prime 23 [3] (.raise 45 47 [3] (.low)) (.prime 29 [5, 3] (.raise 32 37 [3, 5] (.low)) (.low))) (.exp 3 (.force 3 307 (.low)) (.exp 3 (.four 3) (.prime 23 [3] (.raise 54 59 [5, 3] (.low)) (.prime 29 [5, 3] (.raise 36 37 [] (.low)) (.low)))))) (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.exp 4 (.force 4 79 (.low)) (.prime 31 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.low))) (.low))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked85
    · exact checked86
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked88 : Closed 5 [⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,4,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨41,1,false⟩],73), ([⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,6,false⟩],13)]) ?_ (tree := (.exp 2 (.force 2 2801 (.prime 13 [] (.raise 26 29 [3] (.low)) (.prime 17 [3] (.exp 4 (.prime 19 [] (.exp 5 (.low) (.high)) (.low)) (.raise 19 19 [] (.exp 4 (.force 4 61 (.low)) (.exp 4 (.four 4) (.prime 23 [3] (.high) (.low)))))) (.low)))) (.prime 13 [] (.raise 26 29 [3] (.exp 3 (.force 3 19 (.high)) (.exp 3 (.force 3 5 (.high)) (.prime 31 [] (.raise 259 263 [7, 3] (.exp 4 (.force 4 5 (.high)) (.raise 368 373 [3, 7] (.exp 4 (.force 4 13 (.high)) (.raise 374 379 [3, 13] (.low)))))) (.prime 37 [3, 5] (.raise 200 211 [3, 7, 5, 3, 11] (.low)) (.prime 41 [3] (.raise 90 97 [7, 3, 5] (.low)) (.prime 43 [] (.raise 73 73 [] (.assume 0)) (.prime 47 [3] (.raise 70 71 [] (.low)) (.prime 53 [7, 3] (.raise 61 61 [] (.exp 4 (.force 4 37 (.high)) (.raise 62 67 [3, 5] (.low)))) (.low)))))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked84
    · exact checked87
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked89 : Closed 5 [⟨3,8,true⟩, ⟨13,1,true⟩, ⟨757,1,false⟩, ⟨7,6,false⟩, ⟨29,3,false⟩] 43 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 47 [3] (.high) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked90 : Closed 5 [⟨3,8,true⟩, ⟨13,4,false⟩, ⟨757,1,false⟩, ⟨7,6,false⟩, ⟨29,1,false⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 55 59 [5, 3] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked91 : Closed 5 [⟨3,8,true⟩, ⟨13,4,false⟩, ⟨757,1,false⟩, ⟨7,6,false⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [3, 5] (.raise 51 53 [3] (.low)) (.exp 1 (.force 1 30941 (.low)) (.prime 41 [3] (.low) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked92 : Closed 5 [⟨3,8,true⟩, ⟨13,2,false⟩, ⟨757,1,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,8,true⟩, ⟨13,4,false⟩, ⟨757,1,false⟩, ⟨7,6,false⟩, ⟨29,1,false⟩],31), ([⟨3,8,true⟩, ⟨13,4,false⟩, ⟨757,1,false⟩, ⟨7,6,false⟩],31)]) ?_ (tree := (.exp 1 (.force 1 61 (.exp 3 (.force 3 31 (.low)) (.prime 11 [3] (.raise 26 29 [3] (.low)) (.low)))) (.exp 1 (.four 1) (.prime 11 [3] (.raise 18 19 [] (.exp 3 (.force 3 19 (.raise 819 821 [3] (.exp 4 (.force 4 127 (.high)) (.raise 930 937 [7, 3, 5] (.low))))) (.exp 3 (.force 3 2801 (.prime 23 [3] (.high) (.low))) (.prime 23 [3] (.high) (.prime 29 [5, 3] (.raise 127 127 [] (.exp 4 (.force 4 79 (.high)) (.raise 129 131 [3] (.low)))) (.prime 31 [] (.assume 0) (.assume 1))))))) (.prime 13 [] (.exp 3 (.force 3 7 (.high)) (.prime 17 [3] (.raise 27 29 [3] (.exp 4 (.force 4 7 (.high)) (.raise 32 37 [3, 5] (.low)))) (.exp 3 (.force 3 5 (.high)) (.prime 19 [] (.exp 4 (.prime 23 [3] (.high) (.low)) (.raise 20 23 [3] (.low))) (.low))))) (.prime 17 [3] (.low) (.low))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked90
    · exact checked91
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked93 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨13,1,true⟩] 163 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 167 [3] (.raise 471 479 [3, 11, 5, 3] (.low)) (.prime 173 [13, 3] (.raise 440 443 [3] (.low)) (.prime 179 [5, 3] (.raise 398 401 [3] (.exp 4 (.force 4 29 (.high)) (.raise 403 409 [13, 3, 11] (.low)))) (.prime 181 [] (.raise 374 379 [3, 13] (.low)) (.prime 191 [3, 5, 11, 3] (.raise 361 367 [19, 3, 5] (.low)) (.prime 193 [] (.raise 330 331 [] (.low)) (.prime 197 [3] (.raise 322 331 [17, 5, 3, 7] (.low)) (.prime 199 [] (.raise 311 311 [] (.exp 4 (.force 4 11 (.high)) (.raise 314 317 [3] (.low)))) (.prime 211 [3, 7, 5, 3, 11] (.raise 309 311 [3] (.low)) (.prime 223 [3, 5, 7, 3, 13] (.raise 284 293 [3, 7, 17, 3] (.low)) (.prime 227 [3] (.raise 264 269 [5, 3] (.low)) (.prime 229 [] (.raise 259 263 [7, 3] (.low)) (.prime 233 [3] (.raise 255 257 [3] (.low)) (.prime 239 [5, 3] (.raise 250 251 [] (.exp 4 (.low) (.raise 252 257 [11, 3] (.low)))) (.exp 2 (.force 2 151 (.high)) (.prime 241 [] (.raise 245 251 [5, 13, 3] (.low)) (.prime 251 [3, 5, 13, 3] (.low) (.low))))))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked94 : Closed 5 [⟨3,14,true⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨443,2,false⟩] 12289 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 0 11 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked95 : Closed 5 [⟨3,16,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨443,2,false⟩] 12289 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 12297 12301 [3, 7] (.exp 3 (.force 3 5229043 (.low)) (.exp 0 (.force 0 1871 (.high)) (.exp 4 (.force 4 28099 (.low)) (.raise 12302 12323 [3, 5, 31, 3, 13, 7, 3, 109, 97, 3] (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked96 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨509,1,true⟩] 2647 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 5 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked97 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨509,2,false⟩] 2647 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 2669 2671 [17] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked98 : Closed 5 [⟨3,14,true⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨653,2,false⟩] 1237 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 0 11 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked99 : Closed 5 [⟨3,16,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨653,2,false⟩] 1237 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1249 [3, 17, 11, 3, 29] (.exp 5 (.force 5 619 (.high)) (.high)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked100 : Closed 5 [⟨3,14,true⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨751,2,false⟩] 991 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 0 11 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked101 : Closed 5 [⟨3,16,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨751,2,false⟩] 991 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 997 [3, 5] (.high) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked102 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩] 757 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 761 [3] (.raise 979 983 [11, 3] (.low)) (.prime 769 [7, 3, 13] (.raise 973 977 [7, 3] (.low)) (.prime 773 [3] (.raise 960 967 [31, 3, 5] (.low)) (.prime 787 [5, 3, 19, 11, 3, 5] (.raise 954 967 [5, 3, 7, 31, 3, 5] (.low)) (.prime 797 [3, 7, 13, 3] (.raise 935 937 [5] (.low)) (.prime 809 [17, 3, 11, 5, 3] (.raise 920 929 [3, 13, 5, 3] (.low)) (.prime 811 [] (.raise 904 907 [5] (.low)) (.prime 821 [3, 5, 19, 3] (.raise 903 907 [3, 5] (.low)) (.prime 823 [] (.raise 890 907 [3, 19, 5, 3, 29, 17, 3, 5] (.low)) (.prime 827 [3] (.raise 889 907 [7, 3, 19, 5, 3, 29, 17, 3, 5] (.low)) (.prime 829 [] (.raise 884 887 [3] (.low)) (.prime 839 [3, 7, 5, 3] (.raise 881 881 [] (.exp 4 (.force 4 5 (.high)) (.raise 882 883 [] (.low)))) (.prime 853 [29, 3, 5, 7, 3, 23] (.raise 871 877 [13, 3, 5] (.low)) (.prime 857 [3] (.low) (.low)))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked103 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩] 659 := by
  refine check_sound (hyp := [([⟨3,14,true⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨751,2,false⟩],991), ([⟨3,16,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨751,2,false⟩],991), ([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩],757)]) ?_ (tree := (.prime 661 [] (.raise 1216 1217 [] (.low)) (.prime 673 [3, 5, 23, 3, 11] (.raise 1205 1213 [5, 17, 3, 7] (.low)) (.prime 677 [3] (.raise 1168 1171 [7] (.exp 4 (.force 4 337 (.high)) (.exp 0 (.force 0 11 (.high)) (.prime 1181 [3, 5, 11, 3] (.high) (.low))))) (.prime 683 [7, 3] (.raise 1156 1163 [13, 19, 3] (.low)) (.prime 691 [5, 3, 13] (.raise 1141 1151 [7, 3, 5, 31, 3] (.low)) (.prime 701 [3, 5, 17, 3] (.raise 1120 1123 [19] (.low)) (.prime 709 [19, 3, 7] (.raise 1092 1093 [] (.exp 4 (.low) (.raise 1094 1097 [3] (.low)))) (.prime 719 [3, 23, 5, 3] (.raise 1073 1087 [29, 5, 3, 13, 23, 3, 5] (.low)) (.prime 727 [7, 3, 5] (.raise 1053 1061 [3, 5, 7, 3] (.low)) (.prime 733 [3, 17] (.raise 1036 1039 [17] (.low)) (.prime 739 [3, 11] (.raise 1023 1031 [3, 5, 13, 3] (.low)) (.prime 743 [3] (.raise 1013 1013 [] (.exp 0 (.force 0 11 (.high)) (.prime 1019 [5, 3] (.exp 5 (.low) (.high)) (.low)))) (.prime 751 [5, 3, 7] (.raise 1006 1009 [19] (.low)) (.prime 757 [3, 5] (.raise 991 991 [] (.exp 0 (.assume 0) (.assume 1))) (.assume 2)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked100
    · exact checked101
    · exact checked102
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked104 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩] 599 := by
  refine check_sound (hyp := [([⟨3,14,true⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨653,2,false⟩],1237), ([⟨3,16,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨653,2,false⟩],1237), ([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩],659)]) ?_ (tree := (.prime 601 [] (.raise 1492 1493 [] (.low)) (.prime 607 [3, 5] (.raise 1473 1481 [3, 5, 7, 3] (.low)) (.prime 613 [3, 13] (.raise 1444 1447 [5] (.low)) (.prime 617 [3] (.raise 1406 1409 [3] (.exp 4 (.force 4 307 (.high)) (.raise 1411 1423 [17, 3, 5, 13, 3, 7] (.low)))) (.prime 619 [] (.raise 1385 1399 [5, 19, 3, 13, 7, 3, 11] (.low)) (.prime 631 [3, 7, 5, 3, 17] (.raise 1380 1381 [] (.exp 0 (.force 0 11 (.high)) (.prime 1399 [3, 5, 19, 3, 13, 7, 3, 11] (.exp 5 (.force 5 691 (.high)) (.exp 3 (.force 3 5229043 (.high)) (.high))) (.low)))) (.prime 641 [3, 5, 7, 3] (.raise 1324 1327 [5] (.low)) (.prime 643 [] (.raise 1278 1279 [] (.exp 4 (.force 4 107 (.high)) (.raise 1282 1283 [] (.low)))) (.prime 647 [3] (.raise 1274 1277 [3] (.low)) (.prime 653 [11, 3] (.raise 1259 1259 [] (.exp 0 (.force 0 11 (.high)) (.prime 1277 [13, 3, 5, 7, 3, 31, 19, 3] (.high) (.low)))) (.prime 659 [5, 3] (.raise 1233 1237 [3, 5] (.exp 4 (.force 4 109 (.high)) (.exp 0 (.assume 0) (.assume 1)))) (.assume 2))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked98
    · exact checked99
    · exact checked103
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked105 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩] 521 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩],599)]) ?_ (tree := (.prime 523 [] (.raise 2360 2371 [3, 17, 5, 3, 23] (.exp 4 (.force 4 29 (.high)) (.raise 2381 2381 [] (.exp 0 (.force 0 11 (.high)) (.prime 2383 [] (.exp 5 (.force 5 397 (.high)) (.high)) (.low)))))) (.prime 541 [3, 17, 23, 3, 13, 5, 3, 7] (.raise 2340 2341 [] (.low)) (.prime 547 [3, 5] (.raise 2022 2027 [7, 3] (.exp 4 (.force 4 271 (.high)) (.raise 2036 2039 [3] (.low)))) (.prime 557 [3, 19, 7, 3] (.raise 1955 1973 [5, 19, 3, 37, 13, 3, 7, 11, 3] (.low)) (.prime 563 [13, 3] (.raise 1826 1831 [3, 31] (.exp 4 (.force 4 31 (.high)) (.raise 1837 1847 [11, 3, 7, 19, 3] (.low)))) (.prime 569 [5, 3] (.raise 1775 1777 [5] (.low)) (.prime 571 [] (.raise 1708 1709 [] (.exp 4 (.force 4 5 (.high)) (.raise 1717 1721 [17, 3] (.low)))) (.prime 577 [3, 5] (.raise 1699 1699 [] (.exp 0 (.force 0 11 (.high)) (.raise 1700 1709 [3, 13, 5, 3] (.low)))) (.prime 587 [3, 7, 11, 3] (.raise 1640 1657 [3, 31, 5, 3, 17, 13, 3, 5] (.low)) (.prime 593 [19, 3] (.raise 1572 1579 [11, 3, 19] (.low)) (.prime 599 [5, 3] (.raise 1524 1531 [5, 3, 11] (.low)) (.assume 0))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked104
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked106 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,5,false⟩] 449 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨509,1,true⟩],2647), ([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨509,2,false⟩],2647), ([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩],521)]) ?_ (tree := (.exp 3 (.force 3 61 (.high)) (.prime 457 [11, 3, 5] (.raise 8579 8581 [23] (.exp 4 (.force 4 5 (.high)) (.raise 8959 8963 [17, 3] (.exp 0 (.force 0 11 (.high)) (.raise 8964 8969 [5, 3] (.low)))))) (.prime 461 [3] (.raise 6432 6449 [7, 3, 41, 47, 3, 17, 5, 3] (.exp 4 (.force 4 229 (.high)) (.raise 6636 6637 [] (.exp 0 (.force 0 11 (.high)) (.raise 6639 6653 [3, 29, 7, 3, 17, 61, 3] (.low)))))) (.prime 463 [] (.raise 5734 5737 [5] (.exp 4 (.force 4 11 (.high)) (.raise 5892 5897 [71, 3] (.low)))) (.prime 467 [3] (.raise 5583 5591 [3, 5, 37, 3] (.low)) (.prime 479 [7, 3, 11, 5, 3] (.raise 5060 5077 [3, 61, 5, 3, 37, 11, 3, 5] (.low)) (.prime 487 [13, 3, 5] (.raise 3978 3989 [23, 3, 7, 5, 3] (.low)) (.prime 491 [3] (.raise 3499 3499 [] (.exp 0 (.force 0 11 (.high)) (.raise 3500 3511 [3, 31, 5, 3, 11] (.low)))) (.prime 499 [17, 3, 7] (.raise 3305 3307 [5] (.low)) (.prime 503 [3] (.raise 2983 2999 [19, 3, 29, 7, 3, 41, 5, 3] (.low)) (.prime 509 [5, 3] (.raise 2847 2851 [3, 7] (.low)) (.prime 521 [7, 3, 5, 11, 3] (.raise 2642 2647 [3, 5] (.exp 4 (.assume 0) (.assume 1))) (.assume 2)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked96
    · exact checked97
    · exact checked105
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked107 : Closed 5 [⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,5,false⟩] 433 := by
  refine check_sound (hyp := [([⟨3,14,true⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨443,2,false⟩],12289), ([⟨3,16,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,6,false⟩, ⟨443,2,false⟩],12289), ([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,5,false⟩],449)]) ?_ (tree := (.prime 439 [3, 19] (.raise 28864 28867 [5] (.exp 4 (.force 4 31 (.high)) (.raise 34101 34123 [3, 67, 5, 3, 23, 7, 3, 5, 109, 3, 149] (.exp 3 (.force 3 61 (.high)) (.raise 34325 34327 [5] (.exp 0 (.force 0 11 (.high)) (.raise 34398 34403 [41, 3] (.exp 3 (.force 3 5229043 (.low)) (.raise 34416 34421 [127, 3] (.exp 4 (.force 4 37 (.high)) (.raise 34430 34439 [3, 7, 5, 3] (.exp 0 (.force 0 1871 (.high)) (.prime 34457 [11, 3, 5, 7, 3, 47, 131, 3] (.high) (.low)))))))))))))) (.prime 443 [3] (.raise 16404 16411 [5, 3, 61] (.exp 3 (.force 3 61 (.high)) (.raise 16456 16477 [7, 109, 3, 101, 5, 3, 43, 7, 3, 5] (.exp 0 (.force 0 11 (.high)) (.exp 3 (.force 3 5229043 (.low)) (.exp 4 (.force 4 31 (.high)) (.raise 16480 16481 [] (.exp 0 (.force 0 1871 (.high)) (.prime 16487 [53, 3] (.exp 5 (.force 5 41 (.high)) (.high)) (.low)))))))))) (.prime 449 [5, 3] (.raise 12259 12263 [13, 3] (.exp 3 (.force 3 61 (.high)) (.raise 12287 12289 [11] (.exp 0 (.assume 0) (.assume 1))))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked94
    · exact checked95
    · exact checked106
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked108 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨13,2,false⟩] 127 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,6,false⟩, ⟨13,5,false⟩],433)]) ?_ (tree := (.raise 357 359 [3] (.exp 3 (.force 3 61 (.high)) (.raise 421 421 [] (.exp 3 (.four 3) (.raise 426 431 [7, 3] (.exp 3 (.force 3 30941 (.raise 432 433 [] (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 151 (.high)) (.prime 439 [3, 19] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)))))) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 151 (.high)) (.prime 433 [] (.raise 53813 53813 [] (.exp 3 (.force 3 61 (.high)) (.raise 54373 54377 [11, 3] (.exp 0 (.force 0 11 (.high)) (.raise 54556 54559 [89] (.exp 3 (.force 3 5229043 (.low)) (.raise 54600 54601 [] (.exp 4 (.force 4 67 (.high)) (.raise 54637 54647 [11, 3, 101, 53, 3] (.exp 0 (.force 0 1871 (.high)) (.raise 54658 54667 [11, 47, 3, 5] (.prime 54673 [3, 23] (.exp 3 (.four 3) (.exp 0 (.force 0 1597 (.high)) (.exp 2 (.force 2 701 (.high)) (.high)))) (.low))))))))))))) (.assume 0))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked107
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked109 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨13,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨13,1,true⟩],163), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨13,2,false⟩],127)]) ?_ (tree := (.raise 121 127 [11, 3, 5] (.exp 3 (.exp 0 (.force 0 797161 (.low)) (.prime 131 [3] (.raise 2690 2693 [3] (.exp 4 (.force 4 5419 (.low)) (.raise 2694 2699 [5, 3] (.low)))) (.prime 137 [7, 3] (.raise 1629 1637 [3, 7, 23, 3] (.low)) (.prime 139 [] (.raise 996 997 [] (.exp 4 (.force 4 23 (.high)) (.raise 1052 1061 [3, 5, 7, 3] (.low)))) (.prime 149 [3, 11, 5, 3] (.raise 947 947 [] (.exp 2 (.force 2 151 (.high)) (.exp 4 (.force 4 499 (.high)) (.prime 953 [13, 3] (.high) (.low))))) (.prime 151 [] (.raise 630 631 [] (.exp 4 (.force 4 5 (.high)) (.raise 648 653 [11, 3] (.low)))) (.prime 157 [3, 5] (.raise 613 613 [] (.exp 2 (.force 2 911 (.low)) (.exp 4 (.force 4 1093 (.low)) (.prime 617 [3] (.exp 5 (.force 5 307 (.high)) (.high)) (.low))))) (.prime 163 [3, 7] (.raise 519 521 [3] (.exp 4 (.force 4 79 (.high)) (.raise 530 541 [3, 13, 5, 3, 7] (.low)))) (.assume 0))))))))) (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked93
    · exact checked108
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked110 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,1,true⟩] 53 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 59 [5, 3] (.raise 153 157 [3, 5] (.exp 4 (.low) (.raise 162 163 [] (.low)))) (.prime 61 [] (.raise 123 127 [3, 5] (.low)) (.prime 67 [3, 5] (.raise 112 113 [] (.exp 4 (.force 4 31 (.high)) (.raise 115 127 [5, 3, 7, 11, 3, 5] (.low)))) (.prime 71 [3] (.raise 98 101 [3] (.low)) (.prime 73 [] (.raise 91 97 [7, 3, 5] (.low)) (.prime 79 [3, 7] (.raise 86 89 [3] (.low)) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked111 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,4,false⟩, ⟨67,2,false⟩] 71 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 149 149 [] (.exp 4 (.force 4 31 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 3 (.force 3 88741 (.low)) (.prime 151 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked112 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,4,false⟩, ⟨73,1,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 123 127 [3, 5] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked113 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,4,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [3] (.raise 111 113 [3] (.low)) (.prime 89 [5, 3] (.raise 104 107 [3] (.low)) (.prime 97 [7, 3, 5] (.low) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked114 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,2,false⟩] 47 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,4,false⟩, ⟨67,2,false⟩],71), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,4,false⟩, ⟨73,1,false⟩],79), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,4,false⟩],79)]) ?_ (tree := (.exp 3 (.force 3 307 (.raise 53 53 [] (.prime 59 [5, 3] (.exp 5 (.low) (.high)) (.low)))) (.exp 3 (.four 3) (.prime 53 [7, 3] (.raise 3782 3793 [3, 5, 7, 3, 17] (.exp 4 (.force 4 37 (.high)) (.raise 3925 3929 [5, 3] (.exp 0 (.force 0 797161 (.low)) (.raise 3933 3943 [3, 5, 31, 3, 7] (.exp 3 (.force 3 88741 (.low)) (.raise 3944 3947 [3] (.exp 2 (.force 2 151 (.high)) (.raise 3950 3967 [3, 59, 5, 3, 37, 17, 3, 5] (.low)))))))))) (.prime 59 [5, 3] (.raise 326 331 [3, 7] (.exp 4 (.low) (.raise 368 373 [3, 7] (.low)))) (.prime 61 [] (.raise 214 223 [5, 7, 3, 13] (.low)) (.prime 67 [3, 5] (.raise 182 191 [3, 5, 11, 3] (.exp 4 (.force 4 31 (.high)) (.exp 4 (.force 4 13 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 3 (.force 3 88741 (.low)) (.prime 193 [] (.high) (.low))))))) (.prime 71 [3] (.assume 0) (.prime 73 [] (.raise 132 137 [7, 3] (.low)) (.prime 79 [3, 7] (.assume 1) (.assume 2))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked111
    · exact checked112
    · exact checked113
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked115 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,1,false⟩] 41 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,1,true⟩],53), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,2,false⟩],47)]) ?_ (tree := (.exp 3 (.prime 43 [] (.raise 886 887 [] (.exp 4 (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 151 (.high)) (.prime 907 [7, 3, 19, 5, 3, 29, 17, 3, 5] (.high) (.low)))) (.raise 1824 1831 [5, 3, 31] (.exp 4 (.force 4 1723 (.high)) (.raise 1872 1873 [] (.exp 0 (.force 0 797161 (.low)) (.raise 1874 1877 [3] (.exp 2 (.force 2 151 (.high)) (.exp 4 (.four 4) (.exp 0 (.force 0 11 (.high)) (.prime 1879 [] (.exp 5 (.force 5 313 (.high)) (.high)) (.low)))))))))))) (.prime 47 [3] (.raise 585 587 [3] (.exp 4 (.force 4 631 (.low)) (.raise 590 593 [3] (.low)))) (.prime 53 [7, 3] (.raise 268 269 [] (.exp 4 (.force 4 37 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 151 (.high)) (.prime 271 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))))) (.assume 0)))) (.raise 46 47 [] (.assume 1)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked110
    · exact checked114
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked116 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨19,4,false⟩, ⟨37,1,true⟩] 607 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 0 (.force 0 797161 (.low)) (.exp 3 (.force 3 151 (.high)) (.exp 2 (.force 2 151 (.high)) (.prime 613 [3, 13] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked117 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨19,4,false⟩, ⟨37,2,false⟩] 1069 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 67 (.high)) (.raise 1087 1087 [] (.exp 0 (.force 0 797161 (.low)) (.raise 1088 1091 [3] (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked118 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨19,4,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [] (.raise 237 239 [3] (.exp 4 (.low) (.raise 275 277 [5] (.low)))) (.prime 47 [3] (.raise 208 211 [11] (.low)) (.prime 53 [7, 3] (.raise 147 149 [3] (.low)) (.prime 59 [5, 3] (.raise 104 107 [3] (.exp 4 (.low) (.raise 108 109 [] (.low)))) (.prime 61 [] (.raise 89 89 [] (.exp 4 (.force 4 3541 (.low)) (.prime 97 [7, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))) (.prime 67 [3, 5] (.raise 83 83 [] (.exp 4 (.force 4 31 (.high)) (.raise 85 89 [5, 3] (.low)))) (.prime 71 [3] (.raise 75 79 [3, 7] (.low)) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked119 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨23,4,false⟩, ⟨37,1,true⟩, ⟨89,1,false⟩] 97 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 5 (.high)) (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked120 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨23,4,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [] (.raise 72 73 [] (.exp 4 (.low) (.raise 75 79 [3, 7] (.low)))) (.prime 47 [3] (.raise 69 71 [3] (.low)) (.prime 53 [7, 3] (.raise 61 61 [] (.exp 4 (.force 4 37 (.high)) (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)))) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked121 : Closed 5 [⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨23,4,false⟩, ⟨37,1,true⟩, ⟨89,1,false⟩],97), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨23,4,false⟩],41)]) ?_ (tree := (.prime 29 [5, 3] (.exp 3 (.force 3 79 (.raise 40 41 [] (.low))) (.prime 31 [] (.raise 248 251 [3] (.exp 4 (.force 4 5 (.high)) (.raise 347 347 [] (.exp 4 (.force 4 13 (.high)) (.raise 352 353 [] (.low)))))) (.prime 37 [3, 5] (.raise 193 193 [] (.exp 4 (.force 4 331 (.low)) (.raise 194 197 [3] (.low)))) (.prime 41 [3] (.raise 89 89 [] (.exp 4 (.prime 97 [7, 3, 5] (.assume 0) (.low)) (.raise 95 97 [5] (.low)))) (.assume 1))))) (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 37 [3, 5] (.raise 69 71 [3] (.low)) (.prime 41 [3] (.raise 48 53 [7, 3] (.low)) (.prime 43 [] (.exp 4 (.prime 47 [3] (.high) (.low)) (.raise 44 47 [3] (.low))) (.low)))))) (.prime 37 [3, 5] (.exp 3 (.force 3 331 (.low)) (.prime 41 [3] (.raise 44 47 [3] (.low)) (.low))) (.low))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked119
    · exact checked120
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked122 : Closed 5 [⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨11,6,false⟩, ⟨47,2,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 37 (.high)) (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked123 : Closed 5 [⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,1,true⟩, ⟨29,1,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 5 (.high)) (.raise 42 43 [] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked124 : Closed 5 [⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,1,true⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [3, 5] (.raise 38 41 [3] (.low)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked125 : Closed 5 [⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,2,false⟩] 17 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 19 19 [] (.exp 3 (.force 3 61 (.raise 27 29 [3] (.low))) (.exp 3 (.four 3) (.prime 23 [3] (.high) (.prime 29 [5, 3] (.raise 113 113 [] (.exp 4 (.force 4 79 (.high)) (.raise 114 127 [5, 3, 7, 11, 3, 5] (.low)))) (.prime 31 [] (.raise 52 53 [] (.exp 4 (.force 4 5 (.high)) (.raise 55 59 [5, 3] (.low)))) (.prime 37 [3, 5] (.raise 49 53 [7, 3] (.low)) (.exp 3 (.force 3 30941 (.low)) (.prime 41 [3] (.low) (.low))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked126 : Closed 5 [⟨3,10,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,1,true⟩, ⟨29,1,false⟩],41), ([⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,1,true⟩],31), ([⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨13,2,false⟩],17)]) ?_ (tree := (.exp 0 (.force 0 23 (.force 0 3851 (.low))) (.prime 17 [3] (.exp 3 (.prime 19 [] (.raise 508 509 [] (.exp 4 (.low) (.high))) (.prime 23 [3] (.raise 192 193 [] (.exp 4 (.force 4 127 (.high)) (.raise 198 199 [] (.low)))) (.prime 29 [5, 3] (.raise 68 71 [3] (.low)) (.prime 31 [] (.raise 40 41 [] (.assume 0)) (.assume 1))))) (.assume 2)) (.prime 19 [] (.exp 3 (.prime 23 [3] (.raise 45 47 [3] (.low)) (.prime 29 [5, 3] (.raise 32 37 [3, 5] (.low)) (.low))) (.exp 3 (.force 3 307 (.low)) (.exp 3 (.four 3) (.prime 23 [3] (.raise 54 59 [5, 3] (.low)) (.prime 29 [5, 3] (.raise 35 37 [5] (.low)) (.low)))))) (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.exp 4 (.force 4 79 (.low)) (.prime 31 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.low))) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked123
    · exact checked124
    · exact checked125
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked127 : Closed 5 [⟨3,16,false⟩, ⟨7,10,false⟩, ⟨11,8,false⟩, ⟨29,5,false⟩, ⟨337,2,false⟩] 6323 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 43 (.high)) (.raise 6324 6329 [5, 3] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked128 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩, ⟨373,2,false⟩] 2213 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 2244 2251 [5, 3, 13] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked129 : Closed 5 [⟨3,16,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩, ⟨433,2,false⟩] 1223 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 1229 [5, 3] (.high) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked130 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩, ⟨509,1,false⟩] 521 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 857 857 [] (.exp 4 (.force 4 5 (.high)) (.raise 859 859 [] (.prime 863 [3] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked131 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩] 617 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 619 [] (.raise 662 673 [3, 5, 23, 3, 11] (.low)) (.prime 631 [3, 7, 5, 3, 17] (.raise 661 661 [] (.prime 673 [3, 5, 23, 3, 11] (.exp 5 (.force 5 331 (.high)) (.high)) (.low))) (.prime 641 [3, 5, 7, 3] (.raise 648 653 [11, 3] (.low)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked132 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩] 521 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩],617)]) ?_ (tree := (.prime 523 [] (.raise 825 827 [3] (.exp 4 (.low) (.prime 829 [] (.high) (.low)))) (.prime 541 [3, 17, 23, 3, 13, 5, 3, 7] (.raise 822 823 [] (.low)) (.prime 547 [3, 5] (.raise 779 787 [19, 11, 3, 5] (.low)) (.prime 557 [3, 19, 7, 3] (.raise 769 769 [] (.prime 773 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.prime 563 [13, 3] (.raise 748 751 [7] (.low)) (.prime 569 [5, 3] (.raise 739 739 [] (.prime 743 [3] (.high) (.low))) (.prime 571 [] (.raise 728 733 [3, 17] (.low)) (.prime 577 [3, 5] (.raise 726 727 [] (.low)) (.prime 587 [3, 7, 11, 3] (.raise 715 719 [5, 3] (.low)) (.prime 593 [19, 3] (.raise 702 709 [19, 3, 7] (.low)) (.prime 599 [5, 3] (.raise 692 701 [3, 5, 17, 3] (.low)) (.prime 601 [] (.raise 685 691 [5, 3, 13] (.low)) (.prime 607 [3, 5] (.raise 681 683 [3] (.exp 4 (.force 4 43 (.high)) (.prime 691 [5, 3, 13] (.high) (.low)))) (.prime 613 [3, 13] (.raise 675 677 [3] (.low)) (.prime 617 [3] (.raise 667 673 [23, 3, 11] (.low)) (.assume 0))))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked131
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked133 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩] 439 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩, ⟨509,1,false⟩],521), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩],521)]) ?_ (tree := (.prime 443 [3] (.raise 1177 1181 [11, 3] (.low)) (.prime 449 [5, 3] (.raise 1149 1151 [3] (.low)) (.prime 457 [11, 3, 5] (.raise 1104 1109 [5, 3] (.exp 4 (.force 4 5 (.high)) (.raise 1111 1117 [11, 3, 5] (.low)))) (.prime 461 [3] (.raise 1059 1061 [3] (.exp 4 (.force 4 229 (.high)) (.raise 1064 1069 [3, 11] (.low)))) (.prime 463 [] (.raise 1038 1039 [] (.exp 4 (.low) (.raise 1043 1049 [7, 5, 3] (.low)))) (.prime 467 [3] (.raise 1033 1033 [] (.exp 0 (.force 0 13 (.high)) (.prime 1039 [3, 17] (.exp 5 (.force 5 47 (.high)) (.high)) (.low)))) (.prime 479 [7, 3, 11, 5, 3] (.raise 1014 1019 [5, 3] (.low)) (.prime 487 [13, 3, 5] (.raise 961 967 [31, 3, 5] (.low)) (.prime 491 [3] (.raise 931 937 [7, 3, 5] (.low)) (.prime 499 [17, 3, 7] (.raise 916 919 [7] (.low)) (.prime 503 [3] (.raise 890 907 [3, 19, 5, 3, 29, 17, 3, 5] (.low)) (.prime 509 [5, 3] (.raise 877 877 [] (.prime 881 [3] (.exp 5 (.force 5 439 (.high)) (.high)) (.low))) (.prime 521 [7, 3, 5, 11, 3] (.assume 0) (.assume 1))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked130
    · exact checked132
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked134 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩] 379 := by
  refine check_sound (hyp := [([⟨3,16,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩, ⟨433,2,false⟩],1223), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩],439)]) ?_ (tree := (.prime 383 [3] (.raise 2049 2053 [3, 7] (.low)) (.prime 389 [5, 3] (.raise 1939 1949 [7, 3, 29, 5, 3] (.low)) (.prime 397 [17, 3, 5] (.raise 1777 1777 [] (.exp 4 (.force 4 5 (.high)) (.raise 1798 1801 [7] (.low)))) (.prime 401 [3] (.raise 1628 1637 [3, 7, 23, 3] (.exp 4 (.force 4 199 (.high)) (.raise 1645 1657 [5, 3, 17, 13, 3, 5] (.low)))) (.prime 409 [13, 3, 11] (.raise 1564 1567 [5] (.exp 4 (.force 4 67 (.high)) (.raise 1579 1579 [] (.exp 0 (.force 0 13 (.high)) (.prime 1583 [3] (.high) (.low)))))) (.prime 419 [3, 7, 5, 3] (.raise 1453 1453 [] (.exp 4 (.force 4 5 (.high)) (.raise 1466 1471 [3, 13] (.low)))) (.prime 421 [] (.raise 1350 1361 [7, 3, 5, 23, 3] (.low)) (.prime 431 [3, 5, 7, 3] (.raise 1320 1321 [] (.exp 4 (.force 4 211 (.high)) (.raise 1330 1361 [11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3] (.low)))) (.prime 433 [] (.raise 1239 1249 [3, 17, 11, 3, 29] (.low)) (.prime 439 [3, 19] (.raise 1215 1217 [3] (.exp 4 (.force 4 31 (.high)) (.raise 1223 1223 [] (.exp 0 (.force 0 13 (.high)) (.assume 0))))) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked129
    · exact checked133
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked135 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩] 347 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩, ⟨373,2,false⟩],2213), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩],379)]) ?_ (tree := (.prime 349 [] (.raise 4097 4099 [17] (.exp 0 (.force 0 13 (.high)) (.exp 2 (.force 2 43 (.high)) (.exp 3 (.force 3 732541 (.low)) (.exp 1 (.force 1 19 (.high)) (.raise 4100 4111 [3, 11, 5, 3, 7] (.low))))))) (.prime 353 [3] (.raise 3719 3719 [] (.exp 4 (.force 4 5 (.high)) (.raise 3836 3847 [3, 11, 23, 3, 5] (.low)))) (.prime 359 [5, 3] (.raise 3320 3323 [3] (.exp 4 (.force 4 59 (.high)) (.raise 3410 3413 [3] (.exp 0 (.force 0 13 (.high)) (.exp 2 (.force 2 43 (.high)) (.exp 3 (.force 3 732541 (.low)) (.prime 3433 [5, 3, 13, 11, 3, 5, 23, 3, 47] (.exp 5 (.force 5 569 (.high)) (.exp 1 (.force 1 19 (.high)) (.exp 4 (.force 4 19 (.high)) (.high)))) (.low)))))))) (.prime 367 [19, 3, 5] (.raise 2935 2939 [5, 3] (.low)) (.prime 373 [3, 7] (.raise 2490 2503 [47, 3, 5, 11, 3, 41] (.low)) (.prime 379 [3, 13] (.raise 2209 2213 [47, 3] (.exp 4 (.force 4 17 (.high)) (.assume 0))) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked128
    · exact checked134
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked136 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨31,4,false⟩, ⟨307,2,false⟩] 311 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 461 461 [] (.prime 463 [] (.exp 5 (.low) (.high)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked137 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨31,4,false⟩] 311 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 313 [] (.raise 452 457 [3, 5] (.low)) (.prime 317 [3] (.raise 446 449 [3] (.low)) (.prime 331 [11, 3, 17, 5, 3, 7] (.raise 438 439 [] (.exp 4 (.force 4 53 (.high)) (.raise 440 443 [3] (.low)))) (.prime 337 [3, 5] (.raise 416 419 [3] (.low)) (.prime 347 [3, 11, 7, 3] (.raise 405 409 [3, 11] (.low)) (.prime 349 [] (.raise 393 397 [3, 5] (.low)) (.prime 353 [3] (.raise 389 389 [] (.exp 4 (.force 4 5 (.high)) (.raise 390 397 [17, 3, 5] (.low)))) (.prime 359 [5, 3] (.raise 384 389 [5, 3] (.low)) (.prime 367 [19, 3, 5] (.raise 378 379 [] (.prime 383 [3] (.exp 0 (.force 0 13 (.high)) (.exp 2 (.force 2 43 (.high)) (.exp 3 (.force 3 5 (.high)) (.exp 1 (.force 1 19 (.high)) (.exp 4 (.force 4 37 (.high)) (.exp 5 (.force 5 61 (.high)) (.high))))))) (.low))) (.prime 373 [3, 7] (.low) (.low)))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked138 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨31,4,false⟩] 241 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨31,4,false⟩, ⟨307,2,false⟩],311), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨31,4,false⟩],311)]) ?_ (tree := (.prime 251 [3, 5, 13, 3] (.raise 775 787 [5, 3, 19, 11, 3, 5] (.low)) (.prime 257 [11, 3] (.raise 695 701 [5, 17, 3] (.low)) (.prime 263 [7, 3] (.raise 646 647 [] (.exp 4 (.force 4 43 (.high)) (.raise 652 653 [] (.low)))) (.prime 269 [5, 3] (.raise 616 617 [] (.prime 619 [] (.exp 5 (.force 5 103 (.high)) (.exp 0 (.force 0 13 (.high)) (.high))) (.low))) (.prime 271 [] (.raise 581 587 [7, 11, 3] (.low)) (.prime 277 [3, 5] (.raise 576 577 [] (.prime 587 [3, 7, 11, 3] (.exp 5 (.force 5 17 (.high)) (.exp 0 (.force 0 13 (.high)) (.exp 2 (.force 2 43 (.high)) (.exp 4 (.force 4 24571 (.high)) (.high))))) (.low))) (.prime 281 [3] (.raise 547 547 [] (.exp 4 (.force 4 139 (.high)) (.raise 551 557 [19, 7, 3] (.low)))) (.prime 283 [] (.raise 532 541 [13, 5, 3, 7] (.low)) (.prime 293 [3, 7, 17, 3] (.raise 529 541 [23, 3, 13, 5, 3, 7] (.low)) (.prime 307 [5, 3, 13, 7, 3, 5] (.raise 494 499 [3, 7] (.low)) (.prime 311 [3] (.assume 0) (.assume 1))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked136
    · exact checked137
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked139 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨37,3,false⟩] 131 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 137 [7, 3] (.raise 316 317 [] (.exp 3 (.four 3) (.exp 4 (.force 4 17293 (.low)) (.prime 331 [11, 3, 17, 5, 3, 7] (.exp 5 (.force 5 53 (.high)) (.high)) (.low))))) (.prime 139 [] (.raise 282 283 [] (.exp 4 (.force 4 23 (.high)) (.raise 286 293 [7, 17, 3] (.low)))) (.prime 149 [3, 11, 5, 3] (.raise 278 281 [3] (.low)) (.prime 151 [] (.raise 242 251 [3, 5, 13, 3] (.low)) (.prime 157 [3, 5] (.raise 239 239 [] (.exp 3 (.four 3) (.prime 241 [] (.high) (.low)))) (.prime 163 [3, 7] (.raise 224 227 [3] (.low)) (.prime 167 [3] (.raise 214 223 [5, 7, 3, 13] (.low)) (.prime 173 [13, 3] (.raise 208 211 [11] (.low)) (.prime 179 [5, 3] (.raise 198 199 [] (.exp 4 (.force 4 29 (.high)) (.exp 3 (.four 3) (.prime 211 [3, 7, 5, 3, 11] (.high) (.low))))) (.prime 181 [] (.raise 192 193 [] (.low)) (.prime 191 [3, 5, 11, 3] (.low) (.low))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked140 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩, ⟨103,2,true⟩] 229 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 3571 (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked141 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩, ⟨103,4,false⟩] 229 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 233 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked142 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩] 107 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 109 [] (.raise 211 211 [] (.exp 0 (.force 0 797161 (.low)) (.exp 4 (.force 4 13 (.high)) (.prime 223 [3, 5, 7, 3, 13] (.high) (.low))))) (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.raise 200 211 [3, 7, 5, 3, 11] (.low)) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 188 191 [3] (.exp 4 (.force 4 19 (.high)) (.exp 4 (.force 4 13 (.high)) (.prime 193 [] (.high) (.low))))) (.prime 131 [3] (.raise 161 163 [7] (.low)) (.prime 137 [7, 3] (.raise 155 157 [5] (.low)) (.prime 139 [] (.raise 146 149 [3] (.low)) (.prime 149 [3, 11, 5, 3] (.low) (.low)))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked143 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩] 71 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩, ⟨103,2,true⟩],229), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩, ⟨103,4,false⟩],229), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩],107)]) ?_ (tree := (.prime 73 [] (.high) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 1928 1931 [3] (.exp 4 (.force 4 37 (.high)) (.raise 2997 2999 [3] (.exp 4 (.force 4 1801 (.high)) (.raise 3020 3023 [3] (.exp 0 (.force 0 797161 (.low)) (.raise 3026 3037 [3, 13, 7, 3, 5] (.low)))))))) (.prime 83 [3] (.raise 721 727 [7, 3, 5] (.low)) (.prime 89 [5, 3] (.raise 499 499 [] (.exp 4 (.force 4 19 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 503 [3] (.high) (.low))))) (.prime 97 [7, 3, 5] (.raise 339 347 [3, 11, 7, 3] (.exp 4 (.force 4 5 (.high)) (.raise 354 359 [5, 3] (.low)))) (.prime 101 [3] (.raise 259 263 [7, 3] (.exp 4 (.low) (.raise 266 269 [3] (.low)))) (.prime 103 [] (.raise 234 239 [5, 3] (.exp 4 (.force 4 17 (.high)) (.raise 240 241 [] (.low)))) (.prime 107 [3] (.raise 229 229 [] (.exp 0 (.force 0 797161 (.low)) (.exp 4 (.assume 0) (.assume 1)))) (.assume 2))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked140
    · exact checked141
    · exact checked142
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked144 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,3,false⟩] 109 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.raise 227 227 [] (.exp 4 (.force 4 5 (.high)) (.raise 232 233 [] (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 212 223 [3, 5, 7, 3, 13] (.low)) (.prime 131 [3] (.raise 178 179 [] (.low)) (.prime 137 [7, 3] (.raise 170 173 [3] (.low)) (.prime 139 [] (.raise 160 163 [7] (.low)) (.prime 149 [3, 11, 5, 3] (.raise 158 163 [3, 7] (.low)) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked145 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨43,4,false⟩, ⟨101,1,false⟩] 103 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 207 211 [3, 11] (.exp 4 (.force 4 17 (.high)) (.exp 4 (.force 4 10303 (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 223 [3, 5, 7, 3, 13] (.high) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked146 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨43,4,false⟩] 103 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 107 [3] (.raise 203 211 [7, 5, 3, 11] (.low)) (.prime 109 [] (.raise 189 191 [3] (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.raise 180 181 [] (.exp 4 (.force 4 5 (.high)) (.raise 183 191 [3, 5, 11, 3] (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 170 173 [3] (.low)) (.prime 131 [3] (.raise 147 149 [3] (.low)) (.prime 137 [7, 3] (.raise 142 149 [11, 5, 3] (.low)) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked147 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨47,4,false⟩, ⟨89,1,false⟩] 181 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 5 (.high)) (.raise 185 191 [5, 11, 3] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked148 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨47,4,false⟩] 97 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 101 [3] (.raise 155 157 [5] (.exp 4 (.low) (.exp 4 (.force 4 3169 (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 163 [3, 7] (.exp 5 (.force 5 79 (.high)) (.high)) (.low)))))) (.prime 103 [] (.raise 146 149 [3] (.low)) (.prime 107 [3] (.raise 144 149 [5, 3] (.low)) (.prime 109 [] (.raise 136 137 [] (.exp 0 (.force 0 797161 (.low)) (.exp 4 (.force 4 13 (.high)) (.prime 139 [] (.exp 5 (.force 5 23 (.high)) (.high)) (.low))))) (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.raise 132 137 [7, 3] (.low)) (.prime 127 [5, 3, 7, 11, 3, 5] (.exp 4 (.force 4 19 (.high)) (.raise 128 131 [3] (.low))) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked149 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨53,1,true⟩, ⟨97,3,false⟩] 109 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked150 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨53,3,false⟩, ⟨97,1,false⟩] 113 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.low) (.exp 4 (.force 4 3169 (.low)) (.exp 0 (.force 0 797161 (.low)) (.raise 114 127 [5, 3, 7, 11, 3, 5] (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked151 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨53,2,false⟩] 59 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨53,3,false⟩, ⟨97,1,false⟩],113)]) ?_ (tree := (.exp 3 (.force 3 409 (.raise 60 61 [] (.low))) (.prime 61 [] (.raise 480 487 [13, 3, 5] (.low)) (.prime 67 [3, 5] (.raise 343 347 [7, 3] (.exp 4 (.force 4 31 (.high)) (.raise 377 379 [13] (.low)))) (.prime 71 [3] (.raise 242 251 [3, 5, 13, 3] (.low)) (.prime 73 [] (.raise 200 211 [3, 7, 5, 3, 11] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 180 181 [] (.exp 4 (.force 4 37 (.high)) (.raise 186 191 [11, 3] (.low)))) (.prime 83 [3] (.raise 155 157 [5] (.low)) (.prime 89 [5, 3] (.raise 142 149 [11, 5, 3] (.low)) (.prime 97 [7, 3, 5] (.raise 125 127 [5] (.exp 4 (.force 4 5 (.high)) (.exp 4 (.force 4 8011 (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 131 [3] (.high) (.low)))))) (.prime 101 [3] (.raise 112 113 [] (.assume 0)) (.prime 103 [] (.raise 107 107 [] (.exp 4 (.force 4 17 (.high)) (.raise 108 109 [] (.low)))) (.prime 107 [3] (.low) (.low))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked150
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked152 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨53,1,false⟩] 59 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨53,1,true⟩, ⟨97,3,false⟩],109), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨53,2,false⟩],59)]) ?_ (tree := (.exp 3 (.prime 61 [] (.raise 410 419 [3, 7, 5, 3] (.low)) (.prime 67 [3, 5] (.raise 306 307 [] (.exp 4 (.force 4 31 (.high)) (.raise 333 337 [3, 5] (.low)))) (.prime 71 [3] (.raise 222 223 [] (.exp 4 (.force 4 31 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 227 [3] (.high) (.low)))))) (.prime 73 [] (.raise 187 191 [11, 3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 169 173 [13, 3] (.exp 4 (.force 4 37 (.high)) (.raise 174 179 [5, 3] (.low)))) (.prime 83 [3] (.raise 147 149 [3] (.low)) (.prime 89 [5, 3] (.raise 135 137 [3] (.low)) (.prime 97 [7, 3, 5] (.raise 120 127 [11, 3, 5] (.low)) (.prime 101 [3] (.raise 108 109 [] (.exp 4 (.low) (.exp 4 (.force 4 3169 (.low)) (.assume 0)))) (.prime 103 [] (.exp 4 (.force 4 17 (.high)) (.raise 104 107 [3] (.low))) (.low)))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked149
    · exact checked151
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked153 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨61,3,false⟩, ⟨73,1,false⟩] 127 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 37 (.high)) (.exp 4 (.force 4 1801 (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 131 [3] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked154 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨61,3,false⟩] 83 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 89 [5, 3] (.raise 104 107 [3] (.low)) (.prime 97 [7, 3, 5] (.low) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked155 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨71,4,false⟩, ⟨79,4,false⟩, ⟨89,2,true⟩] 97 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 5 8011 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked156 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 67 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨71,4,false⟩, ⟨79,4,false⟩, ⟨89,2,true⟩],97)]) ?_ (tree := (.prime 71 [3] (.exp 3 (.force 3 31 (.high)) (.prime 73 [] (.raise 111 113 [3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 104 107 [3] (.low)) (.prime 83 [3] (.raise 96 97 [] (.low)) (.prime 89 [5, 3] (.raise 90 97 [7, 3, 5] (.low)) (.low))))))) (.prime 73 [] (.exp 3 (.force 3 5113 (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 96 97 [] (.exp 4 (.force 4 37 (.high)) (.raise 98 101 [3] (.low)))) (.prime 83 [3] (.raise 88 89 [] (.exp 4 (.force 4 43 (.high)) (.prime 97 [7, 3, 5] (.exp 5 (.force 5 5 (.high)) (.exp 5 (.assume 0) (.high))) (.low)))) (.low))))) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.exp 3 (.force 3 37 (.high)) (.exp 3 (.force 3 1801 (.low)) (.prime 83 [3] (.raise 86 89 [3] (.low)) (.low)))) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked155
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked157 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 53 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨53,1,false⟩],59), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨61,3,false⟩, ⟨73,1,false⟩],127), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨61,3,false⟩],83), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],67)]) ?_ (tree := (.prime 59 [5, 3] (.assume 0) (.prime 61 [] (.exp 3 (.force 3 3541 (.low)) (.prime 67 [3, 5] (.raise 205 211 [5, 3, 11] (.exp 4 (.force 4 31 (.high)) (.raise 217 223 [7, 3, 13] (.low)))) (.prime 71 [3] (.raise 164 167 [3] (.low)) (.prime 73 [] (.raise 144 149 [5, 3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 133 137 [7, 3] (.low)) (.prime 83 [3] (.raise 119 127 [7, 11, 3, 5] (.low)) (.prime 89 [5, 3] (.raise 111 113 [3] (.low)) (.prime 97 [7, 3, 5] (.raise 100 101 [] (.exp 4 (.force 4 5 (.high)) (.raise 102 103 [] (.low)))) (.low)))))))))) (.prime 67 [3, 5] (.exp 3 (.force 3 31 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 71 [3] (.raise 150 151 [] (.low)) (.prime 73 [] (.raise 133 137 [7, 3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 124 127 [5] (.assume 1)) (.prime 83 [3] (.raise 112 113 [] (.low)) (.assume 2)))))))) (.assume 3))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked152
    · exact checked153
    · exact checked154
    · exact checked156
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked158 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 47 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨47,4,false⟩, ⟨89,1,false⟩],181), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨47,4,false⟩],97), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],53)]) ?_ (tree := (.prime 53 [7, 3] (.raise 60 61 [] (.exp 3 (.force 3 37 (.high)) (.prime 67 [3, 5] (.raise 2191 2203 [7, 3, 5, 13, 3, 31] (.exp 4 (.force 4 31 (.high)) (.raise 5208 5209 [] (.exp 4 (.force 4 13 (.high)) (.raise 5328 5333 [73, 3] (.exp 1 (.force 1 29 (.high)) (.raise 5362 5381 [31, 5, 3, 7, 41, 3, 5, 19, 3] (.exp 0 (.force 0 797161 (.low)) (.exp 0 (.force 0 13 (.high)) (.exp 4 (.four 4) (.raise 5382 5387 [7, 3] (.low)))))))))))) (.prime 71 [3] (.raise 594 599 [5, 3] (.low)) (.prime 73 [] (.raise 394 397 [5] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 322 331 [17, 5, 3, 7] (.exp 4 (.force 4 37 (.high)) (.raise 342 347 [7, 3] (.low)))) (.prime 83 [3] (.raise 251 251 [] (.exp 4 (.force 4 43 (.high)) (.exp 0 (.force 0 797161 (.low)) (.raise 252 257 [11, 3] (.low))))) (.prime 89 [5, 3] (.raise 218 223 [3, 13] (.low)) (.prime 97 [7, 3, 5] (.raise 180 181 [] (.assume 0)) (.assume 1))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked147
    · exact checked148
    · exact checked157
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked159 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 43 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨43,4,false⟩, ⟨101,1,false⟩],103), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨43,4,false⟩],103), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],47)]) ?_ (tree := (.prime 47 [3] (.raise 68 71 [3] (.exp 3 (.force 3 631 (.raise 76 79 [7] (.low))) (.prime 73 [] (.raise 1958 1973 [3, 37, 13, 3, 7, 11, 3] (.exp 4 (.force 4 5113 (.low)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.raise 1975 1979 [5, 3] (.low)))))) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 921 929 [3, 13, 5, 3] (.exp 4 (.force 4 37 (.high)) (.raise 1110 1117 [11, 3, 5] (.low)))) (.prime 83 [3] (.raise 512 521 [3, 5, 11, 3] (.low)) (.prime 89 [5, 3] (.raise 389 389 [] (.exp 4 (.force 4 19 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 397 [17, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))))) (.prime 97 [7, 3, 5] (.raise 284 293 [3, 7, 17, 3] (.exp 4 (.force 4 5 (.high)) (.raise 295 307 [5, 3, 13, 7, 3, 5] (.low)))) (.prime 101 [3] (.raise 225 227 [3] (.exp 4 (.low) (.raise 231 233 [3] (.low)))) (.prime 103 [] (.assume 0) (.assume 1))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked145
    · exact checked146
    · exact checked158
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked160 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 41 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩, ⟨41,1,true⟩],71), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨41,3,false⟩],109), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],43)]) ?_ (tree := (.prime 43 [] (.raise 71 71 [] (.exp 3 (.assume 0) (.raise 74 79 [3, 7] (.exp 3 (.force 3 1723 (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 83 [3] (.raise 1262 1277 [3, 5, 7, 3, 31, 19, 3] (.low)) (.prime 89 [5, 3] (.raise 709 709 [] (.exp 4 (.force 4 19 (.high)) (.raise 710 719 [3, 23, 5, 3] (.low)))) (.prime 97 [7, 3, 5] (.raise 424 431 [5, 7, 3] (.exp 4 (.force 4 5 (.high)) (.raise 448 449 [] (.exp 4 (.force 4 8011 (.low)) (.exp 0 (.force 0 797161 (.low)) (.exp 3 (.four 3) (.prime 457 [11, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))))))) (.prime 101 [3] (.raise 306 307 [] (.exp 4 (.low) (.raise 316 317 [] (.low)))) (.prime 103 [] (.raise 272 277 [3, 5] (.exp 4 (.force 4 17 (.high)) (.raise 279 281 [3] (.low)))) (.prime 107 [3] (.raise 265 269 [5, 3] (.low)) (.prime 109 [] (.raise 242 251 [3, 5, 13, 3] (.low)) (.assume 1))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked143
    · exact checked144
    · exact checked159
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked161 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨37,3,false⟩],131), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],41)]) ?_ (tree := (.prime 41 [3] (.raise 87 89 [3] (.exp 3 (.force 3 19 (.high)) (.raise 92 97 [3, 5] (.exp 3 (.force 3 67 (.high)) (.exp 1 (.force 1 29 (.high)) (.prime 101 [3] (.raise 1764 1777 [5, 3, 29, 7, 3, 5] (.exp 4 (.low) (.raise 2166 2179 [11, 3, 13, 41, 3, 7] (.low)))) (.prime 103 [] (.raise 1030 1031 [] (.exp 4 (.force 4 17 (.high)) (.raise 1144 1151 [5, 31, 3] (.low)))) (.prime 107 [3] (.raise 936 937 [] (.exp 0 (.force 0 797161 (.low)) (.exp 4 (.force 4 3571 (.low)) (.exp 3 (.four 3) (.raise 938 941 [3] (.low)))))) (.prime 109 [] (.raise 697 701 [17, 3] (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.raise 592 593 [] (.exp 4 (.force 4 5 (.high)) (.raise 622 631 [7, 5, 3, 17] (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 497 499 [7] (.exp 4 (.force 4 19 (.high)) (.raise 517 521 [11, 3] (.low)))) (.prime 131 [3] (.raise 343 347 [7, 3] (.low)) (.assume 0)))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked139
    · exact checked160
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked162 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨31,4,false⟩],241), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],37)]) ?_ (tree := (.prime 37 [3, 5] (.raise 183 191 [3, 5, 11, 3] (.exp 3 (.force 3 331 (.raise 410 419 [3, 7, 5, 3] (.low))) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 193 [] (.raise 5484 5501 [5, 3, 11, 17, 3, 5, 23, 3] (.low)) (.prime 197 [3] (.raise 3794 3797 [3] (.exp 4 (.force 4 97 (.high)) (.raise 4221 4229 [3, 41, 5, 3] (.low)))) (.prime 199 [] (.raise 2715 2719 [3, 11] (.exp 4 (.low) (.raise 2919 2927 [3, 23, 37, 3] (.low)))) (.prime 211 [3, 7, 5, 3, 11] (.raise 2539 2539 [] (.exp 4 (.force 4 13267 (.low)) (.raise 2540 2543 [3] (.low)))) (.prime 223 [3, 5, 7, 3, 13] (.raise 1468 1471 [13] (.low)) (.prime 227 [3] (.raise 1067 1069 [11] (.low)) (.prime 229 [] (.raise 984 991 [5, 3, 23] (.low)) (.prime 233 [3] (.raise 931 937 [7, 3, 5] (.exp 4 (.force 4 5 (.high)) (.raise 948 953 [13, 3] (.low)))) (.prime 239 [5, 3] (.raise 870 877 [13, 3, 5] (.exp 4 (.force 4 13 (.high)) (.raise 885 887 [3] (.low)))) (.prime 241 [] (.raise 807 809 [3] (.low)) (.assume 0))))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked138
    · exact checked161
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked163 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨503,2,false⟩] 3637 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 0 (.force 0 11 (.high)) (.exp 1 (.force 1 19 (.high)) (.prime 3643 [3, 11] (.exp 5 (.force 5 107 (.high)) (.high)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked164 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨577,1,false⟩] 1877 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.low) (.raise 1885 1889 [5, 3] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked165 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨653,1,false⟩] 1361 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 109 (.high)) (.raise 1365 1367 [3] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked166 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨839,2,false⟩] 853 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 932 937 [3, 5] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked167 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩] 853 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 857 [3] (.raise 915 919 [3, 7] (.low)) (.prime 859 [] (.raise 910 911 [] (.exp 4 (.force 4 11 (.high)) (.prime 919 [11, 3, 7] (.high) (.low)))) (.prime 863 [3] (.raise 909 911 [3] (.low)) (.prime 877 [5, 3, 11, 13, 3, 5] (.raise 904 907 [5] (.low)) (.prime 881 [3] (.raise 888 907 [7, 3, 19, 5, 3, 29, 17, 3, 5] (.low)) (.prime 883 [] (.raise 884 887 [3] (.low)) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked168 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩] 751 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨839,2,false⟩],853), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩],853)]) ?_ (tree := (.prime 757 [3, 5] (.raise 1072 1087 [29, 5, 3, 13, 23, 3, 5] (.low)) (.prime 761 [3] (.raise 1058 1061 [3] (.low)) (.prime 769 [7, 3, 13] (.raise 1051 1051 [] (.exp 4 (.force 4 127 (.high)) (.raise 1052 1061 [3, 5, 7, 3] (.low)))) (.prime 773 [3] (.raise 1036 1039 [17] (.low)) (.prime 787 [5, 3, 19, 11, 3, 5] (.raise 1029 1031 [3] (.low)) (.prime 797 [3, 7, 13, 3] (.raise 1006 1009 [19] (.low)) (.prime 809 [17, 3, 11, 5, 3] (.raise 989 991 [23] (.exp 4 (.force 4 19 (.high)) (.exp 0 (.force 0 11 (.high)) (.prime 997 [3, 5] (.high) (.low))))) (.prime 811 [] (.raise 971 971 [] (.exp 4 (.force 4 5 (.high)) (.raise 973 977 [7, 3] (.low)))) (.prime 821 [3, 5, 19, 3] (.raise 970 971 [] (.low)) (.prime 823 [] (.raise 954 967 [5, 3, 7, 31, 3, 5] (.low)) (.prime 827 [3] (.raise 953 953 [] (.prime 967 [5, 3, 7, 31, 3, 5] (.exp 5 (.force 5 53 (.high)) (.high)) (.low))) (.prime 829 [] (.raise 948 953 [13, 3] (.low)) (.prime 839 [3, 7, 5, 3] (.raise 944 947 [3] (.low)) (.prime 853 [29, 3, 5, 7, 3, 23] (.assume 0) (.assume 1)))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked166
    · exact checked167
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked169 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩] 659 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩],751)]) ?_ (tree := (.prime 661 [] (.raise 1340 1361 [3, 17, 5, 3, 19, 7, 3, 5, 23, 3] (.low)) (.prime 673 [3, 5, 23, 3, 11] (.raise 1327 1327 [] (.exp 4 (.force 4 331 (.high)) (.raise 1331 1361 [11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3] (.low)))) (.prime 677 [3] (.raise 1282 1283 [] (.exp 4 (.force 4 337 (.high)) (.raise 1285 1289 [5, 3] (.low)))) (.prime 683 [7, 3] (.raise 1267 1277 [7, 3, 31, 19, 3] (.low)) (.prime 691 [5, 3, 13] (.raise 1250 1259 [3, 7, 5, 3] (.low)) (.prime 701 [3, 5, 17, 3] (.raise 1224 1229 [5, 3] (.low)) (.prime 709 [19, 3, 7] (.raise 1191 1193 [3] (.exp 4 (.low) (.raise 1194 1201 [5, 3, 11] (.low)))) (.prime 719 [3, 23, 5, 3] (.raise 1169 1171 [7] (.exp 4 (.force 4 5 (.high)) (.exp 0 (.force 0 11 (.high)) (.prime 1181 [3, 5, 11, 3] (.high) (.low))))) (.prime 727 [7, 3, 5] (.raise 1145 1151 [5, 31, 3] (.low)) (.prime 733 [3, 17] (.raise 1125 1129 [3, 7] (.low)) (.prime 739 [3, 11] (.raise 1109 1109 [] (.exp 4 (.force 4 367 (.high)) (.raise 1111 1117 [11, 3, 5] (.low)))) (.prime 743 [3] (.raise 1098 1103 [7, 3] (.low)) (.prime 751 [5, 3, 7] (.raise 1089 1091 [3] (.low)) (.assume 0))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked168
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked170 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩] 587 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨653,1,false⟩],1361), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩],659)]) ?_ (tree := (.prime 593 [19, 3] (.raise 1785 1787 [3] (.low)) (.prime 599 [5, 3] (.raise 1724 1733 [3, 11, 7, 3] (.low)) (.prime 601 [] (.raise 1683 1693 [3, 5, 7, 3, 19] (.low)) (.prime 607 [3, 5] (.raise 1660 1663 [11] (.exp 4 (.force 4 43 (.high)) (.raise 1667 1667 [] (.exp 0 (.force 0 11 (.high)) (.prime 1669 [] (.high) (.low)))))) (.prime 613 [3, 13] (.raise 1623 1627 [3, 5] (.low)) (.prime 617 [3] (.raise 1575 1579 [3, 19] (.exp 4 (.force 4 307 (.high)) (.raise 1581 1583 [3] (.low)))) (.prime 619 [] (.raise 1549 1549 [] (.exp 4 (.force 4 103 (.high)) (.raise 1555 1559 [5, 3] (.low)))) (.prime 631 [3, 7, 5, 3, 17] (.raise 1543 1543 [] (.exp 0 (.force 0 11 (.high)) (.prime 1549 [3, 7] (.high) (.low)))) (.prime 641 [3, 5, 7, 3] (.raise 1473 1481 [3, 5, 7, 3] (.low)) (.prime 643 [] (.raise 1416 1423 [13, 3, 7] (.low)) (.prime 647 [3] (.raise 1411 1423 [17, 3, 5, 13, 3, 7] (.low)) (.prime 653 [11, 3] (.raise 1392 1399 [7, 3, 11] (.low)) (.prime 659 [5, 3] (.raise 1361 1361 [] (.assume 0)) (.assume 1))))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked165
    · exact checked169
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked171 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩] 509 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨577,1,false⟩],1877), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩],587)]) ?_ (tree := (.prime 521 [7, 3, 5, 11, 3] (.raise 3307 3307 [] (.exp 4 (.force 4 5 (.high)) (.raise 3350 3359 [3, 7, 5, 3] (.low)))) (.prime 523 [] (.raise 2877 2879 [3] (.exp 4 (.force 4 29 (.high)) (.raise 2908 2909 [] (.exp 0 (.force 0 11 (.high)) (.prime 2917 [41, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))))) (.prime 541 [3, 17, 23, 3, 13, 5, 3, 7] (.raise 2847 2851 [3, 7] (.low)) (.prime 547 [3, 5] (.raise 2390 2393 [3] (.exp 4 (.force 4 271 (.high)) (.raise 2410 2411 [] (.low)))) (.prime 557 [3, 19, 7, 3] (.raise 2297 2297 [] (.exp 0 (.force 0 11 (.high)) (.raise 2298 2309 [11, 3, 7, 5, 3] (.low)))) (.prime 563 [13, 3] (.raise 2121 2129 [3, 11, 5, 3] (.exp 4 (.force 4 31 (.high)) (.raise 2136 2137 [] (.low)))) (.prime 569 [5, 3] (.raise 2052 2053 [] (.low)) (.prime 571 [] (.raise 1964 1973 [3, 7, 11, 3] (.exp 4 (.force 4 5 (.high)) (.raise 1976 1979 [3] (.low)))) (.prime 577 [3, 5] (.raise 1952 1973 [3, 5, 19, 3, 37, 13, 3, 7, 11, 3] (.low)) (.prime 587 [3, 7, 11, 3] (.raise 1874 1877 [3] (.assume 0)) (.assume 1)))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked164
    · exact checked170
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked172 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩] 457 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩, ⟨503,2,false⟩],3637), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩],509)]) ?_ (tree := (.prime 461 [3] (.raise 12609 12611 [3] (.exp 4 (.force 4 229 (.high)) (.raise 13417 13417 [] (.exp 0 (.force 0 11 (.high)) (.raise 13429 13441 [13, 3, 7, 5, 3, 89] (.low)))))) (.prime 463 [] (.raise 10178 10181 [3] (.exp 4 (.force 4 11 (.high)) (.raise 10689 10691 [3] (.exp 0 (.force 0 11 (.high)) (.raise 10696 10709 [19, 13, 3, 7, 5, 3] (.low)))))) (.prime 467 [3] (.raise 9714 9719 [5, 3] (.exp 0 (.force 0 11 (.high)) (.exp 1 (.force 1 19 (.high)) (.raise 9722 9733 [3, 5, 71, 3, 37] (.low))))) (.prime 479 [7, 3, 11, 5, 3] (.raise 8231 8231 [] (.exp 0 (.force 0 11 (.high)) (.raise 8236 8237 [] (.exp 1 (.force 1 19 (.high)) (.prime 8243 [7, 3] (.exp 5 (.force 5 1373 (.high)) (.high)) (.low)))))) (.prime 487 [13, 3, 5] (.raise 5706 5711 [13, 3] (.low)) (.prime 491 [3] (.raise 4771 4783 [13, 3, 5, 17, 3, 7] (.low)) (.prime 499 [17, 3, 7] (.raise 4417 4421 [7, 3] (.low)) (.prime 503 [3] (.raise 3860 3863 [3] (.low)) (.prime 509 [5, 3] (.raise 3636 3637 [] (.assume 0)) (.assume 1))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked163
    · exact checked171
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked173 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨19,6,false⟩] 337 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 347 [3, 11, 7, 3] (.raise 418 419 [] (.exp 4 (.low) (.prime 421 [] (.high) (.low)))) (.prime 349 [] (.raise 405 409 [3, 11] (.low)) (.prime 353 [3] (.raise 401 401 [] (.exp 4 (.force 4 5 (.high)) (.raise 402 409 [13, 3, 11] (.low)))) (.prime 359 [5, 3] (.raise 396 397 [] (.exp 4 (.force 4 59 (.high)) (.prime 401 [3] (.exp 5 (.force 5 199 (.high)) (.high)) (.low)))) (.prime 367 [19, 3, 5] (.raise 390 397 [17, 3, 5] (.low)) (.prime 373 [3, 7] (.raise 381 383 [3] (.low)) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked174 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨19,6,false⟩] 263 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨19,6,false⟩],337)]) ?_ (tree := (.prime 269 [5, 3] (.raise 646 647 [] (.prime 653 [11, 3] (.exp 0 (.force 0 11 (.high)) (.high)) (.low))) (.prime 271 [] (.raise 608 613 [3, 13] (.exp 4 (.force 4 5 (.high)) (.prime 617 [3] (.exp 5 (.force 5 307 (.high)) (.high)) (.low)))) (.prime 277 [3, 5] (.raise 603 607 [3, 5] (.low)) (.prime 281 [3] (.raise 571 571 [] (.exp 4 (.force 4 139 (.high)) (.raise 575 577 [5] (.low)))) (.prime 283 [] (.raise 554 557 [3] (.exp 4 (.force 4 47 (.high)) (.raise 558 563 [13, 3] (.low)))) (.prime 293 [3, 7, 17, 3] (.raise 551 557 [19, 7, 3] (.low)) (.prime 307 [5, 3, 13, 7, 3, 5] (.raise 513 521 [3, 5, 11, 3] (.low)) (.prime 311 [3] (.raise 478 479 [] (.low)) (.prime 313 [] (.raise 468 479 [7, 3, 11, 5, 3] (.low)) (.prime 317 [3] (.raise 462 463 [] (.exp 4 (.force 4 157 (.high)) (.raise 464 467 [3] (.low)))) (.prime 331 [11, 3, 17, 5, 3, 7] (.raise 453 457 [3, 5] (.low)) (.prime 337 [3, 5] (.raise 429 431 [3] (.low)) (.assume 0)))))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked173
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked175 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨19,4,false⟩] 229 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨19,6,false⟩],263)]) ?_ (tree := (.prime 233 [3] (.raise 1001 1009 [7, 17, 3, 19] (.exp 4 (.force 4 5 (.high)) (.raise 1020 1021 [] (.exp 3 (.force 3 151 (.high)) (.exp 0 (.force 0 11 (.high)) (.prime 1031 [3, 5, 13, 3] (.exp 5 (.force 5 73 (.high)) (.exp 4 (.force 4 97 (.high)) (.high))) (.low))))))) (.prime 239 [5, 3] (.raise 931 937 [7, 3, 5] (.exp 4 (.low) (.raise 947 947 [] (.exp 3 (.force 3 151 (.high)) (.raise 948 953 [13, 3] (.low)))))) (.exp 3 (.force 3 151 (.high)) (.prime 241 [] (.raise 859 859 [] (.prime 863 [3] (.high) (.low))) (.prime 251 [3, 5, 13, 3] (.raise 823 823 [] (.exp 4 (.force 4 11 (.high)) (.raise 834 839 [5, 3] (.low)))) (.prime 257 [11, 3] (.raise 733 733 [] (.prime 739 [3, 11] (.exp 5 (.force 5 367 (.high)) (.high)) (.low))) (.prime 263 [7, 3] (.raise 679 683 [7, 3] (.exp 4 (.force 4 43 (.high)) (.raise 686 691 [3, 13] (.low)))) (.assume 0))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked174
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked176 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨23,4,false⟩, ⟨107,2,false⟩] 109 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 179 179 [] (.exp 0 (.force 0 797161 (.low)) (.exp 4 (.force 4 127 (.high)) (.prime 181 [] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked177 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨23,4,false⟩] 109 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 0 (.force 0 797161 (.low)) (.prime 113 [3] (.raise 171 173 [3] (.exp 4 (.force 4 5 (.high)) (.raise 174 179 [5, 3] (.low)))) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 162 163 [] (.exp 4 (.force 4 19 (.high)) (.raise 164 167 [3] (.low)))) (.prime 131 [3] (.raise 141 149 [3, 11, 5, 3] (.low)) (.prime 137 [7, 3] (.prime 139 [] (.exp 5 (.low) (.high)) (.low)) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked178 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨29,3,false⟩, ⟨59,2,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 138 139 [] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked179 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨29,3,false⟩] 61 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 67 [3, 5] (.raise 124 127 [5] (.exp 4 (.force 4 31 (.high)) (.raise 128 131 [3] (.low)))) (.prime 71 [3] (.raise 108 109 [] (.low)) (.exp 3 (.four 3) (.prime 73 [] (.raise 99 101 [3] (.low)) (.exp 1 (.force 1 4733 (.low)) (.prime 79 [3, 7] (.raise 93 97 [3, 5] (.low)) (.prime 83 [3] (.raise 86 89 [3] (.low)) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked180 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨37,3,false⟩, ⟨41,1,false⟩] 127 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.low) (.raise 136 137 [] (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked181 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨37,3,false⟩] 43 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 47 [3] (.raise 118 127 [7, 11, 3, 5] (.low)) (.prime 53 [7, 3] (.raise 95 97 [5] (.low)) (.prime 59 [5, 3] (.raise 75 79 [3, 7] (.low)) (.prime 61 [] (.raise 67 67 [] (.exp 4 (.force 4 3541 (.low)) (.prime 71 [3] (.high) (.low)))) (.prime 67 [3, 5] (.low) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked182 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨41,3,false⟩, ⟨43,4,false⟩, ⟨89,1,false⟩] 97 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 5 (.high)) (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked183 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩] 41 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨41,3,false⟩, ⟨43,4,false⟩, ⟨89,1,false⟩],97)]) ?_ (tree := (.prime 43 [] (.exp 3 (.prime 47 [3] (.raise 85 89 [5, 3] (.low)) (.prime 53 [7, 3] (.raise 72 73 [] (.low)) (.prime 59 [5, 3] (.raise 60 61 [] (.exp 4 (.low) (.exp 4 (.force 4 409 (.low)) (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low))))) (.low)))) (.exp 3 (.force 3 1723 (.low)) (.prime 47 [3] (.raise 89 89 [] (.exp 4 (.force 4 631 (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 97 [7, 3, 5] (.assume 0) (.low))))) (.prime 53 [7, 3] (.raise 76 79 [7] (.low)) (.prime 59 [5, 3] (.raise 62 67 [3, 5] (.low)) (.low)))))) (.prime 47 [3] (.exp 3 (.force 3 631 (.low)) (.prime 53 [7, 3] (.raise 69 71 [3] (.low)) (.prime 59 [5, 3] (.exp 4 (.low) (.exp 4 (.force 4 409 (.low)) (.prime 61 [] (.high) (.low)))) (.low)))) (.prime 53 [7, 3] (.low) (.low))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked182
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked184 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩] 31 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨37,3,false⟩, ⟨41,1,false⟩],127), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨37,3,false⟩],43), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩],41)]) ?_ (tree := (.prime 37 [3, 5] (.exp 3 (.force 3 331 (.raise 42 43 [] (.low))) (.raise 38 41 [3] (.prime 43 [] (.raise 394 397 [5] (.exp 4 (.low) (.raise 511 521 [7, 3, 5, 11, 3] (.low)))) (.prime 47 [3] (.raise 321 331 [3, 17, 5, 3, 7] (.low)) (.prime 53 [7, 3] (.raise 195 197 [3] (.low)) (.prime 59 [5, 3] (.raise 126 127 [] (.exp 4 (.low) (.raise 132 137 [7, 3] (.low)))) (.prime 61 [] (.raise 105 107 [3] (.low)) (.prime 67 [3, 5] (.raise 96 97 [] (.exp 4 (.low) (.raise 99 101 [3] (.low)))) (.prime 71 [3] (.raise 86 89 [3] (.low)) (.prime 73 [] (.raise 80 83 [3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.low) (.low))))))))))))) (.prime 41 [3] (.exp 3 (.force 3 19 (.high)) (.exp 3 (.force 3 67 (.raise 59 59 [] (.exp 4 (.force 4 31 (.high)) (.prime 61 [] (.high) (.low))))) (.prime 43 [] (.raise 126 127 [] (.assume 0)) (.assume 1)))) (.assume 2)))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked180
    · exact checked181
    · exact checked183
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked185 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩] 29 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨29,3,false⟩, ⟨59,2,false⟩],61), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩, ⟨29,3,false⟩],61), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩],31)]) ?_ (tree := (.prime 31 [] (.raise 39 41 [3] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 67 (.raise 107 107 [] (.exp 4 (.force 4 31 (.high)) (.exp 1 (.force 1 4733 (.low)) (.prime 109 [] (.high) (.low)))))) (.prime 43 [] (.raise 4205 4211 [5, 7, 3] (.exp 4 (.exp 3 (.four 3) (.raise 4229 4229 [] (.exp 1 (.force 1 4733 (.low)) (.raise 4251 4253 [3] (.exp 0 (.force 0 797161 (.low)) (.raise 4261 4261 [] (.exp 0 (.force 0 11 (.high)) (.raise 4262 4271 [3, 5, 17, 3] (.low))))))))) (.high))) (.prime 47 [3] (.raise 1223 1223 [] (.exp 4 (.force 4 631 (.high)) (.raise 1242 1249 [11, 3, 29] (.low)))) (.prime 53 [7, 3] (.raise 352 353 [] (.exp 4 (.force 4 37 (.high)) (.exp 3 (.four 3) (.raise 354 359 [5, 3] (.low))))) (.prime 59 [5, 3] (.raise 177 179 [3] (.exp 4 (.low) (.raise 189 191 [3] (.low)))) (.prime 61 [] (.assume 0) (.assume 1))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked178
    · exact checked179
    · exact checked184
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked186 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩] 23 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨23,4,false⟩, ⟨107,2,false⟩],109), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨23,4,false⟩],109), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩],29)]) ?_ (tree := (.prime 29 [5, 3] (.raise 66 67 [] (.exp 3 (.force 3 79 (.raise 431 431 [] (.exp 4 (.force 4 43 (.high)) (.raise 432 433 [] (.low))))) (.prime 71 [3] (.high) (.prime 73 [] (.raise 1263 1277 [3, 5, 7, 3, 31, 19, 3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 732 733 [] (.exp 4 (.force 4 37 (.high)) (.raise 846 853 [7, 3, 23] (.low)))) (.prime 83 [3] (.raise 447 449 [3] (.low)) (.prime 89 [5, 3] (.raise 351 353 [3] (.low)) (.prime 97 [7, 3, 5] (.raise 263 263 [] (.exp 4 (.force 4 5 (.high)) (.raise 272 277 [3, 5] (.low)))) (.prime 101 [3] (.raise 212 223 [3, 5, 7, 3, 13] (.low)) (.prime 103 [] (.raise 195 197 [3] (.exp 4 (.force 4 17 (.high)) (.raise 199 199 [] (.exp 4 (.force 4 10303 (.low)) (.exp 0 (.force 0 797161 (.low)) (.prime 211 [3, 7, 5, 3, 11] (.high) (.low))))))) (.prime 107 [3] (.raise 192 193 [] (.low)) (.prime 109 [] (.assume 0) (.assume 1)))))))))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked176
    · exact checked177
    · exact checked185
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked187 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩] 19 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨19,4,false⟩],229), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩],23)]) ?_ (tree := (.prime 23 [3] (.raise 182 191 [3, 5, 11, 3] (.exp 3 (.force 3 127 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 193 [] (.raise 9304 9311 [5, 41, 3] (.exp 3 (.force 3 151 (.high)) (.raise 9339 9341 [3] (.exp 4 (.force 4 31 (.high)) (.raise 9351 9371 [3, 47, 5, 3, 7, 11, 3, 5, 17, 3] (.low)))))) (.prime 197 [3] (.raise 5299 5303 [7, 3] (.exp 4 (.force 4 97 (.high)) (.raise 6172 6173 [] (.exp 3 (.force 3 151 (.high)) (.raise 6187 6197 [23, 3, 41, 11, 3] (.low)))))) (.prime 199 [] (.raise 3408 3413 [7, 3] (.exp 4 (.force 4 11 (.high)) (.raise 3735 3739 [3, 37] (.exp 3 (.force 3 151 (.high)) (.raise 3740 3761 [3, 19, 5, 3, 23, 11, 3, 5, 13, 3] (.low)))))) (.prime 211 [3, 7, 5, 3, 11] (.raise 3134 3137 [3] (.exp 3 (.force 3 151 (.high)) (.raise 3138 3163 [43, 3, 7, 5, 3, 47, 23, 3, 5, 7, 3, 29] (.low)))) (.prime 223 [3, 5, 7, 3, 13] (.raise 1650 1657 [13, 3, 5] (.low)) (.prime 227 [3] (.raise 1160 1163 [3] (.low)) (.prime 229 [] (.raise 1062 1063 [] (.low)) (.assume 0)))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked175
    · exact checked186
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked188 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩] 17 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,1,true⟩, ⟨17,1,true⟩],457), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩],19)]) ?_ (tree := (.prime 19 [] (.raise 441 443 [3] (.exp 3 (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 449 [5, 3] (.raise 191401 191413 [7, 3, 5, 277, 3, 11] (.exp 0 (.force 0 11 (.high)) (.raise 193697 193703 [7, 11, 3] (.exp 1 (.force 1 19 (.high)) (.raise 194613 194647 [3, 5, 19, 3, 7, 11, 3, 41, 191, 3, 17, 5, 3, 151, 59, 3, 5] (.exp 0 (.force 0 1871 (.high)) (.raise 194874 194891 [5, 3, 23, 53, 3, 5, 7, 3] (.exp 4 (.force 4 28099 (.high)) (.raise 195311 195311 [] (.exp 0 (.force 0 1597 (.high)) (.raise 195341 195341 [] (.exp 1 (.force 1 1123 (.high)) (.raise 195359 195359 [] (.prime 195389 [347, 3, 5, 79, 3, 11, 29, 3, 7, 47, 3, 61, 5, 3] (.high) (.low))))))))))))))) (.prime 457 [11, 3, 5] (.raise 24749 24749 [] (.exp 4 (.force 4 5 (.high)) (.raise 28203 28211 [3, 5, 67, 3] (.exp 0 (.force 0 11 (.high)) (.raise 28253 28277 [19, 5, 3, 7, 59, 3, 5, 23, 3, 17, 7, 3] (.exp 1 (.force 1 19 (.high)) (.exp 0 (.force 0 1871 (.high)) (.raise 28278 28279 [] (.exp 4 (.force 4 97 (.high)) (.raise 28286 28289 [3] (.low))))))))))) (.assume 0))))) (.high))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked172
    · exact checked187
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked189 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩, ⟨41,3,false⟩] 79 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 83 [3] (.high) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked190 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨23,4,false⟩, ⟨139,2,false⟩] 149 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 550 557 [19, 7, 3] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked191 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨23,4,false⟩] 149 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 151 [] (.raise 426 431 [7, 3] (.exp 4 (.force 4 5 (.high)) (.raise 434 439 [3, 19] (.low)))) (.prime 157 [3, 5] (.raise 418 419 [] (.low)) (.prime 163 [3, 7] (.raise 372 373 [] (.exp 4 (.force 4 79 (.high)) (.raise 378 379 [] (.low)))) (.prime 167 [3] (.raise 347 347 [] (.prime 349 [] (.high) (.low))) (.prime 173 [13, 3] (.raise 330 331 [] (.low)) (.prime 179 [5, 3] (.raise 305 307 [5] (.exp 4 (.force 4 29 (.high)) (.raise 309 311 [3] (.low)))) (.prime 181 [] (.raise 291 293 [3] (.low)) (.prime 191 [3, 5, 11, 3] (.raise 283 283 [] (.exp 4 (.prime 293 [3, 7, 17, 3] (.high) (.low)) (.raise 286 293 [7, 17, 3] (.low)))) (.prime 193 [] (.raise 264 269 [5, 3] (.low)) (.prime 197 [3] (.raise 258 263 [7, 3] (.low)) (.prime 199 [] (.raise 252 257 [11, 3] (.low)) (.prime 211 [3, 7, 5, 3, 11] (.raise 250 251 [] (.low)) (.prime 223 [3, 5, 7, 3, 13] (.raise 233 233 [] (.prime 239 [5, 3] (.exp 5 (.low) (.high)) (.low))) (.low))))))))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked192 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨29,4,false⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 103 [] (.raise 117 127 [3, 7, 11, 3, 5] (.low)) (.prime 107 [3] (.raise 116 127 [3, 7, 11, 3, 5] (.low)) (.prime 109 [] (.raise 111 113 [3] (.low)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked193 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨31,4,false⟩] 89 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 97 [7, 3, 5] (.raise 105 107 [3] (.low)) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked194 : Closed 5 [⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨41,3,false⟩, ⟨47,4,false⟩, ⟨137,1,false⟩] 139 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 5 (.force 5 23 (.high)) (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked195 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,5,false⟩, ⟨41,3,false⟩] 53 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 59 [5, 3] (.raise 99 101 [3] (.exp 4 (.low) (.raise 102 103 [] (.exp 4 (.force 4 409 (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 107 [3] (.high) (.low))))))) (.prime 61 [] (.raise 85 89 [5, 3] (.low)) (.prime 67 [3, 5] (.raise 80 83 [3] (.low)) (.prime 71 [3] (.raise 73 73 [] (.exp 4 (.force 4 31 (.high)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.exp 5 (.force 5 37 (.high)) (.high)) (.low))))) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked196 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,5,false⟩, ⟨41,1,false⟩] 43 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨41,3,false⟩, ⟨47,4,false⟩, ⟨137,1,false⟩],139), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,5,false⟩, ⟨41,3,false⟩],53)]) ?_ (tree := (.exp 3 (.prime 47 [3] (.raise 170 173 [3] (.low)) (.prime 53 [7, 3] (.raise 127 127 [] (.exp 4 (.force 4 37 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 131 [3] (.high) (.low)))))) (.prime 59 [5, 3] (.raise 93 97 [3, 5] (.exp 4 (.low) (.exp 4 (.force 4 409 (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 101 [3] (.exp 5 (.low) (.high)) (.low)))))) (.prime 61 [] (.raise 81 83 [3] (.low)) (.prime 67 [3, 5] (.raise 76 79 [7] (.low)) (.prime 71 [3] (.low) (.low))))))) (.exp 3 (.force 3 1723 (.low)) (.prime 47 [3] (.raise 189 191 [3] (.low)) (.prime 53 [7, 3] (.raise 137 137 [] (.exp 4 (.force 4 37 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 139 [] (.assume 0) (.low)))))) (.assume 1)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked194
    · exact checked195
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked197 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,5,false⟩] 43 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 47 [3] (.exp 3 (.force 3 631 (.low)) (.prime 53 [7, 3] (.raise 118 127 [7, 11, 3, 5] (.low)) (.prime 59 [5, 3] (.raise 89 89 [] (.exp 4 (.exp 1 (.force 1 29 (.high)) (.prime 97 [7, 3, 5] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))) (.raise 92 97 [3, 5] (.low)))) (.prime 61 [] (.raise 78 79 [] (.low)) (.prime 67 [3, 5] (.raise 73 73 [] (.exp 4 (.force 4 31 (.high)) (.raise 74 79 [3, 7] (.low)))) (.low)))))) (.prime 53 [7, 3] (.exp 3 (.force 3 37 (.high)) (.prime 59 [5, 3] (.raise 75 79 [3, 7] (.low)) (.prime 61 [] (.raise 67 67 [] (.exp 4 (.force 4 3541 (.low)) (.prime 71 [3] (.high) (.low)))) (.prime 67 [3, 5] (.low) (.low))))) (.prime 59 [5, 3] (.low) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked198 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,4,false⟩] 37 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,5,false⟩, ⟨41,1,false⟩],43), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,5,false⟩],43)]) ?_ (tree := (.exp 2 (.force 2 30941 (.low)) (.prime 41 [3] (.exp 3 (.force 3 19 (.high)) (.exp 3 (.force 3 67 (.raise 90 97 [7, 3, 5] (.low))) (.prime 43 [] (.raise 501 503 [3] (.exp 4 (.low) (.raise 707 709 [7] (.exp 4 (.force 4 1723 (.low)) (.raise 714 719 [5, 3] (.low)))))) (.prime 47 [3] (.raise 388 389 [] (.exp 4 (.force 4 631 (.low)) (.raise 390 397 [17, 3, 5] (.low)))) (.prime 53 [7, 3] (.raise 218 223 [3, 13] (.low)) (.prime 59 [5, 3] (.raise 135 137 [3] (.exp 4 (.low) (.raise 142 149 [11, 5, 3] (.low)))) (.prime 61 [] (.raise 111 113 [3] (.low)) (.prime 67 [3, 5] (.raise 102 103 [] (.exp 4 (.force 4 31 (.high)) (.raise 105 107 [3] (.low)))) (.prime 71 [3] (.raise 90 97 [7, 3, 5] (.low)) (.prime 73 [] (.raise 84 89 [5, 3] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 80 83 [3] (.low)) (.low))))))))))))) (.prime 43 [] (.assume 0) (.assume 1))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked196
    · exact checked197
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked199 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,4,false⟩] 31 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨31,4,false⟩],89), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,4,false⟩],37)]) ?_ (tree := (.prime 37 [3, 5] (.raise 48 53 [7, 3] (.exp 3 (.force 3 331 (.raise 56 59 [3] (.low))) (.exp 2 (.force 2 30941 (.low)) (.prime 59 [5, 3] (.raise 498 499 [] (.exp 4 (.low) (.raise 603 607 [3, 5] (.low)))) (.prime 61 [] (.raise 277 277 [] (.exp 4 (.force 4 3541 (.low)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 281 [3] (.exp 5 (.force 5 139 (.high)) (.high)) (.low)))))) (.prime 67 [3, 5] (.raise 225 227 [3] (.exp 4 (.low) (.raise 239 239 [] (.exp 4 (.force 4 97 (.high)) (.raise 240 241 [] (.low)))))) (.prime 71 [3] (.raise 176 179 [3] (.low)) (.prime 73 [] (.raise 153 157 [3, 5] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 141 149 [3, 11, 5, 3] (.low)) (.prime 83 [3] (.raise 126 127 [] (.low)) (.prime 89 [5, 3] (.raise 117 127 [3, 7, 11, 3, 5] (.low)) (.assume 0))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked193
    · exact checked198
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked200 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,4,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨29,4,false⟩],101), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,4,false⟩],31)]) ?_ (tree := (.prime 31 [] (.raise 51 53 [3] (.exp 3 (.force 3 5 (.high)) (.raise 54 59 [5, 3] (.exp 3 (.force 3 67 (.raise 293 293 [] (.exp 4 (.force 4 31 (.high)) (.raise 294 307 [5, 3, 13, 7, 3, 5] (.low))))) (.exp 2 (.force 2 30941 (.low)) (.prime 61 [] (.raise 763 769 [7, 3, 13] (.low)) (.prime 67 [3, 5] (.raise 467 467 [] (.exp 4 (.force 4 31 (.high)) (.raise 533 541 [13, 5, 3, 7] (.low)))) (.prime 71 [3] (.raise 297 307 [3, 13, 7, 3, 5] (.low)) (.exp 3 (.four 3) (.prime 73 [] (.raise 237 239 [3] (.low)) (.exp 1 (.force 1 4733 (.low)) (.prime 79 [3, 7] (.raise 209 211 [11] (.exp 4 (.force 4 37 (.high)) (.raise 217 223 [7, 3, 13] (.low)))) (.prime 83 [3] (.raise 177 179 [3] (.low)) (.prime 89 [5, 3] (.raise 159 163 [3, 7] (.low)) (.prime 97 [7, 3, 5] (.raise 138 139 [] (.exp 4 (.force 4 5 (.high)) (.raise 141 149 [3, 11, 5, 3] (.low)))) (.prime 101 [3] (.raise 123 127 [3, 5] (.low)) (.assume 0))))))))))))))))) (.assume 1))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked192
    · exact checked199
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked201 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,3,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨23,4,false⟩, ⟨139,2,false⟩],149), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨13,5,false⟩, ⟨23,4,false⟩],149), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,4,false⟩],29)]) ?_ (tree := (.exp 2 (.four 2) (.prime 23 [3] (.high) (.prime 29 [5, 3] (.raise 110 113 [3] (.exp 3 (.force 3 79 (.high)) (.exp 2 (.force 2 30941 (.low)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 127 [5, 3, 7, 11, 3, 5] (.raise 4410 4421 [11, 3, 5, 7, 3] (.exp 4 (.force 4 19 (.high)) (.raise 6706 6709 [19] (.exp 4 (.force 4 991 (.high)) (.raise 6737 6737 [] (.exp 2 (.force 2 61 (.high)) (.raise 6746 6761 [3, 17, 43, 3, 5, 29, 3] (.low)))))))) (.prime 131 [3] (.raise 883 883 [] (.exp 4 (.force 4 5419 (.low)) (.exp 2 (.force 2 61 (.high)) (.exp 3 (.force 3 292561 (.low)) (.raise 884 887 [3] (.low)))))) (.prime 137 [7, 3] (.raise 727 727 [] (.exp 4 (.force 4 17293 (.low)) (.raise 728 733 [3, 17] (.low)))) (.prime 139 [] (.raise 567 569 [3] (.exp 4 (.low) (.raise 584 587 [3] (.low)))) (.prime 149 [3, 11, 5, 3] (.assume 0) (.assume 1))))))))))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked190
    · exact checked191
    · exact checked200
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked202 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,true⟩],17), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨13,2,true⟩, ⟨61,3,false⟩, ⟨41,3,false⟩],79), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,3,false⟩],19)]) ?_ (tree := (.exp 2 (.assume 0) (.raise 19 19 [] (.exp 2 (.force 2 61 (.raise 27 29 [3] (.exp 3 (.force 3 31 (.raise 203 211 [7, 5, 3, 11] (.low))) (.exp 3 (.force 3 97 (.raise 37 37 [] (.exp 4 (.prime 41 [3] (.exp 5 (.force 5 19 (.high)) (.high)) (.low)) (.prime 41 [3] (.exp 5 (.force 5 19 (.high)) (.high)) (.low))))) (.prime 31 [] (.raise 284 293 [3, 7, 17, 3] (.exp 4 (.force 4 5 (.high)) (.raise 423 431 [3, 5, 7, 3] (.low)))) (.prime 37 [3, 5] (.raise 215 223 [5, 7, 3, 13] (.low)) (.prime 41 [3] (.raise 93 97 [3, 5] (.exp 4 (.force 4 19 (.high)) (.raise 100 101 [] (.low)))) (.prime 43 [] (.raise 75 79 [3, 7] (.exp 4 (.low) (.exp 4 (.force 4 1723 (.low)) (.exp 1 (.force 1 29 (.high)) (.assume 1))))) (.prime 47 [3] (.raise 72 73 [] (.low)) (.prime 53 [7, 3] (.raise 63 67 [3, 5] (.low)) (.low))))))))))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked188
    · exact checked189
    · exact checked201
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked203 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨19,4,false⟩, ⟨61,2,false⟩] 167 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 173 173 [] (.exp 4 (.force 4 13 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 179 [5, 3] (.exp 5 (.force 5 29 (.high)) (.high)) (.low))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked204 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨19,4,false⟩] 67 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 71 [3] (.raise 137 137 [] (.exp 4 (.force 4 31 (.high)) (.raise 138 139 [] (.low)))) (.prime 73 [] (.raise 123 127 [3, 5] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 115 127 [5, 3, 7, 11, 3, 5] (.low)) (.prime 83 [3] (.raise 104 107 [3] (.low)) (.prime 89 [5, 3] (.raise 98 101 [3] (.low)) (.prime 97 [7, 3, 5] (.low) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked205 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨19,2,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨19,4,false⟩, ⟨61,2,false⟩],167), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨19,4,false⟩],67)]) ?_ (tree := (.raise 45 47 [3] (.exp 3 (.force 3 127 (.raise 69 71 [3] (.low))) (.prime 53 [7, 3] (.raise 1232 1237 [3, 5] (.exp 4 (.force 4 37 (.high)) (.raise 1247 1249 [29] (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.raise 1250 1259 [3, 7, 5, 3] (.low))))))) (.prime 59 [5, 3] (.raise 277 277 [] (.exp 4 (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 3 (.force 3 151 (.high)) (.prime 281 [3] (.exp 5 (.force 5 139 (.high)) (.high)) (.low))))) (.raise 306 307 [] (.exp 4 (.force 4 409 (.low)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 3 (.force 3 151 (.high)) (.prime 311 [3] (.high) (.low))))))))) (.prime 61 [] (.raise 192 193 [] (.low)) (.prime 67 [3, 5] (.raise 165 167 [3] (.exp 4 (.force 4 31 (.high)) (.assume 0))) (.assume 1)))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked203
    · exact checked204
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked206 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨29,3,false⟩, ⟨37,2,false⟩] 71 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 72 73 [] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked207 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨29,3,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 43 [] (.raise 58 59 [] (.exp 4 (.low) (.raise 60 61 [] (.low)))) (.prime 47 [3] (.raise 56 59 [3] (.low)) (.prime 53 [7, 3] (.low) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked208 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [3, 5] (.exp 3 (.force 3 331 (.low)) (.prime 41 [3] (.raise 59 59 [] (.exp 4 (.force 4 19 (.high)) (.raise 62 67 [3, 5] (.low)))) (.prime 43 [] (.raise 51 53 [3] (.exp 4 (.low) (.exp 4 (.force 4 1723 (.low)) (.prime 59 [5, 3] (.exp 5 (.low) (.high)) (.low))))) (.prime 47 [3] (.raise 50 53 [3] (.low)) (.low))))) (.prime 41 [3] (.low) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked209 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩, ⟨61,2,false⟩] 431 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 13 (.high)) (.raise 432 433 [] (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 88741 (.low)) (.exp 3 (.force 3 151 (.high)) (.prime 439 [3, 19] (.exp 5 (.force 5 31 (.high)) (.high)) (.low))))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked210 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩, ⟨97,1,false⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 116 127 [3, 7, 11, 3, 5] (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked211 : Closed 5 [⟨3,12,false⟩, ⟨7,8,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩] 101 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 103 [] (.raise 111 113 [3] (.low)) (.prime 107 [3] (.raise 110 113 [3] (.low)) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked212 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩] 67 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩, ⟨97,1,false⟩],101), ([⟨3,12,false⟩, ⟨7,8,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩],101)]) ?_ (tree := (.prime 71 [3] (.raise 263 263 [] (.exp 4 (.force 4 31 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 88741 (.low)) (.exp 3 (.force 3 151 (.high)) (.prime 269 [5, 3] (.high) (.low)))))))) (.prime 73 [] (.raise 215 223 [5, 7, 3, 13] (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 79 [3, 7] (.raise 191 191 [] (.exp 4 (.force 4 37 (.high)) (.raise 198 199 [] (.low)))) (.prime 83 [3] (.raise 164 167 [3] (.low)) (.prime 89 [5, 3] (.raise 149 149 [] (.exp 4 (.force 4 367 (.low)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 88741 (.low)) (.prime 151 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))))) (.prime 97 [7, 3, 5] (.raise 130 131 [] (.exp 4 (.force 4 5 (.high)) (.raise 133 137 [7, 3] (.low)))) (.prime 101 [3] (.assume 0) (.assume 1)))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked210
    · exact checked211
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked213 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨23,4,false⟩, ⟨53,1,false⟩] 59 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 102 103 [] (.exp 4 (.low) (.raise 106 107 [] (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked214 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨23,4,false⟩] 59 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 61 [] (.raise 88 89 [] (.low)) (.prime 67 [3, 5] (.raise 82 83 [] (.exp 4 (.force 4 31 (.high)) (.raise 84 89 [5, 3] (.low)))) (.prime 71 [3] (.raise 74 79 [3, 7] (.low)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked215 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨29,4,false⟩, ⟨31,4,false⟩] 199 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 1 (.force 1 4733 (.low)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 88741 (.low)) (.prime 211 [3, 7, 5, 3, 11] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked216 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨29,3,false⟩] 37 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 41 [3] (.raise 90 97 [7, 3, 5] (.low)) (.prime 43 [] (.raise 73 73 [] (.exp 4 (.exp 3 (.four 3) (.exp 1 (.force 1 4733 (.low)) (.prime 79 [3, 7] (.exp 5 (.force 5 37 (.high)) (.high)) (.low)))) (.raise 76 79 [7] (.low)))) (.prime 47 [3] (.raise 70 71 [] (.low)) (.prime 53 [7, 3] (.raise 61 61 [] (.exp 4 (.force 4 37 (.high)) (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)))) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked217 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩] 29 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨29,4,false⟩, ⟨31,4,false⟩],199), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨29,3,false⟩],37)]) ?_ (tree := (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 37 [3, 5] (.raise 198 199 [] (.exp 4 (.force 4 331 (.low)) (.exp 3 (.four 3) (.assume 0)))) (.assume 1)))) (.prime 37 [3, 5] (.exp 3 (.force 3 331 (.low)) (.prime 41 [3] (.raise 74 79 [3, 7] (.exp 4 (.force 4 19 (.high)) (.exp 4 (.force 4 67 (.high)) (.exp 1 (.force 1 29 (.high)) (.prime 83 [3] (.high) (.low)))))) (.prime 43 [] (.raise 62 67 [3, 5] (.low)) (.prime 47 [3] (.raise 60 61 [] (.low)) (.prime 53 [7, 3] (.raise 54 59 [5, 3] (.low)) (.low)))))) (.prime 41 [3] (.exp 3 (.force 3 19 (.high)) (.exp 3 (.force 3 67 (.low)) (.prime 43 [] (.raise 47 47 [] (.exp 4 (.prime 53 [7, 3] (.high) (.low)) (.raise 48 53 [7, 3] (.low)))) (.prime 47 [3] (.low) (.low))))) (.low))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked215
    · exact checked216
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked218 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨23,4,false⟩, ⟨53,1,false⟩],59), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨23,4,false⟩],59), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩],29)]) ?_ (tree := (.prime 29 [5, 3] (.raise 35 37 [5] (.exp 3 (.force 3 79 (.raise 63 67 [3, 5] (.low))) (.prime 41 [3] (.raise 559 563 [13, 3] (.exp 4 (.force 4 19 (.high)) (.raise 927 929 [3] (.exp 4 (.force 4 67 (.high)) (.raise 944 947 [3] (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 88741 (.low)) (.exp 4 (.four 4) (.exp 3 (.force 3 292561 (.low)) (.prime 953 [13, 3] (.high) (.low)))))))))))) (.prime 43 [] (.raise 229 229 [] (.exp 4 (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.exp 2 (.force 2 88741 (.low)) (.prime 233 [3] (.exp 5 (.force 5 5 (.high)) (.high)) (.low))))) (.raise 265 269 [5, 3] (.low)))) (.prime 47 [3] (.raise 202 211 [7, 5, 3, 11] (.low)) (.prime 53 [7, 3] (.raise 144 149 [5, 3] (.low)) (.prime 59 [5, 3] (.assume 0) (.assume 1)))))))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked213
    · exact checked214
    · exact checked217
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked219 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,2,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩, ⟨61,2,false⟩],431), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩, ⟨19,4,false⟩],67), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,4,false⟩],23)]) ?_ (tree := (.exp 2 (.force 2 307 (.prime 23 [3] (.raise 63 67 [3, 5] (.low)) (.prime 29 [5, 3] (.raise 39 41 [3] (.low)) (.low)))) (.exp 2 (.four 2) (.prime 23 [3] (.raise 53 53 [] (.exp 3 (.force 3 127 (.raise 90 97 [7, 3, 5] (.low))) (.prime 59 [5, 3] (.raise 6650 6653 [3] (.exp 4 (.exp 1 (.force 1 29 (.high)) (.raise 6703 6703 [] (.exp 0 (.force 0 797161 (.low)) (.raise 6729 6733 [3, 53] (.exp 2 (.force 2 88741 (.low)) (.raise 6759 6761 [3] (.exp 3 (.force 3 151 (.high)) (.raise 6777 6779 [3] (.exp 0 (.force 0 11 (.high)) (.raise 6780 6781 [] (.exp 2 (.force 2 13 (.high)) (.raise 6782 6791 [3, 5, 11, 3] (.low))))))))))))) (.high))) (.prime 61 [] (.raise 570 571 [] (.exp 4 (.force 4 3541 (.low)) (.raise 572 577 [3, 5] (.low)))) (.prime 67 [3, 5] (.raise 387 389 [3] (.exp 4 (.force 4 31 (.high)) (.raise 431 431 [] (.assume 0)))) (.assume 1)))))) (.assume 2))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked209
    · exact checked212
    · exact checked218
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked220 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨19,2,false⟩],23), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨29,3,false⟩, ⟨37,2,false⟩],71), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩, ⟨29,3,false⟩],41), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,true⟩],31), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,2,false⟩],19)]) ?_ (tree := (.exp 2 (.prime 23 [3] (.assume 0) (.prime 29 [5, 3] (.raise 31 31 [] (.exp 3 (.force 3 79 (.raise 52 53 [] (.low))) (.prime 37 [3, 5] (.high) (.prime 41 [3] (.raise 190 191 [] (.exp 4 (.force 4 19 (.high)) (.raise 220 223 [13] (.low)))) (.prime 43 [] (.raise 128 131 [3] (.exp 4 (.low) (.raise 138 139 [] (.low)))) (.prime 47 [3] (.raise 119 127 [7, 11, 3, 5] (.low)) (.prime 53 [7, 3] (.raise 96 97 [] (.low)) (.prime 59 [5, 3] (.raise 76 79 [7] (.low)) (.prime 61 [] (.raise 67 67 [] (.exp 4 (.force 4 3541 (.low)) (.prime 71 [3] (.high) (.low)))) (.prime 67 [3, 5] (.low) (.low))))))))))) (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 37 [3, 5] (.raise 117 127 [3, 7, 11, 3, 5] (.low)) (.prime 41 [3] (.raise 68 71 [3] (.exp 4 (.force 4 19 (.high)) (.assume 1))) (.assume 2))))) (.assume 3)))) (.assume 4))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked205
    · exact checked206
    · exact checked207
    · exact checked208
    · exact checked219
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked221 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨23,4,false⟩, ⟨29,1,true⟩] 907 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 5 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked222 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨23,4,false⟩] 31 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 37 [3, 5] (.raise 443 443 [] (.exp 4 (.force 4 331 (.high)) (.raise 449 449 [] (.exp 1 (.force 1 29 (.high)) (.raise 450 457 [11, 3, 5] (.low)))))) (.prime 41 [3] (.raise 120 127 [11, 3, 5] (.exp 4 (.low) (.raise 131 131 [] (.exp 4 (.force 4 67 (.high)) (.exp 1 (.force 1 29 (.high)) (.exp 0 (.force 0 797161 (.low)) (.prime 137 [7, 3] (.high) (.low)))))))) (.prime 43 [] (.raise 92 97 [3, 5] (.exp 4 (.low) (.exp 4 (.force 4 1723 (.low)) (.exp 1 (.force 1 29 (.high)) (.prime 101 [3] (.exp 5 (.low) (.high)) (.low)))))) (.prime 47 [3] (.raise 87 89 [3] (.low)) (.prime 53 [7, 3] (.raise 74 79 [3, 7] (.low)) (.prime 59 [5, 3] (.raise 61 61 [] (.exp 4 (.prime 67 [3, 5] (.exp 5 (.force 5 31 (.high)) (.high)) (.low)) (.raise 63 67 [3, 5] (.low)))) (.low)))))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked223 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨19,2,false⟩] 23 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨23,4,false⟩, ⟨29,1,true⟩],907), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨19,4,false⟩, ⟨23,4,false⟩],31)]) ?_ (tree := (.exp 2 (.force 2 127 (.prime 29 [5, 3] (.raise 37 37 [] (.exp 4 (.force 4 79 (.low)) (.prime 41 [3] (.exp 5 (.low) (.high)) (.low)))) (.low))) (.prime 29 [5, 3] (.exp 3 (.force 3 79 (.raise 45 47 [3] (.low))) (.prime 31 [] (.raise 898 907 [29, 17, 3, 5] (.exp 4 (.assume 0) (.high))) (.assume 1))) (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 37 [3, 5] (.raise 86 89 [3] (.low)) (.prime 41 [3] (.raise 56 59 [3] (.exp 4 (.low) (.exp 4 (.force 4 67 (.low)) (.prime 61 [] (.high) (.low))))) (.prime 43 [] (.raise 49 53 [7, 3] (.low)) (.prime 47 [3] (.raise 48 53 [7, 3] (.low)) (.low))))))) (.prime 37 [3, 5] (.exp 3 (.force 3 331 (.low)) (.prime 41 [3] (.raise 50 53 [3] (.low)) (.prime 43 [] (.raise 44 47 [3] (.low)) (.low)))) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact checked221
    · exact checked222
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked224 : Closed 5 [⟨3,12,false⟩, ⟨7,6,false⟩, ⟨23,4,false⟩, ⟨29,3,false⟩, ⟨31,2,false⟩] 47 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 331 (.low)) (.prime 53 [7, 3] (.high) (.low)))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked225 : Closed 5 [⟨3,10,false⟩, ⟨7,6,false⟩] 13 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨13,1,false⟩],17), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨17,1,false⟩],19), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨19,2,false⟩],23), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨23,4,false⟩, ⟨29,3,false⟩, ⟨31,2,false⟩],47)]) ?_ (tree := (.exp 0 (.force 0 23 (.force 0 3851 (.exp 2 (.force 2 79 (.prime 17 [3] (.exp 5 (.low) (.high)) (.low))) (.prime 17 [3] (.raise 68 71 [3] (.exp 4 (.low) (.raise 108 109 [] (.exp 4 (.force 4 61 (.high)) (.raise 113 113 [] (.exp 4 (.four 4) (.raise 114 127 [5, 3, 7, 11, 3, 5] (.low)))))))) (.prime 19 [] (.raise 32 37 [3, 5] (.low)) (.prime 23 [3] (.raise 29 29 [] (.exp 4 (.force 4 127 (.low)) (.prime 31 [] (.exp 5 (.force 5 5 (.high)) (.high)) (.low)))) (.low))))))) (.prime 17 [3] (.assume 0) (.prime 19 [] (.assume 1) (.prime 23 [3] (.assume 2) (.prime 29 [5, 3] (.exp 2 (.force 2 79 (.low)) (.prime 31 [] (.exp 3 (.force 3 5 (.high)) (.exp 3 (.force 3 13 (.high)) (.prime 37 [3, 5] (.raise 47 47 [] (.assume 3)) (.low)))) (.prime 37 [3, 5] (.low) (.low)))) (.low))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked202
    · exact checked220
    · exact checked223
    · exact checked224
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked226 : Closed 5 [⟨3,10,false⟩, ⟨7,6,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,16,false⟩, ⟨7,10,false⟩, ⟨11,8,false⟩, ⟨29,5,false⟩, ⟨337,2,false⟩],6323), ([⟨3,14,false⟩, ⟨7,8,false⟩, ⟨11,6,false⟩, ⟨29,4,false⟩],347), ([⟨3,12,false⟩, ⟨7,6,false⟩, ⟨11,6,false⟩],31), ([⟨3,10,false⟩, ⟨7,6,false⟩],13)]) ?_ (tree := (.prime 13 [] (.raise 26 29 [3] (.exp 2 (.force 2 19 (.high)) (.exp 0 (.force 0 23 (.high)) (.exp 2 (.force 2 5 (.high)) (.prime 31 [] (.raise 231 233 [3] (.exp 3 (.force 3 5 (.high)) (.raise 315 317 [3] (.exp 3 (.force 3 13 (.high)) (.raise 319 331 [11, 3, 17, 5, 3, 7] (.exp 3 (.four 3) (.exp 1 (.force 1 4733 (.raise 342 347 [7, 3] (.low))) (.exp 0 (.force 0 797161 (.low)) (.prime 337 [3, 5] (.raise 9579 9587 [3, 11, 7, 3] (.exp 0 (.force 0 13 (.high)) (.exp 2 (.force 2 43 (.high)) (.raise 9589 9601 [43, 3, 53, 5, 3, 29] (.low))))) (.prime 347 [3, 11, 7, 3] (.raise 5984 5987 [3] (.exp 4 (.force 4 13 (.high)) (.raise 6315 6317 [3] (.exp 0 (.force 0 13 (.high)) (.raise 6318 6323 [71, 3] (.exp 2 (.force 2 43 (.high)) (.exp 3 (.force 3 732541 (.low)) (.exp 1 (.force 1 19 (.high)) (.assume 0))))))))) (.assume 1))))))))))) (.assume 2)))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked127
    · exact checked135
    · exact checked162
    · exact checked225
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked227 : Closed 5 [⟨3,10,false⟩, ⟨7,4,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩, ⟨11,6,false⟩, ⟨47,2,false⟩],61), ([⟨3,10,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩],13), ([⟨3,10,false⟩, ⟨7,6,false⟩],11)]) ?_ (tree := (.exp 1 (.force 1 2801 (.prime 13 [] (.raise 26 29 [3] (.exp 3 (.force 3 19 (.high)) (.exp 0 (.force 0 23 (.high)) (.exp 3 (.force 3 5 (.high)) (.prime 31 [] (.raise 249 251 [3] (.exp 4 (.force 4 5 (.high)) (.raise 348 349 [] (.exp 4 (.force 4 13 (.high)) (.raise 353 353 [] (.exp 4 (.four 4) (.exp 0 (.force 0 797161 (.low)) (.prime 359 [5, 3] (.exp 5 (.force 5 59 (.high)) (.high)) (.low))))))))) (.prime 37 [3, 5] (.raise 193 193 [] (.exp 4 (.force 4 331 (.low)) (.raise 195 197 [3] (.low)))) (.prime 41 [3] (.raise 89 89 [] (.exp 4 (.force 4 19 (.high)) (.raise 95 97 [5] (.low)))) (.prime 43 [] (.raise 72 73 [] (.exp 4 (.low) (.raise 75 79 [3, 7] (.low)))) (.prime 47 [3] (.raise 69 71 [3] (.low)) (.prime 53 [7, 3] (.raise 61 61 [] (.assume 0)) (.low))))))))))) (.assume 1))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked122
    · exact checked126
    · exact checked226
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked228 : Closed 5 [⟨3,10,false⟩, ⟨7,2,false⟩] 11 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨13,1,false⟩],17), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,1,false⟩],41), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨19,4,false⟩, ⟨37,1,true⟩],607), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨19,4,false⟩, ⟨37,2,false⟩],1069), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨19,4,false⟩],41), ([⟨3,12,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩],23), ([⟨3,10,false⟩, ⟨7,4,false⟩],11)]) ?_ (tree := (.exp 1 (.force 1 19 (.raise 12 13 [] (.exp 2 (.force 2 127 (.exp 0 (.force 0 23 (.force 0 3851 (.low))) (.prime 17 [3] (.raise 1932 1933 [] (.exp 4 (.exp 0 (.force 0 797161 (.low)) (.raise 1934 1949 [3, 13, 7, 3, 29, 5, 3] (.low))) (.high))) (.prime 19 [] (.raise 57 59 [3] (.exp 4 (.low) (.raise 70 71 [] (.exp 4 (.force 4 307 (.low)) (.exp 4 (.four 4) (.prime 73 [] (.high) (.low))))))) (.prime 23 [3] (.raise 48 53 [7, 3] (.low)) (.prime 29 [5, 3] (.raise 33 37 [3, 5] (.low)) (.low))))))) (.exp 0 (.force 0 23 (.force 0 3851 (.raise 26 29 [3] (.low)))) (.prime 17 [3] (.assume 0) (.prime 19 [] (.raise 40 41 [] (.assume 1)) (.prime 23 [3] (.raise 35 37 [5] (.exp 3 (.force 3 127 (.raise 49 53 [7, 3] (.low))) (.prime 41 [3] (.raise 606 607 [] (.exp 4 (.assume 2) (.raise 1065 1069 [3, 11] (.assume 3)))) (.assume 4)))) (.assume 5)))))))) (.assume 6))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked109
    · exact checked115
    · exact checked116
    · exact checked117
    · exact checked118
    · exact checked121
    · exact checked227
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked229 : Closed 5 [⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,5,false⟩, ⟨17,4,false⟩, ⟨37,1,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.exp 4 (.force 4 19 (.high)) (.exp 4 (.force 4 7 (.high)) (.prime 43 [] (.exp 5 (.force 5 7 (.high)) (.high)) (.low))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked230 : Closed 5 [⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨17,1,false⟩] 19 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,5,false⟩, ⟨17,4,false⟩, ⟨37,1,false⟩],41)]) ?_ (tree := (.exp 3 (.prime 23 [3] (.raise 798 809 [17, 3, 11, 5, 3] (.exp 4 (.force 4 127 (.high)) (.raise 903 907 [3, 5] (.low)))) (.prime 29 [5, 3] (.raise 93 97 [3, 5] (.low)) (.prime 31 [] (.raise 47 47 [] (.exp 4 (.force 4 5 (.high)) (.raise 50 53 [3] (.low)))) (.prime 37 [3, 5] (.raise 45 47 [3] (.low)) (.low))))) (.exp 3 (.force 3 307 (.raise 21 23 [3] (.low))) (.exp 3 (.four 3) (.prime 23 [3] (.high) (.prime 29 [5, 3] (.raise 136 137 [] (.exp 4 (.force 4 7 (.high)) (.raise 138 139 [] (.low)))) (.prime 31 [] (.raise 56 59 [3] (.exp 4 (.force 4 5 (.high)) (.raise 60 61 [] (.low)))) (.prime 37 [3, 5] (.raise 53 53 [] (.exp 4 (.force 4 331 (.low)) (.exp 2 (.force 2 30941 (.low)) (.prime 59 [5, 3] (.exp 5 (.low) (.high)) (.low))))) (.exp 2 (.force 2 30941 (.low)) (.prime 41 [3] (.assume 0) (.low))))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact checked229
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked231 : Closed 5 [⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨19,4,false⟩, ⟨29,1,true⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.force 4 5 (.high))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked232 : Closed 5 [⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨19,4,false⟩, ⟨29,2,false⟩] 41 := by
  refine check_sound (hyp := []) ?_ (tree := (.raise 43 43 [] (.exp 4 (.force 4 67 (.low)) (.exp 2 (.force 2 30941 (.low)) (.prime 47 [3] (.high) (.low)))))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked233 : Closed 5 [⟨3,12,false⟩, ⟨11,4,false⟩, ⟨13,1,false⟩] 17 := by
  refine check_sound (hyp := [([⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨17,1,false⟩],19), ([⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨19,4,false⟩, ⟨29,1,true⟩],41), ([⟨3,12,false⟩, ⟨11,6,false⟩, ⟨13,4,false⟩, ⟨19,4,false⟩, ⟨29,2,false⟩],41)]) ?_ (tree := (.exp 2 (.force 2 7 (.high)) (.exp 2 (.force 2 61 (.exp 3 (.force 3 31 (.low)) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.raise 26 29 [3] (.low)) (.prime 23 [3] (.raise 24 29 [5, 3] (.low)) (.low)))))) (.exp 2 (.four 2) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.assume 0) (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.raise 72 73 [] (.low)) (.prime 31 [] (.raise 41 41 [] (.exp 4 (.assume 1) (.assume 2))) (.prime 37 [3, 5] (.raise 39 41 [3] (.low)) (.low))))) (.prime 29 [5, 3] (.exp 3 (.force 3 7 (.high)) (.prime 31 [] (.exp 4 (.force 4 5 (.high)) (.exp 4 (.force 4 67 (.low)) (.prime 37 [3, 5] (.exp 5 (.force 5 331 (.high)) (.exp 2 (.force 2 30941 (.high)) (.high))) (.low)))) (.low))) (.low))))))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked230
    · exact checked231
    · exact checked232
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked234 : Closed 5 [⟨3,12,false⟩, ⟨11,6,false⟩, ⟨17,4,false⟩] 19 := by
  refine check_sound (hyp := []) ?_ (tree := (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.raise 30 31 [] (.low)) (.low))) (.low))) ?_
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked235 : Closed 5 [⟨3,10,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,10,false⟩, ⟨7,2,false⟩],11), ([⟨3,12,false⟩, ⟨11,4,false⟩, ⟨13,1,false⟩],17), ([⟨3,12,false⟩, ⟨11,6,false⟩, ⟨17,4,false⟩],19)]) ?_ (tree := (.prime 11 [3] (.assume 0) (.prime 13 [] (.exp 1 (.force 1 7 (.high)) (.exp 0 (.force 0 23 (.force 0 3851 (.exp 2 (.force 2 7 (.high)) (.prime 17 [3] (.low) (.low))))) (.prime 17 [3] (.assume 1) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.exp 2 (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.low) (.low))) (.low)) (.exp 2 (.force 2 307 (.low)) (.exp 2 (.four 2) (.assume 2)))) (.low)))))) (.exp 0 (.force 0 23 (.force 0 3851 (.low))) (.prime 17 [3] (.exp 1 (.force 1 7 (.high)) (.exp 1 (.force 1 61 (.low)) (.exp 1 (.four 1) (.prime 19 [] (.exp 2 (.low) (.exp 2 (.force 2 307 (.low)) (.exp 2 (.four 2) (.prime 23 [3] (.low) (.low))))) (.low))))) (.low)))))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked228
    · exact checked233
    · exact checked234
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked236 : Closed 5 [⟨3,8,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,8,true⟩, ⟨13,1,true⟩, ⟨757,1,false⟩, ⟨7,6,false⟩, ⟨29,3,false⟩],43), ([⟨3,8,true⟩, ⟨13,2,false⟩, ⟨757,1,false⟩],7), ([⟨3,10,false⟩],7)]) ?_ (tree := (.exp 0 (.force 0 13 (.force 0 757 (.exp 1 (.force 1 7 (.raise 16 17 [] (.exp 3 (.force 3 19 (.raise 140 149 [3, 11, 5, 3] (.low))) (.exp 3 (.force 3 2801 (.prime 19 [] (.exp 5 (.low) (.high)) (.low))) (.prime 19 [] (.raise 1003 1009 [17, 3, 19] (.exp 4 (.low) (.high))) (.prime 23 [3] (.raise 236 239 [3] (.exp 4 (.force 4 127 (.high)) (.raise 245 251 [5, 13, 3] (.low)))) (.prime 29 [5, 3] (.raise 73 73 [] (.exp 4 (.force 4 79 (.low)) (.exp 2 (.force 2 379 (.low)) (.exp 3 (.force 3 29 (.high)) (.prime 79 [3, 7] (.exp 5 (.force 5 37 (.high)) (.high)) (.low)))))) (.prime 31 [] (.raise 41 41 [] (.exp 4 (.force 4 5 (.high)) (.raise 43 43 [] (.exp 4 (.force 4 67 (.low)) (.assume 0))))) (.prime 37 [3, 5] (.raise 39 41 [3] (.low)) (.low)))))))))) (.assume 1)))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked89
    · exact checked92
    · exact checked235
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked237 : Closed 5 [⟨3,6,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,2,true⟩, ⟨19,4,false⟩, ⟨17,1,false⟩],19), ([⟨3,6,true⟩, ⟨1093,1,false⟩, ⟨7,4,false⟩],11), ([⟨3,8,false⟩],7)]) ?_ (tree := (.exp 0 (.force 0 1093 (.prime 11 [3] (.exp 2 (.force 2 19 (.raise 12 13 [] (.exp 3 (.force 3 127 (.prime 17 [3] (.exp 5 (.low) (.high)) (.low))) (.prime 17 [3] (.raise 128 131 [3] (.exp 4 (.low) (.raise 427 431 [7, 3] (.exp 4 (.force 4 61 (.high)) (.raise 521 521 [] (.exp 4 (.four 4) (.raise 530 541 [3, 13, 5, 3, 7] (.low)))))))) (.prime 19 [] (.assume 0) (.prime 23 [3] (.raise 36 37 [] (.low)) (.prime 29 [5, 3] (.low) (.low)))))))) (.assume 1)) (.prime 13 [] (.exp 2 (.force 2 7 (.high)) (.prime 17 [3] (.exp 3 (.force 3 7 (.high)) (.exp 3 (.force 3 61 (.low)) (.exp 3 (.four 3) (.exp 2 (.force 2 5 (.high)) (.prime 19 [] (.exp 4 (.low) (.exp 4 (.force 4 307 (.low)) (.raise 20 23 [3] (.low)))) (.low)))))) (.low))) (.low)))) (.assume 2))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact checked83
    · exact checked88
    · exact checked236
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked238 : Closed 5 [⟨3,4,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,4,true⟩, ⟨11,4,false⟩, ⟨7,2,false⟩],23), ([⟨3,4,true⟩, ⟨11,4,false⟩, ⟨11,2,false⟩],13), ([⟨3,4,true⟩, ⟨11,4,false⟩, ⟨13,3,false⟩],17), ([⟨3,6,false⟩],7)]) ?_ (tree := (.exp 0 (.force 0 11 (.exp 1 (.force 1 7 (.force 1 19 (.high))) (.prime 11 [3] (.raise 22 23 [] (.assume 0)) (.prime 13 [] (.assume 1) (.prime 17 [3] (.exp 2 (.force 2 7 (.high)) (.exp 2 (.force 2 61 (.exp 3 (.force 3 31 (.low)) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.raise 23 23 [] (.exp 4 (.prime 29 [5, 3] (.high) (.low)) (.raise 25 29 [5, 3] (.low)))) (.prime 23 [3] (.low) (.low)))))) (.assume 2))) (.exp 1 (.force 1 5 (.high)) (.prime 19 [] (.exp 2 (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.low) (.low))) (.low)) (.exp 2 (.force 2 307 (.low)) (.exp 2 (.four 2) (.prime 23 [3] (.exp 3 (.force 3 127 (.low)) (.prime 29 [5, 3] (.low) (.low))) (.low))))) (.low)))))))) (.assume 3))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact checked74
    · exact checked79
    · exact checked82
    · exact checked237
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked : Closed 5 [⟨3,2,false⟩] 7 := by
  refine check_sound (hyp := [([⟨3,2,true⟩, ⟨13,1,true⟩],7), ([⟨3,2,true⟩, ⟨13,2,true⟩, ⟨61,2,false⟩, ⟨7,4,true⟩, ⟨2801,1,false⟩],13), ([⟨3,2,true⟩, ⟨13,2,true⟩, ⟨61,2,false⟩, ⟨7,6,false⟩],13), ([⟨3,2,true⟩, ⟨13,3,false⟩],7), ([⟨3,4,false⟩],7)]) ?_ (tree := (.exp 0 (.force 0 13 (.exp 1 (.assume 0) (.exp 1 (.force 1 61 (.exp 2 (.force 2 31 (.exp 3 (.force 3 331 (.low)) (.prime 11 [3] (.raise 22 23 [] (.exp 4 (.force 4 19 (.high)) (.exp 4 (.force 4 2801 (.low)) (.prime 29 [5, 3] (.high) (.low))))) (.low)))) (.prime 11 [3] (.raise 13 13 [] (.exp 3 (.force 3 19 (.raise 41 41 [] (.exp 4 (.force 4 127 (.low)) (.raise 42 43 [] (.low))))) (.exp 3 (.force 3 2801 (.assume 1)) (.assume 2)))) (.prime 13 [] (.exp 3 (.force 3 7 (.high)) (.prime 17 [3] (.exp 4 (.force 4 7 (.high)) (.raise 18 19 [] (.exp 4 (.low) (.exp 4 (.four 4) (.exp 3 (.force 3 5 (.high)) (.prime 23 [3] (.exp 5 (.force 5 127 (.high)) (.high)) (.low))))))) (.low))) (.low))))) (.assume 3)))) (.assume 4))) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact checked27
    · exact checked28
    · exact checked29
    · exact checked47
    · exact checked238
  · decide +kernel

theorem no_perfect {n : ℕ} (odd : Odd n) (nine : 9 ∣ n) (noFive : ¬ 5 ∣ n)
    (card : n.primeFactors.card = 6) (perf : Nat.Perfect n) : False := by
  have three : 3 ∣ n := (by decide +kernel : 3 ∣ 9).trans nine
  have member : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, three, perf.2.ne'⟩
  have exp : 2 ≤ n.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three perf.2.ne').mp
      (show 3 ^ 2 ∣ n from nine)
  apply upper_model (skip := 5) (lo := 7) (rs := [⟨3,2,false⟩]) perf odd card
  · simp
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact member
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨by decide +kernel, exp, by simp, even_prime_exp perf odd⟩
  · intro p hp _ eq
    exact noFive (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  · intro p hp fresh
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have ne2 : p ≠ 2 := fun eq =>
      (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ pd))
    have ne5 : p ≠ 5 := fun eq => noFive (eq ▸ pd)
    have ne3 : p ≠ 3 := by simpa [Row.prime] using fresh
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two ne2)
    have hmin := pp.two_le
    omega
  · exact checked

end OMA.P_mo_516513_R2_H1_R3_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1.H2 := by
  intro n odd nine noFive card perf
  exact OMA.P_mo_516513_R2_H1_R3_H1_R1_H4_R1_H2.no_perfect odd nine noFive card perf
