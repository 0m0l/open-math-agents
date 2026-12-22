import OMAReductions.R_oeis_a354532_R2_H2_R1
import Mathlib

/- Quadratic characters for smooth shifted powers. An auxiliary entry m > 2
uses the residue x^(m/2) modulo m. The checker only needs its multiplicative
law when the values are ±1, so it need not verify primality of the auxiliary
moduli. Zero denotes the character of 2 on odd residues modulo eight. -/

namespace SmoothSieve

private def at8 (x : ℕ) : ℤ :=
  if x=1 ∨ x=7 then 1 else if x=3 ∨ x=5 then -1 else 0

private def sign (m u : ℕ) : ℤ := if u=1 then 1 else if u=m-1 then -1 else 0

private def chi (m x : ℕ) : ℤ :=
  if m ≤ 2 then at8 (x%8) else sign m ((x%m)^(m/2)%m)

private def symbol (ms : List ℕ) (x : ℕ) : ℤ := (ms.map (chi · x)).prod

private lemma sign_mul {m a b : ℕ} (hm : 2 < m)
    (ha : sign m a ≠ 0) (hb : sign m b ≠ 0) :
    sign m ((a*b)%m) = sign m a * sign m b := by
  have hc {z : ℕ} (h : sign m z ≠ 0) : z=1 ∨ z=m-1 := by
    by_contra! h'
    simp [sign,h'.1,h'.2] at h
  have hs : (m-1)*(m-1)%m = 1 := by
    have he : (m-1)*(m-1) = 1+(m-2)*m := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      rw [ht,show 2+t-1 = 1+t by omega,show 2+t-2 = t by omega]
      ring
    rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  rcases hc ha with rfl|rfl <;> rcases hc hb with rfl|rfl <;>
    simp [sign,hs,show m-1 ≠ 1 by omega,Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (show m-1 < m by omega)]

private lemma chi_mul {m a b : ℕ} (ha : chi m a ≠ 0) (hb : chi m b ≠ 0) :
    chi m (a*b) = chi m a * chi m b := by
  unfold chi at *
  split_ifs at * with h
  · have H : ∀ i j : Fin 8, at8 ((i.val*j.val)%8) = at8 i.val * at8 j.val := by decide
    rw [Nat.mul_mod]
    exact H ⟨a%8,by omega⟩ ⟨b%8,by omega⟩
  · rw [← Nat.pow_mod, mul_pow, Nat.mul_mod, Nat.pow_mod a, Nat.pow_mod b]
    exact sign_mul (by omega) ha hb

private lemma symbol_mul {ms : List ℕ} {a b : ℕ}
    (ha : symbol ms a ≠ 0) (hb : symbol ms b ≠ 0) :
    symbol ms (a*b) = symbol ms a * symbol ms b := by
  induction ms with
  | nil => simp [symbol]
  | cons m ms ih =>
    simp only [symbol,List.map_cons,List.prod_cons] at *
    have ha' := mul_ne_zero_iff.mp ha
    have hb' := mul_ne_zero_iff.mp hb
    rw [chi_mul ha'.1 hb'.1, ih ha'.2 hb'.2]
    ring

private lemma symbol_one (ms : List ℕ) : symbol ms 1 = 1 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have h : chi m 1 = 1 := by
      unfold chi
      split
      · decide
      · simp [Nat.mod_eq_of_lt (show 1 < m by omega),sign]
    simp only [symbol,List.map_cons,List.prod_cons] at *
    rw [h,ih,mul_one]

private lemma factors {N : ℕ} {ms : List ℕ} (hN : 0 < N)
    (hf : ∀ q : ℕ, q.Prime → q ∣ N → symbol ms q = 1) : symbol ms N = 1 := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => exact symbol_one _
  | prime q h => exact hf q h dvd_rfl
  | mul a b ia ib =>
    have hua := ia (Nat.pos_of_mul_pos_right hN)
      (fun q hp hd => hf q hp (hd.mul_right _))
    have hub := ib (Nat.pos_of_mul_pos_left hN)
      (fun q hp hd => hf q hp (hd.mul_left _))
    rw [symbol_mul (by omega : symbol ms a ≠ 0) (by omega : symbol ms b ≠ 0),hua,hub,mul_one]

private def possible (b r B : ℕ) (qt : ℕ × ℕ) : Bool :=
  let q := qt.1
  let e := qt.2 / Nat.gcd qt.2 B
  ((2^B % q)^e % q != 1%q) || ((2^r%q)^e%q == (b*(q-1)%q)^e%q)

private lemma possible_ok {b r B t q u : ℕ} (hp : q.Prime)
    (hd : q ∣ 2^(r+B*t)+b) : possible b r B (q,u) = true := by
  let e := u / Nat.gcd u B
  simp only [possible,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,ne_eq]
  by_cases h : (2^B%q)^e%q = 1%q
  · right
    rw [← Nat.pow_mod] at h
    have he : 2^(r+B*t) ≡ b*(q-1) [MOD q] := by
      apply Nat.ModEq.add_right_cancel' b
      rw [show b*(q-1)+b = b*q by rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]]
      exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q b)).symm
    rw [← Nat.pow_mod,← Nat.pow_mod]
    have ht := Nat.ModEq.pow t (show (2^B)^e ≡ 1 [MOD q] from h)
    rw [one_pow] at ht
    apply Nat.ModEq.trans _ (he.pow e)
    rw [pow_add,pow_mul,mul_pow,← pow_mul (2^B),mul_comm t e,pow_mul]
    simpa only [mul_one] using (ht.mul_left ((2^r)^e)).symm
  · exact .inl h

private def rejects (ps : List (ℕ × ℕ)) (b r B : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m => m ≤ 2 || 2^B%m == 1%m) &&
  ps.all (fun qt => !(possible b r B qt) || symbol ms qt.1 == 1) &&
  symbol ms (2^r+b) != 1

private lemma sym_period {r B : ℕ} (hr : 3 ≤ r) (b t : ℕ) (ms : List ℕ)
    (hc : ms.all (fun m => m ≤ 2 || 2^B%m == 1%m) = true) :
    symbol ms (2^(r+B*t)+b) = symbol ms (2^r+b) := by
  unfold symbol
  congr 1
  apply List.map_congr_left
  intro m hm
  have he := List.all_eq_true.mp hc _ hm
  unfold chi
  split_ifs with h
  · have h1 : 8 ∣ 2^r := Nat.pow_dvd_pow 2 hr
    have h2 : 8 ∣ 2^(r+B*t) := Nat.pow_dvd_pow 2 (show 3 ≤ r+B*t by omega)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h2,Nat.add_mod (2^r),Nat.mod_eq_zero_of_dvd h1]
  · have hv : 2^B ≡ 1 [MOD m] := by simpa [h,Nat.ModEq] using he
    have ht := hv.pow t
    rw [one_pow] at ht
    have hz : 2^(r+B*t)+b ≡ 2^r+b [MOD m] := by
      rw [pow_add,pow_mul]
      simpa only [mul_one] using (ht.mul_left (2^r)).add_right b
    rw [hz]

private def supported (ps : List (ℕ × ℕ)) (N : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ N → ∃ t, (q,t) ∈ ps

private theorem rejected {ps : List (ℕ × ℕ)} {b r B t : ℕ} {ms : List ℕ}
    (hr : 3 ≤ r) (hc : rejects ps b r B ms = true)
    (hs : supported ps (2^(r+B*t)+b)) : False := by
  simp only [rejects,Bool.and_eq_true,bne_iff_ne] at hc
  obtain ⟨⟨he,hq⟩,hne⟩ := hc
  apply hne
  rw [← sym_period hr b t ms he]
  apply factors (by positivity)
  intro q hp hd
  obtain ⟨u,hu⟩ := hs q hp hd
  have hposs : possible b r B (q,u) = true := possible_ok hp hd
  simpa only [hposs,Bool.not_true,Bool.false_or,beq_iff_eq] using List.all_eq_true.mp hq _ hu

/-- Certify that q^e never divides a smooth number in a progression. -/
private structure Cap where
  q : ℕ
  e : ℕ
  d : ℕ
  ms : List ℕ

private def blocked (ps : List (ℕ × ℕ)) (b r B : ℕ) (c : Cap) : Bool :=
  let f := c.q^c.e
  0 < c.e && c.q^(c.e-1) ∣ 381 && 0 < c.d && (2^B%f)^c.d%f == 1%f &&
    (List.range c.d).all fun j =>
      let a := r+B*j
      (2^a+b)%f != 0 || rejects ps b a (B*c.d) c.ms

private lemma blocked_ok {ps : List (ℕ × ℕ)} {b r B t : ℕ} {c : Cap}
    (hr : 3 ≤ r) (hc : blocked ps b r B c = true)
    (hs : supported ps (2^(r+B*t)+b)) : ¬ c.q^c.e ∣ 2^(r+B*t)+b := by
  intro hd
  simp only [blocked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_,_⟩,hp⟩,hm⟩,ha⟩ := hc
  rw [← Nat.pow_mod] at hm
  let j := t%c.d
  have hw := List.all_eq_true.mp ha j (List.mem_range.mpr (Nat.mod_lt _ hp))
  have he : r+B*t = r+B*j+B*c.d*(t/c.d) := by
    unfold j
    rw [add_assoc,mul_assoc,← Nat.left_distrib,Nat.mod_add_div]
  rw [he] at hs hd
  rw [Bool.or_eq_true] at hw
  rcases hw with hw|hw
  · have hh := Nat.ModEq.pow (t/c.d) (show (2^B)^c.d ≡ 1 [MOD c.q^c.e] from hm)
    rw [one_pow] at hh
    have hz : 2^(r+B*j+B*c.d*(t/c.d))+b ≡ 2^(r+B*j)+b [MOD c.q^c.e] := by
      rw [pow_add,pow_mul (2:ℕ) (B*c.d),pow_mul (2:ℕ) B]
      simpa only [mul_one] using (hh.mul_left (2^(r+B*j))).add_right b
    exact (bne_iff_ne.mp hw) (Eq.trans hz.symm (Nat.mod_eq_zero_of_dvd hd))
  · exact rejected (by omega : 3 ≤ r+B*j) hw hs

private structure Row where
  i : ℕ
  ms : List ℕ
  caps : List Cap

private def valid (ps : List (ℕ × ℕ)) (b r B : ℕ) (w : Row) : Bool :=
  rejects ps b r B w.ms || ps.all fun qt =>
    !(possible b r B qt) || w.caps.any fun c => c.q == qt.1 && blocked ps b r B c

private theorem valid_ok {ps : List (ℕ × ℕ)} {b r B t : ℕ} {w : Row}
    (hr : 3 ≤ r) (hc : valid ps b r B w = true) (hs : supported ps (2^(r+B*t)+b)) :
    2^(r+B*t)+b ∣ 381 := by
  simp only [valid,Bool.or_eq_true] at hc
  rcases hc with he|ha
  · exact (rejected hr he hs).elim
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q i hp hd
  by_cases hi : i = 0
  · simp [hi]
  have hq := (dvd_pow_self q hi).trans hd
  obtain ⟨u,hu⟩ := hs q hp hq
  have hh := List.all_eq_true.mp ha _ hu
  simp only [possible_ok (u:=u) hp hq,Bool.not_true,Bool.false_or] at hh
  obtain ⟨c,_,hb⟩ := List.any_eq_true.mp hh
  rw [Bool.and_eq_true,beq_iff_eq] at hb
  obtain ⟨rfl,hb⟩ := hb
  have hni : ¬ c.e ≤ i := fun hi' => blocked_ok hr hb hs ((Nat.pow_dvd_pow _ hi').trans hd)
  simp only [blocked,Bool.and_eq_true,decide_eq_true_eq] at hb
  exact (Nat.pow_dvd_pow _ (show i ≤ c.e-1 by omega)).trans hb.1.1.1.2

private def pack (ps : List (ℕ × ℕ)) (r a j : ℕ) (rows : List Row) : Bool :=
  let B := 2*a*j
  0 < j &&
  (List.range (r+1)).all (fun q =>
    !(decide q.Prime) || q == 2 || ps.any (fun qt => qt.1 == q)) &&
  (List.range j).all fun i =>
    let k := a+2*a*i
    decide ((3 ∣ B ∧ 3 ∣ k) ∨ (5 ∣ B ∧ 5 ∣ k)) ||
      rows.any fun w => w.i == i && valid ps (r-2) (k+1) B w

private theorem pack_ok {ps : List (ℕ × ℕ)} {r a j : ℕ} {rows : List Row}
    (hc : pack ps r a j rows = true) (hr : 2 < r) (ho : Odd r) (ha : 7 ≤ a)
    (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : a ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+(r-2) → q ≤ r) :
    k ≤ 7 := by
  by_contra! h
  simp only [pack,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hj,hps⟩,hrows⟩ := hc
  have he : supported ps (2^(k+1)+(r-2)) := by
    intro q hp hq
    have hu := List.all_eq_true.mp hps q (List.mem_range.mpr (Nat.lt_succ_of_le (hs q hp hq)))
    have hn : q ≠ 2 := by
      intro hh
      subst q
      have hh' : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
      rcases ho with ⟨d,hd'⟩
      omega
    simp only [hp,decide_true,Bool.not_true,beq_iff_eq,Bool.or_eq_true, hn,
      Bool.false_eq_true, false_or] at hu
    obtain ⟨⟨p,v⟩,hmem,hv⟩ := List.any_eq_true.mp hu
    exact ⟨v,by simpa only [show p=q from eq_of_beq hv] using hmem⟩
  have hh : ∃ t, k = a+2*a*t := by
    obtain ⟨s,hk'⟩ := hd
    have hs' : Odd s := (Nat.odd_mul.mp (hk' ▸ hk : Odd (a*s))).2
    obtain ⟨t,ht⟩ := hs'
    exact ⟨t,by rw [hk',ht]; ring⟩
  obtain ⟨t,ht⟩ := hh
  let i := t%j
  let z := t/j
  let B := 2*a*j
  let n := a+2*a*i
  have hidx : k = n+B*z := by
    unfold n B i z
    rw [add_assoc,mul_assoc (2*a),← Nat.left_distrib,Nat.mod_add_div]
    exact ht
  have hrow := List.all_eq_true.mp hrows i (List.mem_range.mpr (Nat.mod_lt _ hj))
  rw [Bool.or_eq_true,decide_eq_true_eq] at hrow
  rcases hrow with (⟨h₁,h₂⟩|⟨h₁,h₂⟩)|hw
  · exact h3 (hidx.symm ▸ dvd_add h₂ (h₁.mul_right z))
  · exact h5 (hidx.symm ▸ dvd_add h₂ (h₁.mul_right z))
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp hw
  rw [Bool.and_eq_true] at hw
  have hi : k+1 = n+1+B*z := by omega
  have hdiv : 2^(k+1)+(r-2) ∣ 381 := by
    rw [hi] at he ⊢
    exact valid_ok (by unfold n;omega) hw.2 he
  have hl := Nat.le_of_dvd (by decide : 0 < 381) hdiv
  have hu : 2^9 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private def ps127 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7)]

private def rows127 : List Row := [
  ⟨0,[],[⟨3,2,1,[]⟩,⟨23,1,11,[0,5,7,89]⟩,⟨47,1,23,[0,13,29,277]⟩,⟨83,1,41,[5,7,11,29,739]⟩,⟨107,1,53,[7,11,29,743]⟩,⟨127,2,127,[0,7,11,13,29,509]⟩]⟩,
  ⟨3,[0,7,11,13,29,41],[]⟩,
  ⟨5,[13,29,31,61],[]⟩,
  ⟨6,[0,7,11,13,29,41],[]⟩,
  ⟨8,[5,11,29,31,41,113,151],[]⟩,
  ⟨9,[0,5,7,31],[]⟩,
  ⟨11,[13,29,31,61],[]⟩,
  ⟨14,[5,11,29,31,41,113,151],[]⟩,
  ⟨15,[0,5,7,13,29,61],[]⟩,
  ⟨18,[0,7,11,13,29,41],[]⟩,
  ⟨20,[13,29,31,61],[]⟩,
  ⟨21,[0,11,29,41,43],[]⟩,
  ⟨23,[13,29,31,61],[]⟩,
  ⟨24,[0,5,7,31],[]⟩,
  ⟨26,[0,11,13,29,31,41,71],[]⟩,
  ⟨29,[0,11,13,29,31,41,71],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert127 : pack ps127 127 7 30 rows127 = true := by
  decide +kernel

theorem limit127 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 7 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+125 → q ≤ 127) : k ≤ 7 :=
  pack_ok cert127 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

private def ps167 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7),(131,130),(137,68),
  (139,138),(149,148),(151,15),(157,52),(163,162),(167,83)]

private def rows167 : List Row := [
  ⟨0,[7,13],[]⟩,
  ⟨3,[3,5,13,31],[]⟩,
  ⟨5,[0,5,31,499],[]⟩,
  ⟨6,[3,11,13,31],[]⟩,
  ⟨8,[3,11,31,41,151,331],[]⟩,
  ⟨9,[3,5,13,31],[]⟩,
  ⟨11,[5,11,151,331,1163,2657],[]⟩,
  ⟨14,[0,5,41,61],[]⟩,
  ⟨15,[3,5,7,13,61],[]⟩,
  ⟨18,[7,13],[]⟩,
  ⟨20,[0,5,41,61],[]⟩,
  ⟨21,[0,5,7,61,499],[]⟩,
  ⟨23,[0,31,41,331],[]⟩,
  ⟨24,[7,13],[]⟩,
  ⟨26,[997],[]⟩,
  ⟨29,[0,7,1993],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert167 : pack ps167 167 83 30 rows167 = true := by
  decide +kernel

theorem limit167 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 83 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+165 → q ≤ 167) : k ≤ 7 :=
  pack_ok cert167 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

private def ps223 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7),(131,130),(137,68),
  (139,138),(149,148),(151,15),(157,52),(163,162),(167,83),(173,172),(179,178),
  (181,180),(191,95),(193,96),(197,196),(199,99),(211,210),(223,37)]

private def rows223 : List Row := [
  ⟨0,[0,13,31,41,149,2221,3109],[]⟩,
  ⟨3,[0,5,11,13,31,41,149,331],[]⟩,
  ⟨5,[0,13,61,331],[]⟩,
  ⟨6,[0,13,31,41,151],[]⟩,
  ⟨8,[0,13,61,331],[]⟩,
  ⟨9,[7,11,41,149,151],[]⟩,
  ⟨11,[0,13,61,331],[]⟩,
  ⟨14,[0,13,61,331],[]⟩,
  ⟨15,[7,11,41,149,151],[]⟩,
  ⟨18,[0,13,31,41,151],[]⟩,
  ⟨20,[7,11,31,149,593],[]⟩,
  ⟨21,[0,5,11,13,31,61,593,1321],[]⟩,
  ⟨23,[5,7,13,149,593,2221],[]⟩,
  ⟨24,[0,7,151,1321,1481],[]⟩,
  ⟨26,[11,13,61,149,1481,1777],[]⟩,
  ⟨29,[11,13,31,41,151,1481],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert223 : pack ps223 223 37 30 rows223 = true := by
  decide +kernel

theorem limit223 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 37 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+221 → q ≤ 223) : k ≤ 7 :=
  pack_ok cert223 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

private def ps233 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7),(131,130),(137,68),
  (139,138),(149,148),(151,15),(157,52),(163,162),(167,83),(173,172),(179,178),
  (181,180),(191,95),(193,96),(197,196),(199,99),(211,210),(223,37),(227,226),
  (229,76),(233,29)]

private def rows233 : List Row := [
  ⟨0,[0,3,59],[]⟩,
  ⟨2,[0,7,349],[]⟩,
  ⟨3,[3,13,17],[]⟩,
  ⟨5,[7,13,241],[]⟩,
  ⟨6,[0,3,59],[]⟩,
  ⟨8,[7,13,241],[]⟩,
  ⟨9,[7,13,241],[]⟩,
  ⟨11,[7,13,241],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert233 : pack ps233 233 29 12 rows233 = true := by
  decide +kernel

theorem limit233 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 29 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+231 → q ≤ 233) : k ≤ 7 :=
  pack_ok cert233 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

private def ps263 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7),(131,130),(137,68),
  (139,138),(149,148),(151,15),(157,52),(163,162),(167,83),(173,172),(179,178),
  (181,180),(191,95),(193,96),(197,196),(199,99),(211,210),(223,37),(227,226),
  (229,76),(233,29),(239,119),(241,24),(251,50),(257,16),(263,131)]

private def rows263 : List Row := [
  ⟨0,[0,7,13],[]⟩,
  ⟨3,[0,7,41,1049,1321],[]⟩,
  ⟨5,[0,7,11,41],[]⟩,
  ⟨6,[0,7,13],[]⟩,
  ⟨8,[0,3,5,7,31,61,1049],[]⟩,
  ⟨9,[0,3,31,41,1049,1321],[]⟩,
  ⟨11,[0,7,11,41],[]⟩,
  ⟨14,[3,5,11,31,61],[]⟩,
  ⟨15,[0,787],[]⟩,
  ⟨18,[0,7,13],[]⟩,
  ⟨20,[5,7,31],[]⟩,
  ⟨21,[0,3,7,31,787],[]⟩,
  ⟨23,[0,3,41,61],[]⟩,
  ⟨24,[0,7,13],[]⟩,
  ⟨26,[5,7,31],[]⟩,
  ⟨29,[7,13,31,151],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert263 : pack ps263 263 131 30 rows263 = true := by
  decide +kernel

theorem limit263 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 131 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+261 → q ≤ 263) : k ≤ 7 :=
  pack_ok cert263 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

private def ps359 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7),(131,130),(137,68),
  (139,138),(149,148),(151,15),(157,52),(163,162),(167,83),(173,172),(179,178),
  (181,180),(191,95),(193,96),(197,196),(199,99),(211,210),(223,37),(227,226),
  (229,76),(233,29),(239,119),(241,24),(251,50),(257,16),(263,131),(269,268),
  (271,135),(277,92),(281,70),(283,94),(293,292),(307,102),(311,155),(313,156),
  (317,316),(331,30),(337,21),(347,346),(349,348),(353,88),(359,179)]

private def rows359 : List Row := [
  ⟨0,[0,5,11,13,31,41,61,241,331],[]⟩,
  ⟨3,[7,31,41,61,151,241],[]⟩,
  ⟨5,[3,31,61],[]⟩,
  ⟨6,[3,5,17,31,331],[]⟩,
  ⟨8,[3,5,17,31,331],[]⟩,
  ⟨9,[0,3,11,17,61,151,241],[]⟩,
  ⟨11,[13,41,151],[]⟩,
  ⟨14,[3,13,31,41,61,151],[]⟩,
  ⟨15,[0,5,7,11,13,151,331],[]⟩,
  ⟨18,[0,3,11,13,17,41,61,241],[]⟩,
  ⟨20,[0,5,7,17,41,151,241,3581],[]⟩,
  ⟨21,[0,3,11,17,61,151,241],[]⟩,
  ⟨23,[5,11,13,17],[]⟩,
  ⟨24,[7,13,31,41,4297],[]⟩,
  ⟨26,[3,5,17,31,331],[]⟩,
  ⟨29,[0,3,5,7,13,31,41],[]⟩,
  ⟨30,[0,5,11,13,31,41,61,241,331],[]⟩,
  ⟨33,[0,3,7,11,17,31,41],[]⟩,
  ⟨35,[3,31,61],[]⟩,
  ⟨36,[3,5,17,31,331],[]⟩,
  ⟨38,[3,5,17,31,331],[]⟩,
  ⟨39,[0,5,7,17,41,61,1321],[]⟩,
  ⟨41,[0,3,5,7,13,31,41],[]⟩,
  ⟨44,[3,13,31,41,61,151],[]⟩,
  ⟨45,[0,3,11,17,61,151,241],[]⟩,
  ⟨48,[0,3,11,13,17,41,61,241],[]⟩,
  ⟨50,[0,5,7,17,41,151,241,3581],[]⟩,
  ⟨51,[0,5,11,13,31,41,61,241,331],[]⟩,
  ⟨53,[5,11,13,17],[]⟩,
  ⟨54,[7,13,31,41,4297],[]⟩,
  ⟨56,[3,5,17,31,331],[]⟩,
  ⟨59,[0,5,7,11,41,331],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert359 : pack ps359 359 179 60 rows359 = true := by
  decide +kernel

theorem limit359 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 179 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+357 → q ≤ 359) : k ≤ 7 :=
  pack_ok cert359 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

private def ps439 : List (ℕ × ℕ) := [
  (3,2),(5,4),(7,3),(11,10),(13,12),(17,8),(19,18),(23,11),
  (29,28),(31,5),(37,36),(41,20),(43,14),(47,23),(53,52),(59,58),
  (61,60),(67,66),(71,35),(73,9),(79,39),(83,82),(89,11),(97,48),
  (101,100),(103,51),(107,106),(109,36),(113,28),(127,7),(131,130),(137,68),
  (139,138),(149,148),(151,15),(157,52),(163,162),(167,83),(173,172),(179,178),
  (181,180),(191,95),(193,96),(197,196),(199,99),(211,210),(223,37),(227,226),
  (229,76),(233,29),(239,119),(241,24),(251,50),(257,16),(263,131),(269,268),
  (271,135),(277,92),(281,70),(283,94),(293,292),(307,102),(311,155),(313,156),
  (317,316),(331,30),(337,21),(347,346),(349,348),(353,88),(359,179),(367,183),
  (373,372),(379,378),(383,191),(389,388),(397,44),(401,200),(409,204),(419,418),
  (421,420),(431,43),(433,72),(439,73)]

private def rows439 : List Row := [
  ⟨0,[0,13,31,73,109],[]⟩,
  ⟨3,[0,31,37,61,73,109,151,331],[]⟩,
  ⟨5,[11,13,31,41,61,73,109],[]⟩,
  ⟨6,[5,13,31,37,877],[]⟩,
  ⟨8,[5,7,19,61,151,181,293,631],[]⟩,
  ⟨9,[0,31,37,61,73,109,151,331],[]⟩,
  ⟨11,[0,5,11,19,31,37,41,61,73,109,151],[]⟩,
  ⟨14,[0,5,13,19,37,151],[]⟩,
  ⟨15,[0,13,31,73,109],[]⟩,
  ⟨18,[0,13,31,73,109],[]⟩,
  ⟨20,[0,5,13,19,37,151],[]⟩,
  ⟨21,[0,13,31,37,73,109,293,631],[]⟩,
  ⟨23,[0,7,11,31,41,73,109,181],[]⟩,
  ⟨24,[0,5,37,73,109,877],[]⟩,
  ⟨26,[0,7,11,13,19,31,41,61,151,293,331],[]⟩,
  ⟨29,[0,5,13,19,37,151],[]⟩,
  ⟨30,[0,5,13,73,109,151,181,293],[]⟩,
  ⟨33,[13,61,151,293,331,631],[]⟩,
  ⟨35,[0,11,13,37,41,151,331],[]⟩,
  ⟨36,[0,5,13,73,109,151,181,293],[]⟩,
  ⟨38,[0,13,19,31,37,181,293],[]⟩,
  ⟨39,[0,5,73,109,293,631,877],[]⟩,
  ⟨41,[0,7,13,61,181],[]⟩,
  ⟨44,[5,7,13,19,37,61,631,877],[]⟩,
  ⟨45,[0,13,31,73,109],[]⟩,
  ⟨48,[0,11,19,41,61,73,109,181,631],[]⟩,
  ⟨50,[7,19,31,61,631],[]⟩,
  ⟨51,[5,31,61,151,331,877],[]⟩,
  ⟨53,[0,7,11,13,19,31,37,41,61,109,151,181,1321],[]⟩,
  ⟨54,[0,5,37,73,109,877],[]⟩,
  ⟨56,[5,19,31,37,73,109,151],[]⟩,
  ⟨59,[5,13,19,31,61,73,109,331],[]⟩,
  ⟨60,[5,13,31,37,877],[]⟩,
  ⟨63,[0,13,31,37,73,109,293,631],[]⟩,
  ⟨65,[11,13,31,41,61,73,109],[]⟩,
  ⟨66,[5,31,37,109,151,331,1321],[]⟩,
  ⟨68,[0,5,13,19,37,151],[]⟩,
  ⟨69,[5,31,61,151,331,877],[]⟩,
  ⟨71,[0,7,13,61,181],[]⟩,
  ⟨74,[0,13,19,31,37,181,293],[]⟩,
  ⟨75,[0,13,31,37,73,109,293,631],[]⟩,
  ⟨78,[5,31,151,181,293],[]⟩,
  ⟨80,[13,37,151,181,293,877],[]⟩,
  ⟨81,[0,5,11,19,31,37,41,61,73,109,151],[]⟩,
  ⟨83,[0,5,13,19,37,151],[]⟩,
  ⟨84,[0,31,37,61,73,109,151,331],[]⟩,
  ⟨86,[5,7,11,19,31,41,61,73,109,181,331],[]⟩,
  ⟨89,[7,13,19,31,61,151,181,877],[]⟩]

set_option maxHeartbeats 1500000 in
private theorem cert439 : pack ps439 439 73 90 rows439 = true := by
  decide +kernel

theorem limit439 (k : ℕ) (hk : Odd k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (hd : 73 ∣ k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+437 → q ≤ 439) : k ≤ 7 :=
  pack_ok cert439 (by decide) (by decide) (by decide) k hk h3 h5 hd hs

end SmoothSieve


namespace SmoothSieve

/-- The arithmetic predicate in A354525. -/
def smoothShifts (k : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ 2*(2^k-1) → ∀ q : ℕ, q.Prime → q ∣ 2*(2^k-1)+r → q ≤ r

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/3674c1d9b326bfc254916957a2ee174b4ceca323/reductions/oeis-a354532.R2.lean
private theorem shifted {k d r b : ℕ} (ha : smoothShifts k) (hd : d ∣ k)
    (hr : r.Prime) (hr' : r ∣ 2^d-1) (hb : r=b+2) :
    ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+b → q ≤ r := by
  have hm := hr'.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
  have h := ha r hr (Dvd.dvd.mul_left hm 2)
  have pos : 1 ≤ 2^k := Nat.one_le_two_pow
  have eq : 2 * (2^k-1) + r = 2^(k+1)+b := by rw [pow_succ]; omega
  simpa only [eq] using h

/-- Extra restrictions on the exponents in R2.H2, valid without an upper bound. -/
theorem extra (k : ℕ) (hc : k.Coprime 7590) (hnot : ¬ (2^k-1).Prime)
    (ha : smoothShifts k) : k.Coprime (7590*7*83*37*29*131*179*73) := by
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide +kernel : 2 ∣ 7590)).symm
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide +kernel : 3 ∣ 7590)).symm
  have h5 := Nat.prime_five.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide +kernel : 5 ∣ 7590)).symm
  have hk : Odd k := ⟨k/2, by omega⟩
  have h7 : ¬ 7 ∣ k := by
    intro hd
    have hu := limit127 k hk h3 h5 hd
      (shifted (r:=127) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have eq : k = 7 := by omega
    subst k
    exact hnot (by decide +kernel)
  have h83 : ¬ 83 ∣ k := by
    intro hd
    have hu := limit167 k hk h3 h5 hd
      (shifted (r:=167) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    omega
  have h37 : ¬ 37 ∣ k := by
    intro hd
    have hu := limit223 k hk h3 h5 hd
      (shifted (r:=223) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    omega
  have h29 : ¬ 29 ∣ k := by
    intro hd
    have hu := limit233 k hk h3 h5 hd
      (shifted (r:=233) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    omega
  have h131 : ¬ 131 ∣ k := by
    intro hd
    have hu := limit263 k hk h3 h5 hd
      (shifted (r:=263) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    omega
  have h179 : ¬ 179 ∣ k := by
    intro hd
    have hu := limit359 k hk h3 h5 hd
      (shifted (r:=359) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    omega
  have h73 : ¬ 73 ∣ k := by
    intro hd
    have hu := limit439 k hk h3 h5 hd
      (shifted (r:=439) ha hd (by decide +kernel) (by decide +kernel) (by decide +kernel))
    omega
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨⟨⟨hc,
    ((by decide +kernel : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm⟩,
    ((by decide +kernel : Nat.Prime 83).coprime_iff_not_dvd.mpr h83).symm⟩,
    ((by decide +kernel : Nat.Prime 37).coprime_iff_not_dvd.mpr h37).symm⟩,
    ((by decide +kernel : Nat.Prime 29).coprime_iff_not_dvd.mpr h29).symm⟩,
    ((by decide +kernel : Nat.Prime 131).coprime_iff_not_dvd.mpr h131).symm⟩,
    ((by decide +kernel : Nat.Prime 179).coprime_iff_not_dvd.mpr h179).symm⟩,
    ((by decide +kernel : Nat.Prime 73).coprime_iff_not_dvd.mpr h73).symm⟩

private def covers (C r : ℕ) : Bool :=
  if r.Prime ∧ r ≠ 2 then
    decide (r ∣ 2^(r-1)-1 ∧ ¬ r ∣ 2^((r-1) / ((r-1).gcd C))-1)
  else true

set_option maxHeartbeats 1500000 in
private theorem coverage : (List.range 383).all (covers ((7590*7*83*37*29*131*179*73)^8))
    = true := by decide +kernel

/-- Every prime dividing the Mersenne number must exceed 382. -/
theorem large (k : ℕ) (hc : k.Coprime 7590) (hnot : ¬ (2^k-1).Prime)
    (ha : smoothShifts k) (r : ℕ) (hr : r.Prime) (hrm : r ∣ 2^k-1) : 382 < r := by
  let C := (7590*7*83*37*29*131*179*73)^8
  have hh : k.Coprime C := (extra k hc hnot ha).pow_right 8
  have hr2 : r ≠ 2 := by
    have hk : k ≠ 0 := by rintro rfl; contradiction
    have h2 : 2 ∣ 2^k := dvd_pow_self 2 hk
    have hpos : 1 ≤ 2^k := Nat.one_le_two_pow
    intro e
    subst r
    omega
  by_contra! hsmall
  have he : covers C r = true := List.all_eq_true.mp coverage r (List.mem_range.mpr (by omega))
  simp only [covers, if_pos (show r.Prime ∧ r ≠ 2 from ⟨hr, hr2⟩), decide_eq_true_eq] at he
  have hdiv := Nat.dvd_gcd hrm he.1
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hdiv
  have hcop := (hh.of_dvd_left (Nat.gcd_dvd_left k (r-1))).of_dvd_right
    (Nat.gcd_dvd_right (r-1) C)
  have he' : k.gcd (r-1) ∣ (r-1) / ((r-1).gcd C) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (r-1) C)]
    exact Nat.gcd_dvd_right _ _
  exact he.2 (hdiv.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 he'))

end SmoothSieve

theorem OMA.solution : OMA.R_oeis_a354532_R2_H2_R1.H1 := by
  intro k hc ha
  exact ⟨SmoothSieve.extra k hc ha.2.1 ha.2.2, SmoothSieve.large k hc ha.2.1 ha.2.2⟩
