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


private def valid (ps : List (ℕ × ℕ)) (b r B : ℕ) (ms : List ℕ) (cs : List Cap) : Bool :=
  rejects ps b r B ms || ps.all fun qt =>
    !(possible b r B qt) || cs.any fun c => c.q == qt.1 && blocked ps b r B c

private theorem valid_ok {ps : List (ℕ × ℕ)} {b r B t : ℕ} {ms : List ℕ} {cs : List Cap}
    (hr : 3 ≤ r) (hc : valid ps b r B ms cs = true) (hs : supported ps (2^(r+B*t)+b)) :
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

/-- The odd primes below 440 with the multiplicative order of 2 modulo each. -/
private def P : List (ℕ × ℕ) := [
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

/-- One certificate: the auxiliary prime r = b+2 divides 2^a-1, and every odd
multiple a(2i+1) of a is handled modulo 2aj by a character row or by caps. -/
private def pack (r a j : ℕ) (cs : List Cap) (rows : List (List ℕ)) : Bool :=
  let B := 2*a*j
  let ps := P.filter (·.1 ≤ r)
  decide (0 < j ∧ a.Prime ∧ (r-2)%2 = 1 ∧ r.Prime ∧ r ∣ 2^a-1) &&
  (List.range (r+1)).all (fun q =>
    !(decide q.Prime) || q == 2 || ps.any (fun qt => qt.1 == q)) &&
  (List.range j).all fun i =>
    let k := a+2*a*i
    decide ((3 ∣ B ∧ 3 ∣ k) ∨ (5 ∣ B ∧ 5 ∣ k)) || valid ps (r-2) (k+1) B (rows.getD i []) cs

-- The shifted smoothness step is adapted from https://github.com/lefttosolve2/open-math-agents/blob/3674c1d9b326bfc254916957a2ee174b4ceca323/reductions/oeis-a354532.R2.lean
private theorem pack_ok {k : ℕ} (hk : OMA.S_oeis_a354532.A354532 k) (h7 : k.Coprime 7590)
    {r a j : ℕ} {cs : List Cap} {rows : List (List ℕ)} (hc : pack r a j cs rows = true) :
    k.Coprime a := by
  have H : ∀ p, ¬ p.Coprime 7590 → ¬ p ∣ k := fun p h hp => h (h7.coprime_dvd_left hp)
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  have h5 := H 5 (by decide)
  simp only [pack,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hj,ha,ho,hp,hm⟩,hps⟩,hrows⟩ := hc
  have := ha.two_le
  rw [Nat.coprime_comm, ha.coprime_iff_not_dvd]
  intro hd
  have hs : ∀ q : ℕ, q.Prime → q ∣ 2^(k+1)+(r-2) → q ≤ r := by
    intro q hq hqd
    apply hk.2.2 r hp (Dvd.dvd.mul_left (hm.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)) 2) q hq
    have := Nat.one_le_two_pow (n := k)
    rwa [show 2*(2^k-1)+r = 2^(k+1)+(r-2) by rw [pow_succ]; omega]
  have he : supported (P.filter (·.1 ≤ r)) (2^(k+1)+(r-2)) := by
    intro q hp hq
    have hu := List.all_eq_true.mp hps q (List.mem_range.mpr (Nat.lt_succ_of_le (hs q hp hq)))
    have hn : q ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
      omega
    simp only [hp,decide_true,Bool.not_true,beq_iff_eq,Bool.or_eq_true, hn,
      Bool.false_eq_true, false_or] at hu
    obtain ⟨⟨p,v⟩,hmem,hv⟩ := List.any_eq_true.mp hu
    exact ⟨v,by simpa only [show p=q from eq_of_beq hv] using hmem⟩
  have hk7 : k ≤ 7 := by
    by_contra! h
    obtain ⟨s,rfl⟩ := hd
    have : ¬ 2 ∣ s := fun h => h2 (Dvd.dvd.mul_left h a)
    obtain ⟨i,z,hi,rfl⟩ : ∃ i z, i < j ∧ s = 2*(i+j*z)+1 :=
      ⟨s/2%j, s/2/j, Nat.mod_lt _ hj, by have := Nat.mod_add_div (s/2) j; omega⟩
    have e : a*(2*(i+j*z)+1)+1 = a+2*a*i+1+2*a*j*z := by ring
    have hrow := List.all_eq_true.mp hrows i (List.mem_range.mpr hi)
    rw [Bool.or_eq_true,decide_eq_true_eq] at hrow
    rcases hrow with (⟨h₁,h₂⟩|⟨h₁,h₂⟩)|hw
    · have := h₁.mul_right z
      omega
    · have := h₁.mul_right z
      omega
    rw [e] at he
    have := Nat.le_of_dvd (by decide) (valid_ok (by omega) hw he)
    have : 2^9 ≤ 2^(a+2*a*i+1+2*a*j*z) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := Nat.le_of_dvd (by omega) hd
  interval_cases k <;> first | omega | exact hk.2.1 (by norm_num)

set_option maxHeartbeats 0 in
private theorem cert :
    pack 127 7 30 [⟨3,2,1,[]⟩,⟨23,1,11,[0,5,7,89]⟩,⟨47,1,23,[0,13,29,277]⟩,⟨83,1,41,[5,7,11,29,739]⟩,⟨107,1,53,[7,11,29,743]⟩,⟨127,2,127,[0,7,11,13,29,509]⟩]
      [
      [],[],[],[0,7,11,13,29,41],[],[13,29,31,61],
      [0,7,11,13,29,41],[],[5,11,29,31,41,113,151],[0,5,7,31],[],[13,29,31,61],
      [],[],[5,11,29,31,41,113,151],[0,5,7,13,29,61],[],[],
      [0,7,11,13,29,41],[],[13,29,31,61],[0,11,29,41,43],[],[13,29,31,61],
      [0,5,7,31],[],[0,11,13,29,31,41,71],[],[],[0,11,13,29,31,41,71]] = true ∧
    pack 167 83 30 []
      [
      [7,13],[],[],[3,5,13,31],[],[0,5,31,499],
      [3,11,13,31],[],[3,11,31,41,151,331],[3,5,13,31],[],[5,11,151,331,1163,2657],
      [],[],[0,5,41,61],[3,5,7,13,61],[],[],
      [7,13],[],[0,5,41,61],[0,5,7,61,499],[],[0,31,41,331],
      [7,13],[],[997],[],[],[0,7,1993]] = true ∧
    pack 223 37 30 []
      [
      [0,13,31,41,149,2221,3109],[],[],[0,5,11,13,31,41,149,331],[],[0,13,61,331],
      [0,13,31,41,151],[],[0,13,61,331],[7,11,41,149,151],[],[0,13,61,331],
      [],[],[0,13,61,331],[7,11,41,149,151],[],[],
      [0,13,31,41,151],[],[7,11,31,149,593],[0,5,11,13,31,61,593,1321],[],[5,7,13,149,593,2221],
      [0,7,151,1321,1481],[],[11,13,61,149,1481,1777],[],[],[11,13,31,41,151,1481]] = true ∧
    pack 233 29 12 []
      [
      [0,3,59],[],[0,7,349],[3,13,17],[],[7,13,241],
      [0,3,59],[],[7,13,241],[7,13,241],[],[7,13,241]] = true ∧
    pack 263 131 30 []
      [
      [0,7,13],[],[],[0,7,41,1049,1321],[],[0,7,11,41],
      [0,7,13],[],[0,3,5,7,31,61,1049],[0,3,31,41,1049,1321],[],[0,7,11,41],
      [],[],[3,5,11,31,61],[0,787],[],[],
      [0,7,13],[],[5,7,31],[0,3,7,31,787],[],[0,3,41,61],
      [0,7,13],[],[5,7,31],[],[],[7,13,31,151]] = true ∧
    pack 359 179 60 []
      [
      [0,5,11,13,31,41,61,241,331],[],[],[7,31,41,61,151,241],[],[3,31,61],
      [3,5,17,31,331],[],[3,5,17,31,331],[0,3,11,17,61,151,241],[],[13,41,151],
      [],[],[3,13,31,41,61,151],[0,5,7,11,13,151,331],[],[],
      [0,3,11,13,17,41,61,241],[],[0,5,7,17,41,151,241,3581],[0,3,11,17,61,151,241],[],[5,11,13,17],
      [7,13,31,41,4297],[],[3,5,17,31,331],[],[],[0,3,5,7,13,31,41],
      [0,5,11,13,31,41,61,241,331],[],[],[0,3,7,11,17,31,41],[],[3,31,61],
      [3,5,17,31,331],[],[3,5,17,31,331],[0,5,7,17,41,61,1321],[],[0,3,5,7,13,31,41],
      [],[],[3,13,31,41,61,151],[0,3,11,17,61,151,241],[],[],
      [0,3,11,13,17,41,61,241],[],[0,5,7,17,41,151,241,3581],[0,5,11,13,31,41,61,241,331],[],[5,11,13,17],
      [7,13,31,41,4297],[],[3,5,17,31,331],[],[],[0,5,7,11,41,331]] = true ∧
    pack 439 73 90 []
      [
      [0,13,31,73,109],[],[],[0,31,37,61,73,109,151,331],[],[11,13,31,41,61,73,109],
      [5,13,31,37,877],[],[5,7,19,61,151,181,293,631],[0,31,37,61,73,109,151,331],[],[0,5,11,19,31,37,41,61,73,109,151],
      [],[],[0,5,13,19,37,151],[0,13,31,73,109],[],[],
      [0,13,31,73,109],[],[0,5,13,19,37,151],[0,13,31,37,73,109,293,631],[],[0,7,11,31,41,73,109,181],
      [0,5,37,73,109,877],[],[0,7,11,13,19,31,41,61,151,293,331],[],[],[0,5,13,19,37,151],
      [0,5,13,73,109,151,181,293],[],[],[13,61,151,293,331,631],[],[0,11,13,37,41,151,331],
      [0,5,13,73,109,151,181,293],[],[0,13,19,31,37,181,293],[0,5,73,109,293,631,877],[],[0,7,13,61,181],
      [],[],[5,7,13,19,37,61,631,877],[0,13,31,73,109],[],[],
      [0,11,19,41,61,73,109,181,631],[],[7,19,31,61,631],[5,31,61,151,331,877],[],[0,7,11,13,19,31,37,41,61,109,151,181,1321],
      [0,5,37,73,109,877],[],[5,19,31,37,73,109,151],[],[],[5,13,19,31,61,73,109,331],
      [5,13,31,37,877],[],[],[0,13,31,37,73,109,293,631],[],[11,13,31,41,61,73,109],
      [5,31,37,109,151,331,1321],[],[0,5,13,19,37,151],[5,31,61,151,331,877],[],[0,7,13,61,181],
      [],[],[0,13,19,31,37,181,293],[0,13,31,37,73,109,293,631],[],[],
      [5,31,151,181,293],[],[13,37,151,181,293,877],[0,5,11,19,31,37,41,61,73,109,151],[],[0,5,13,19,37,151],
      [0,31,37,61,73,109,151,331],[],[5,7,11,19,31,41,61,73,109,181,331],[],[],[7,13,19,31,61,151,181,877]] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cov : (∀ r < 383, r.Prime → r ≠ 2 → r ∣ 2^(r-1)-1) ∧
    ∀ r < 383, ∀ g < r, g ∣ r-1 → g.Coprime (7590*7*83*37*29*131*179*73) → ¬ r ∣ 2^g-1 := by
  decide +kernel

end SmoothSieve

theorem OMA.solution : OMA.R_oeis_a354532_R2_H2_R1.H1 := by
  intro k hc ha
  have F := @SmoothSieve.pack_ok k ha hc
  obtain ⟨x,y,z,u,v,w,s⟩ := SmoothSieve.cert
  have e := ((((((hc.mul_right (F x)).mul_right (F y)).mul_right (F z)).mul_right (F u)).mul_right
    (F v)).mul_right (F w)).mul_right (F s)
  refine ⟨e, fun r hr hrm => ?_⟩
  by_contra! h
  have := hr.two_le
  have : r ≠ 2 := by
    rintro rfl
    have := Nat.two_pow_mod_two_eq_zero.2 ha.1
    have := Nat.two_pow_pos k
    omega
  exact SmoothSieve.cov.2 r (by omega) _ (by have := Nat.gcd_le_right (n := r-1) k (by omega); omega)
    (Nat.gcd_dvd_right _ _) (e.coprime_dvd_left (Nat.gcd_dvd_left _ _)) (by
      rw [← Nat.pow_sub_one_gcd_pow_sub_one]
      exact Nat.dvd_gcd hrm (SmoothSieve.cov.1 r (by omega) hr this))
