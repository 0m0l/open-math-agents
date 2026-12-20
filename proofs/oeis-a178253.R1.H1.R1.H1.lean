import OMAReductions.R_oeis_a178253_R1_H1_R1

/-!
# Sharp exponent for odious powers of binary weight four, residue 9 mod 16

Step oeis-a178253.R1.H1.R1.H1. Credit: @science-prince (Codex, GPT-6).
Source: https://oeis.org/A178253 (Vladimir Shevelev).
Statement by @cjchaffin. Based on the reductions by @DevinWatson and
@ayame-aqua and the proof by @QYshen-0521,
https://github.com/lefttosolve2/open-math-agents/pull/203997 (Apache-2.0).
Adapted from that proof: decomposition, the ten Farey cones, fifth-power
block expansions and the partition of the plane. Changes: a sharp bound
with a unique extremal base, XOR folding, a polynomial stabilization lemma
and uniform ray certificates replacing individual exceptional-ray proofs.
-/

namespace OdiousNine
open OMA.R_oeis_a178253_R1_H1_R1

def special : ℕ := 9 + 2^106 + 2^116

def bound (y : ℕ) : ℕ := if y = special then 18 else 17

def Good (y : ℕ) : Prop := ∃ m : ℕ, 0 < m ∧ m ≤ bound y ∧ Odd (Nat.digits 2 (y^m)).sum

lemma smallBound (y : ℕ) : 17 ≤ bound y := by unfold bound; split <;> decide

private lemma oneBit (n : ℕ) (h : n < 2) : (Nat.digits 2 n).sum = n := by
  interval_cases n <;> decide

private lemma lowBit (n : ℕ) :
    (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n/2)).sum := by
  rw [digits_split_pow (n := n) (k := 1), pow_one, oneBit _ (Nat.mod_lt _ (by decide))]

lemma xorSum (k a b : ℕ) (ha : a < 2^k) (hb : b < 2^k) :
    (Nat.digits 2 (a ^^^ b)).sum % 2 =
    ((Nat.digits 2 a).sum + (Nat.digits 2 b).sum) % 2 := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at ha hb
    rw [show a = 0 by omega, show b = 0 by omega]
    decide
  | succ k ih =>
    rw [pow_succ] at ha hb
    have e := ih (a/2) (b/2) (by omega) (by omega)
    rw [lowBit (a ^^^ b), lowBit a, lowBit b, Nat.xor_div_two, Nat.xor_mod_two_eq]
    omega

/-- Parity of a block of 2^k bits, in k folds. -/
def foldBit : ℕ → ℕ → ℕ
  | 0, n => n % 2
  | k+1, n => foldBit k ((n % 2^(2^k)) ^^^ (n / 2^(2^k)))

lemma foldBit_eq (k n : ℕ) (hn : n < 2^(2^k)) :
    foldBit k n = (Nat.digits 2 n).sum % 2 := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, pow_one] at hn
    rw [foldBit, oneBit n hn]
  | succ k ih =>
    rw [pow_succ (2 : ℕ) k, mul_two, pow_add] at hn
    have lo := Nat.mod_lt n (by positivity : 0 < 2^(2^k))
    have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(2^k))).mpr hn
    rw [foldBit, ih _ (Nat.xor_lt_two_pow lo hi), xorSum _ _ _ lo hi,
        digits_split_pow (n := n) (k := 2^k)]

def bitOK (n e : ℕ) : Bool := n < 2^4096 && foldBit 12 n == e

lemma bitOK_eq {n e : ℕ} (h : bitOK n e = true) : (Nat.digits 2 n).sum % 2 = e := by
  simp only [bitOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (foldBit_eq 12 n h.1).symm.trans h.2

open Polynomial in
/-- A sum bound on the coefficients prevents carries at every larger spacing. -/
theorem stable (P : ℕ[X]) (k t : ℕ) (hk : P.eval 1 < 2^k) (ht : k ≤ t) :
    (Nat.digits 2 (P.eval (2^t))).sum = (Nat.digits 2 (P.eval (2^k))).sum := by
  suffices ∀ d : ℕ, ∀ Q : ℕ[X], Q.natDegree ≤ d → Q.eval 1 < 2^k →
      (Nat.digits 2 (Q.eval (2^t))).sum = (Nat.digits 2 (Q.eval (2^k))).sum from
    this _ P le_rfl hk
  intro d
  induction d with
  | zero =>
    intro Q h _
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), eval_C, eval_C]
  | succ d ih =>
    intro Q h hQ
    have ev (x : ℕ) : Q.eval x = Q.coeff 0 + x * Q.divX.eval x := by
      simpa only [eval_add, eval_C, eval_mul, eval_X, add_comm] using
        (congrArg (eval x) (X_mul_divX_add Q)).symm
    rw [ev, one_mul] at hQ
    have splitAt (i : ℕ) (hi : k ≤ i) :
        (Nat.digits 2 (Q.eval (2^i))).sum =
        (Nat.digits 2 (Q.coeff 0)).sum + (Nat.digits 2 (Q.divX.eval (2^i))).sum := by
      have hc : Q.coeff 0 < 2^i := lt_of_lt_of_le (by omega : Q.coeff 0 < 2^k)
        (Nat.pow_le_pow_right (by decide) hi)
      rw [ev, digits_split_pow (k := i), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add]
    rw [splitAt t ht, splitAt k le_rfl,
        ih Q.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) (by omega)]

/-- Factor a fixed offset out of the two exponents before applying stabilization. -/
lemma rayStable (a b j l d w v m : ℕ) (ha : j*d ≤ a) (hb : l*d ≤ b)
    (hc : (9+2^(a-j*d)+2^(b-l*d))^m < 2^(d+w)) (hv : w ≤ v) :
    (Nat.digits 2 ((9+2^(a+j*v)+2^(b+l*v))^m)).sum =
    (Nat.digits 2 ((9+2^(a+j*w)+2^(b+l*w))^m)).sum := by
  let P : Polynomial ℕ := (Polynomial.C 9 + Polynomial.C (2^(a-j*d)) * Polynomial.X^j +
    Polynomial.C (2^(b-l*d)) * Polynomial.X^l)^m
  have hP : P.eval 1 < 2^(d+w) := by simpa [P] using hc
  have ev (z : ℕ) : P.eval (2^(d+z)) = (9+2^(a+j*z)+2^(b+l*z))^m := by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ← pow_mul, ← pow_add]
    rw [show a-j*d+(d+z)*j = a+j*z by rw [Nat.mul_comm (d+z), Nat.mul_add]; omega,
        show b-l*d+(d+z)*l = b+l*z by rw [Nat.mul_comm (d+z), Nat.mul_add]; omega]
  rw [← ev, ← ev]
  exact stable P _ _ hP (by omega)

-- Each finite point gets five bits specifying a witness. The final entry
-- is checked once, then transported to the whole remaining half-line.
def pick (code v : ℕ) := code / 32^v % 32

def point (b c m : ℕ) : Bool := b < 4 || c ≤ b ||
  (0 < m && m ≤ bound (9+2^b+2^c) && bitOK ((9+2^b+2^c)^m) 1)

def ray (a b j l d w code : ℕ) : Bool :=
  let m := pick code w
  j*d ≤ a && l*d ≤ b && 0 < m && m ≤ 17 &&
    (9+2^(a-j*d)+2^(b-l*d))^m < 2^(d+w) &&
    bitOK ((9+2^(a+j*w)+2^(b+l*w))^m) 1 &&
    (List.range w).all (fun v => point (a+j*v) (b+l*v) (pick code v))

lemma rayGood {a b j l d w code : ℕ} (h : ray a b j l d w code = true)
    (v : ℕ) (hx : 4 ≤ a+j*v) (hy : a+j*v < b+l*v) : Good (9+2^(a+j*v)+2^(b+l*v)) := by
  simp only [ray, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hm⟩,hu⟩,hc⟩,hp⟩,hf⟩ := h
  rcases lt_or_ge v w with hv|hv
  · have H := hf v hv
    simp only [point, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      not_lt.mpr hx, not_le.mpr hy, false_or] at H
    exact ⟨_, H.1.1, H.1.2, Nat.odd_iff.mpr (bitOK_eq H.2)⟩
  · refine ⟨_, hm, hu.trans (smallBound _), Nat.odd_iff.mpr ?_⟩
    rw [rayStable a b j l d w v _ ha hb hc hv]
    exact bitOK_eq hp

abbrev Row := ℕ × ℕ × ℕ

def strip (p q r s : ℕ) (rows : List Row) : Bool :=
  (List.range rows.length).all fun u =>
    let z := rows[u]?.getD (0,0,0)
    ray (p*u) (q*u) r s z.1 z.2.1 z.2.2

lemma stripGood (p q r s : ℕ) (rows : List Row) (h : strip p q r s rows = true)
    (u v : ℕ) (hu : u < rows.length) (hb : 4 ≤ p*u+r*v) (hc : p*u+r*v < q*u+s*v) :
    Good (9+2^(p*u+r*v)+2^(q*u+s*v)) := by
  unfold strip at h
  have hr := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  exact rayGood hr v hb hc

theorem decompose {y : ℕ} (hmod : y % 16 = 9) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ b c : ℕ, 4 ≤ b ∧ b < c ∧ y = 9 + 2^b + 2^c := by
  have h9 : (Nat.digits 2 9).sum = 2 := by decide
  have hpos : 0 < y/16 := by
    by_contra!
    have hy : y = 9 := by omega
    rw [hy,h9] at hsum
    omega
  have he : y = 9+2^4*(y/16) := by omega
  rw [he,OMA.R_oeis_a178253_R1.IFam.digits_two_add_pow_of_lt (by decide) hpos,h9] at hsum
  obtain ⟨r,a,ha,hq⟩ := OMA.R_oeis_a178253_R1.decomp_weight_two (y/16) (by omega)
  refine ⟨r+4,r+4+a,by omega,by omega,?_⟩
  rw [he,hq]
  simp only [pow_add]
  ring

def nest (u v : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (c,i,j)::xs => c + 2^(i*u+j*v)*nest u v xs

def separated (L M : ℕ) (xs : List (ℕ × ℕ × ℕ)) : Bool :=
  xs.all (fun z => z.1 < 65536 && z.1 < 2^(z.2.1*L+z.2.2*M))

def nibble (n : ℕ) := n%2 + n/2%2 + n/4%2 + n/8%2
def small (n : ℕ) := nibble (n%16) + nibble (n/16%16) + nibble (n/256%16) + nibble (n/4096%16)

def count (xs : List (ℕ × ℕ × ℕ)) := (xs.map (fun z => small z.1)).sum

theorem digitCount (u v L M : ℕ) (hu : L ≤ u) (hv : M ≤ v) (xs : List (ℕ × ℕ × ℕ))
    (h : separated L M xs = true) : (Nat.digits 2 (nest u v xs)).sum = count xs := by
  induction xs with
  | nil => simp [nest,count]
  | cons z xs ih =>
    obtain ⟨c,i,j⟩ := z
    simp only [separated,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hk : c < 2^(i*u+j*v) := lt_of_lt_of_le h.1.2
      (Nat.pow_le_pow_right (by decide) (by gcongr))
    rw [nest,digits_split_pow (k := i*u+j*v)]
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2^(i*u+j*v)),
      Nat.div_eq_of_lt hk,Nat.zero_add,ih h.2]
    rw [show (Nat.digits 2 c).sum = small c from (pop16_eq c h.1.1).symm]
    rfl

-- Interior blocks and cone cover adapted from @QYshen-0521, PR #203997.
private theorem chamber0 (u v : ℕ) (hu : 6 ≤ u) (hv : 16 ≤ v) :
    Good (9+2^(1*u+4*v)+2^(1*u+5*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,4),(32805,0,1),(32805,1,3),(7290,0,1),(14580,0,1),(7290,1,2),(810,0,1),(2430,0,1),(2430,0,1),(810,1,1),(45,0,1),(180,0,1),(270,0,1),(180,0,1),(45,1,0),(1,0,1),(5,0,1),(10,0,1),(10,0,1),(5,0,1),(1,1,1)]
  have he : (9+2^(1*u+4*v)+2^(1*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 6 16 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side0u (u v : ℕ) (hu : u < 6) (hb : 4 ≤ 1*u+4*v)
    (hc : 1*u+4*v < 1*u+5*v) : Good (9+2^(1*u+4*v)+2^(1*u+5*v)) := by
  exact stripGood 1 1 4 5 [
    (0,21,251240174163226404424844357734560),
    (0,19,204459887643249079742135078048),
    (0,21,209366809000931599234402145602624),
    (0,28,8632546528463467023701064300524591761132608),
    (0,27,224805899178736120416203541988127397710912),
    (1,32,13577824450623427094404579905268635069511003868224)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side0v (u v : ℕ) (hu : u < 16) (hb : 4 ≤ 4*u+1*v)
    (hc : 4*u+1*v < 5*u+1*v) : Good (9+2^(4*u+1*v)+2^(5*u+1*v)) := by
  exact stripGood 4 5 1 1 [
    (0,11,108086391056891904),
    (4,4,2164901),
    (8,4,3247204),
    (12,0,2),
    (16,17,279572847981446871605489799),
    (20,0,3),
    (24,1,132),
    (28,1,132),
    (32,17,239601371715430728469747877),
    (36,1,132),
    (40,71,833353835004695896344294180698047352727504805576312926128722852074794073076748101103570474184486531434192069),
    (44,12,5950562604456023208),
    (48,25,263444413100158767043240870051712243941),
    (52,27,269767079014485820371918610760382267172069),
    (56,15,194988035421714450158758),
    (60,31,282871284644690888662028237632644603250202552581)]
    (by decide +kernel) u v hu hb hc

private theorem cover0 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 1*b ≤ 1*c) (_r : 4*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-4*c
  let v := 1*c-1*b
  have e : b = (1*u+4*v) := by omega
  have f : c = (1*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 6 ≤ u
  · by_cases hv : 16 ≤ v
    · exact chamber0 u v hu hv
    · simpa only [Nat.add_comm (4*v) (1*u), Nat.add_comm (5*v) (1*u)] using
          side0v v u (by omega) (by omega) (by omega)
  · exact side0u u v (by omega) (by omega) (by omega)

private theorem chamber1 (u v : ℕ) (hu : 10 ≤ u) (hv : 6 ≤ v) :
    Good (9+2^(4*u+3*v)+2^(5*u+4*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,4,3),(32805,1,1),(32805,3,2),(7290,1,1),(14580,1,1),(7290,2,1),(810,1,1),(2430,1,1),(2430,1,1),(810,1,0),(45,1,1),(180,1,1),(270,1,1),(180,1,0),(1,0,1),(45,1,0),(5,1,1),(10,1,1),(10,1,1),(5,1,1),(1,1,1)]
  have he : (9+2^(4*u+3*v)+2^(5*u+4*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 10 6 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side1u (u v : ℕ) (hu : u < 10) (hb : 4 ≤ 4*u+3*v)
    (hc : 4*u+3*v < 5*u+4*v) : Good (9+2^(4*u+3*v)+2^(5*u+4*v)) := by
  exact stripGood 4 5 3 4 [
    (0,21,251240175372152151981879490316288),
    (1,18,6389370309376876203941693541),
    (2,15,155990428337440262565956),
    (3,25,263444413100081391325519385321422326946),
    (5,17,239601299043059125135216743),
    (6,10,4648877040997539),
    (7,15,194988035562590385086596),
    (8,23,257269934668048233465287063162228932),
    (10,10,5811165051656325),
    (11,32,15086468514383513994319880604555581887491347749028)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side1v (u v : ℕ) (hu : u < 6) (hb : 4 ≤ 3*u+4*v)
    (hc : 3*u+4*v < 4*u+5*v) : Good (9+2^(3*u+4*v)+2^(4*u+5*v)) := by
  exact stripGood 3 4 4 5 [
    (0,21,251240174163226404424844357734560),
    (0,26,7025184349335503763006288594350604716128),
    (1,21,209366808811925221445833068752962),
    (2,18,6389367947005705810717314178),
    (3,15,194988071456044563438691),
    (3,26,7025184349335503761824509327319039644803)]
    (by decide +kernel) u v hu hb hc

private theorem cover1 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 4*c) (_r : 3*c ≤ 4*b) : Good (9+2^b+2^c) := by
  let u := 4*b-3*c
  let v := 4*c-5*b
  have e : b = (4*u+3*v) := by omega
  have f : c = (5*u+4*v) := by omega
  rw [e,f]
  by_cases hu : 10 ≤ u
  · by_cases hv : 6 ≤ v
    · exact chamber1 u v hu hv
    · simpa only [Nat.add_comm (3*v) (4*u), Nat.add_comm (4*v) (5*u)] using
          side1v v u (by omega) (by omega) (by omega)
  · exact side1u u v (by omega) (by omega) (by omega)

private theorem chamber2 (u v : ℕ) (hu : 13 ≤ u) (hv : 6 ≤ v) :
    Good (9+2^(3*u+2*v)+2^(4*u+3*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,3,2),(32805,1,1),(32805,2,1),(7290,1,1),(14580,1,1),(7290,1,0),(810,1,1),(2430,1,1),(2430,1,0),(45,0,1),(810,1,0),(180,1,1),(270,1,0),(1,0,1),(180,1,0),(5,0,1),(45,1,0),(10,1,1),(10,1,1),(5,1,1),(1,1,1)]
  have he : (9+2^(3*u+2*v)+2^(4*u+3*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 13 6 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side2u (u v : ℕ) (hu : u < 13) (hb : 4 ≤ 3*u+2*v)
    (hc : 3*u+2*v < 4*u+3*v) : Good (9+2^(3*u+2*v)+2^(4*u+3*v)) := by
  exact stripGood 3 4 2 3 [
    (0,21,251240249115447709845483839096832),
    (1,11,111573048832957504),
    (2,27,314728258850233084378671989444255378705474),
    (4,14,6094530189516419009634),
    (5,7,106404351107),
    (6,16,6239617134625194716074115),
    (8,12,5950738561716327556),
    (9,17,239601297926236786323001508),
    (10,15,194988035421851855557765),
    (12,14,7312051329412727249060),
    (13,26,11240294958936806098054590830391569063077),
    (14,14,6093376106928574469286),
    (16,8,5674900888741)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side2v (u v : ℕ) (hu : u < 6) (hb : 4 ≤ 2*u+3*v)
    (hc : 2*u+3*v < 3*u+4*v) : Good (9+2^(2*u+3*v)+2^(3*u+4*v)) := by
  exact stripGood 2 3 3 4 [
    (0,21,251240175372152151981879490316288),
    (0,27,269767079014483344452916219890683844069440),
    (1,23,257269934668049378281402987520822498),
    (2,16,6239619439374152278118530),
    (2,42,15287268145435720649697778213647537869416239775003477425792356450),
    (3,19,204459774230359617170446685284)]
    (by decide +kernel) u v hu hb hc

private theorem cover2 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 4*b ≤ 3*c) (_r : 2*c ≤ 3*b) : Good (9+2^b+2^c) := by
  let u := 3*b-2*c
  let v := 3*c-4*b
  have e : b = (3*u+2*v) := by omega
  have f : c = (4*u+3*v) := by omega
  rw [e,f]
  by_cases hu : 13 ≤ u
  · by_cases hv : 6 ≤ v
    · exact chamber2 u v hu hv
    · simpa only [Nat.add_comm (2*v) (3*u), Nat.add_comm (3*v) (4*u)] using
          side2v v u (by omega) (by omega) (by omega)
  · exact side2u u v (by omega) (by omega) (by omega)

private theorem chamber3 (u v : ℕ) (hu : 10 ≤ u) (hv : 10 ≤ v) :
    Good (9+2^(2*u+3*v)+2^(3*u+5*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,2,3),(32805,1,2),(32805,1,1),(7290,1,2),(14580,1,1),(810,0,1),(7290,1,1),(2430,1,1),(45,0,1),(2430,1,1),(180,0,1),(810,1,0),(1,0,1),(270,1,1),(5,0,1),(180,1,1),(10,0,1),(45,1,1),(10,1,2),(5,1,2),(1,1,1)]
  have he : (9+2^(2*u+3*v)+2^(3*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 10 10 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side3u (u v : ℕ) (hu : u < 10) (hb : 4 ≤ 2*u+3*v)
    (hc : 2*u+3*v < 3*u+5*v) : Good (9+2^(2*u+3*v)+2^(3*u+5*v)) := by
  exact stripGood 2 3 3 5 [
    (0,18,6389369126519803999068230656),
    (0,49,641992430247216809304079034637551233524275811544374811741686442255958740032),
    (1,18,6389367951617426979157084290),
    (1,50,18676143425373579907027578227207817671246520257701761350180229379891747000386),
    (2,19,204459774230360706820797173922),
    (3,26,11240294959015997950254957930932118655140),
    (3,21,209366808811888210827842662076580),
    (4,16,6239617133497097968029894),
    (4,23,214391612223373527887711915687941253),
    (5,22,8039685458376507295823308085400742)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side3v (u v : ℕ) (hu : u < 10) (hb : 4 ≤ 3*u+2*v)
    (hc : 3*u+2*v < 5*u+3*v) : Good (9+2^(3*u+2*v)+2^(5*u+3*v)) := by
  exact stripGood 3 5 2 3 [
    (0,21,251240249115447709845483839096832),
    (1,27,314728258850270258734324084232931610005568),
    (3,15,194989227749680261236837),
    (4,13,152334402674327983172),
    (6,14,6093380859018868822306),
    (7,17,199667748271835564950556805),
    (9,17,239601299120746253333434500),
    (10,18,6389367944698842490182209668),
    (12,21,293113727011588947351598210978948),
    (13,19,204459774230359651255309211812)]
    (by decide +kernel) u v hu hb hc

private theorem cover3 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 3*b ≤ 2*c) (_r : 3*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-3*c
  let v := 2*c-3*b
  have e : b = (2*u+3*v) := by omega
  have f : c = (3*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 10 ≤ u
  · by_cases hv : 10 ≤ v
    · exact chamber3 u v hu hv
    · simpa only [Nat.add_comm (3*v) (2*u), Nat.add_comm (5*v) (3*u)] using
          side3v v u (by omega) (by omega) (by omega)
  · exact side3u u v (by omega) (by omega) (by omega)

private theorem chamber4 (u v : ℕ) (hu : 16 ≤ u) (hv : 1 ≤ v) :
    Good (9+2^(3*u+1*v)+2^(5*u+2*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,3,1),(32805,2,1),(32805,1,0),(7290,2,1),(14580,1,0),(810,1,1),(7290,1,0),(2430,1,0),(45,1,1),(2430,1,0),(180,1,0),(1,0,1),(810,1,0),(270,1,0),(5,1,1),(180,1,0),(10,1,1),(45,1,0),(10,2,1),(5,2,1),(1,1,1)]
  have he : (9+2^(3*u+1*v)+2^(5*u+2*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 1 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side4u (u v : ℕ) (hu : u < 16) (hb : 4 ≤ 3*u+1*v)
    (hc : 3*u+1*v < 5*u+2*v) : Good (9+2^(3*u+1*v)+2^(5*u+2*v)) := by
  exact stripGood 3 5 1 2 [
    (0,14,4874700885509506334720),
    (2,6,2216758336),
    (5,13,190490060940924522661),
    (7,9,145277407403172),
    (10,0,2),
    (12,14,7312051330513277982885),
    (15,2,4228),
    (17,3,135300),
    (20,0,4),
    (22,0,4),
    (25,19,327135639986096430763153236201),
    (27,11,223146097665874119),
    (30,8,6809878501574),
    (32,4,5412005),
    (35,8,6809878501574),
    (37,4,5412005)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side4v (u v : ℕ) (hu : u < 1) (hb : 4 ≤ 1*u+3*v)
    (hc : 1*u+3*v < 2*u+5*v) : Good (9+2^(1*u+3*v)+2^(2*u+5*v)) := by
  exact stripGood 1 2 3 5 [
    (0,18,6389369126519803999068230656)]
    (by decide +kernel) u v hu hb hc

private theorem cover4 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 3*c) (_r : 1*c ≤ 2*b) : Good (9+2^b+2^c) := by
  let u := 2*b-1*c
  let v := 3*c-5*b
  have e : b = (3*u+1*v) := by omega
  have f : c = (5*u+2*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 1 ≤ v
    · exact chamber4 u v hu hv
    · simpa only [Nat.add_comm (1*v) (3*u), Nat.add_comm (2*v) (5*u)] using
          side4v v u (by omega) (by omega) (by omega)
  · exact side4u u v (by omega) (by omega) (by omega)

private theorem chamber5 (u v : ℕ) (hu : 13 ≤ u) (hv : 13 ≤ v) :
    Good (9+2^(1*u+2*v)+2^(2*u+5*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,2),(32805,1,2),(7290,0,1),(32805,1,1),(810,0,1),(14580,1,1),(45,0,1),(2430,0,1),(7290,1,0),(1,0,1),(180,0,1),(2430,1,1),(5,0,1),(270,0,1),(810,1,1),(10,0,1),(180,1,2),(10,0,1),(45,1,2),(5,1,3),(1,1,1)]
  have he : (9+2^(1*u+2*v)+2^(2*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 13 13 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side5u (u v : ℕ) (hu : u < 13) (hb : 4 ≤ 1*u+2*v)
    (hc : 1*u+2*v < 2*u+5*v) : Good (9+2^(1*u+2*v)+2^(2*u+5*v)) := by
  exact stripGood 1 2 2 5 [
    (0,18,6389369346651429371280230400),
    (0,43,597902043021490454381240742674677766133491673649204618741777795072),
    (0,25,219537010916734492557015875761291268160),
    (1,18,6389367948158738366031072320),
    (1,30,10313015586004360460265074739333342496179719268),
    (2,16,6239620700417232314961026),
    (2,35,444918060251430686630244784797863145701825178320905317),
    (2,24,6860531591147952893595698789083123811),
    (3,17,199667750649736199105810628),
    (3,21,209366808811890588728513490194564),
    (4,19,245351735051991039491696627844),
    (4,18,6389367945887687306368913540),
    (4,55,689334123047839347745615515324475951796131905747505319346531529047555523053078319236)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side5v (u v : ℕ) (hu : u < 13) (hb : 4 ≤ 2*u+1*v)
    (hc : 2*u+1*v < 5*u+2*v) : Good (9+2^(2*u+1*v)+2^(5*u+2*v)) := by
  exact stripGood 2 5 1 2 [
    (0,14,4874700885509506334720),
    (2,13,152334404836803020800),
    (4,12,4760450088872022082),
    (6,11,148764065109512292),
    (8,11,148764065110530147),
    (10,23,257269934668123900855359749563256003),
    (12,13,152334402673214361700),
    (14,29,276241488910830944720996426369046210715751619),
    (16,25,219537010916734492561628687752740803751),
    (18,28,7193788773719555852108297372156647982765225),
    (20,31,235726070537242406161884650439267589567016015045),
    (22,56,14037349414792364899547079584789297906061263716050583498498003675560589601696296113349),
    (24,61,471015286398890202141039312726400730916675014380651712521504266118098610008400125915888358661)]
    (by decide +kernel) u v hu hb hc

private theorem cover5 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 2*b ≤ 1*c) (_r : 2*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-2*c
  let v := 1*c-2*b
  have e : b = (1*u+2*v) := by omega
  have f : c = (2*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 13 ≤ u
  · by_cases hv : 13 ≤ v
    · exact chamber5 u v hu hv
    · simpa only [Nat.add_comm (2*v) (1*u), Nat.add_comm (5*v) (2*u)] using
          side5v v u (by omega) (by omega) (by omega)
  · exact side5u u v (by omega) (by omega) (by omega)

private theorem chamber6 (u v : ℕ) (hu : 16 ≤ u) (hv : 1 ≤ v) :
    Good (9+2^(2*u+1*v)+2^(5*u+3*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,2,1),(32805,2,1),(7290,1,1),(32805,1,0),(810,1,1),(14580,1,0),(45,1,1),(2430,1,0),(1,0,1),(7290,1,0),(180,1,1),(2430,1,0),(5,1,1),(270,1,1),(810,1,0),(10,1,1),(180,2,1),(10,1,1),(45,2,1),(5,3,2),(1,1,1)]
  have he : (9+2^(2*u+1*v)+2^(5*u+3*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 1 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side6u (u v : ℕ) (hu : u < 16) (hb : 4 ≤ 2*u+1*v)
    (hc : 2*u+1*v < 5*u+3*v) : Good (9+2^(2*u+1*v)+2^(5*u+3*v)) := by
  exact stripGood 2 5 1 3 [
    (0,18,6389367945814501441465745408),
    (1,11,111573049940183040),
    (3,16,6239617242743433994538050),
    (5,10,4648877037882468),
    (6,11,148764065110560899),
    (8,4,3247203),
    (10,10,5811097400711396),
    (11,3,101475),
    (13,9,181596762346663),
    (15,27,449613127626151729397084155018398872540361),
    (16,9,181596759169253),
    (18,6,5541893317),
    (20,9,217916144621797),
    (21,12,7140675125306925291),
    (23,15,272983252196244842584262),
    (25,2,5285)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side6v (u v : ℕ) (hu : u < 1) (hb : 4 ≤ 1*u+2*v)
    (hc : 1*u+2*v < 3*u+5*v) : Good (9+2^(1*u+2*v)+2^(3*u+5*v)) := by
  exact stripGood 1 3 2 5 [
    (0,18,6389369346651429371280230400)]
    (by decide +kernel) u v hu hb hc

private theorem cover6 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 2*c) (_r : 1*c ≤ 3*b) : Good (9+2^b+2^c) := by
  let u := 3*b-1*c
  let v := 2*c-5*b
  have e : b = (2*u+1*v) := by omega
  have f : c = (5*u+3*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 1 ≤ v
    · exact chamber6 u v hu hv
    · simpa only [Nat.add_comm (1*v) (2*u), Nat.add_comm (3*v) (5*u)] using
          side6v v u (by omega) (by omega) (by omega)
  · exact side6u u v (by omega) (by omega) (by omega)

private theorem chamber7 (u v : ℕ) (hu : 16 ≤ u) (hv : 10 ≤ v) :
    Good (9+2^(1*u+1*v)+2^(3*u+4*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,1),(32805,1,1),(7290,1,1),(810,0,1),(32805,1,0),(45,0,1),(14580,1,0),(1,0,1),(2430,1,1),(180,0,1),(7290,1,0),(5,0,1),(2430,1,1),(270,1,1),(10,0,1),(810,1,1),(180,1,1),(10,1,2),(45,1,1),(5,2,3),(1,1,1)]
  have he : (9+2^(1*u+1*v)+2^(3*u+4*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 10 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side7u (u v : ℕ) (hu : u < 16) (hb : 4 ≤ 1*u+1*v)
    (hc : 1*u+1*v < 3*u+4*v) : Good (9+2^(1*u+1*v)+2^(3*u+4*v)) := by
  exact stripGood 1 3 1 4 [
    (0,18,6389367944697573550579515392),
    (0,26,8430221219202608139786276779773395009536),
    (1,15,155990428339638141782016),
    (2,17,199667750578804401827383360),
    (3,19,245351729113290045993723729986),
    (3,24,8232637909377543470886933122871561346),
    (4,13,152334402673216457828),
    (5,19,245351729076503522736611758179),
    (6,17,239601297963321045788266627),
    (6,13,152334402673214394533),
    (7,15,194988035458035857104036),
    (8,9,145277407400068),
    (9,12,5950603459292175526),
    (9,42,16985853494928578501092885738724483040394310363238613481842415781),
    (10,15,194988035493218105825573),
    (11,18,7667241533674476760918529221)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side7v (u v : ℕ) (hu : u < 10) (hb : 4 ≤ 1*u+1*v)
    (hc : 1*u+1*v < 4*u+3*v) : Good (9+2^(1*u+1*v)+2^(4*u+3*v)) := by
  exact stripGood 1 4 1 3 [
    (0,18,6389367945814501441465745408),
    (1,17,199710249534151387582103552),
    (2,21,251241409685453108042528691652608),
    (3,14,4874772978424314234944),
    (4,20,6542712964303033463755011887170),
    (5,28,8632546528463468266476809098148832927124674),
    (6,38,11339280554246907187645177708581929546463278753778648616037),
    (7,43,380483118286400158392478079062429057639139626885269415418142005347),
    (8,49,408540637430047060466228273720170423733531784319252895345514825590301169795),
    (9,46,10686574988578937477318331657719265216698491389082312460696173522620548)]
    (by decide +kernel) u v hu hb hc

private theorem cover7 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 3*b ≤ 1*c) (_r : 1*c ≤ 4*b) : Good (9+2^b+2^c) := by
  let u := 4*b-1*c
  let v := 1*c-3*b
  have e : b = (1*u+1*v) := by omega
  have f : c = (3*u+4*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 10 ≤ v
    · exact chamber7 u v hu hv
    · simpa only [Nat.add_comm (1*v) (1*u), Nat.add_comm (4*v) (3*u)] using
          side7v v u (by omega) (by omega) (by omega)
  · exact side7u u v (by omega) (by omega) (by omega)

private theorem chamber8 (u v : ℕ) (hu : 16 ≤ u) (hv : 6 ≤ v) :
    Good (9+2^(1*u+1*v)+2^(4*u+5*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,1),(32805,1,1),(7290,1,1),(810,1,1),(45,0,1),(32805,1,0),(1,0,1),(14580,1,1),(2430,1,1),(180,1,1),(5,0,1),(7290,1,1),(2430,1,1),(270,1,1),(10,1,2),(810,1,1),(180,1,1),(10,2,3),(45,1,1),(5,3,4),(1,1,1)]
  have he : (9+2^(1*u+1*v)+2^(4*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 6 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side8u (u v : ℕ) (hu : u < 16) (hb : 4 ≤ 1*u+1*v)
    (hc : 1*u+1*v < 4*u+5*v) : Good (9+2^(1*u+1*v)+2^(4*u+5*v)) := by
  exact stripGood 1 4 1 5 [
    (0,25,307353115891743587357506658244229070848),
    (0,24,6860531591147957614773192632500813824),
    (1,42,16985853494928578499708798145378359148154810122174401183795447808),
    (2,18,6389367945851658371809314880),
    (3,16,6239617169523656166054978),
    (4,18,7667241534790315072248974562),
    (4,21,209366808811888210898211370568805),
    (5,17,199667748271839926289567843),
    (6,15,194988035421817529340035),
    (7,13,190418003342692357252),
    (8,12,5950562604422436004),
    (8,18,6389367944698736902806869157),
    (9,15,194988035421714450191525),
    (10,12,5950562604455992485),
    (11,11,185955081421755621),
    (12,14,7312051331683659847877)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side8v (u v : ℕ) (hu : u < 6) (hb : 4 ≤ 1*u+1*v)
    (hc : 1*u+1*v < 5*u+4*v) : Good (9+2^(1*u+1*v)+2^(5*u+4*v)) := by
  exact stripGood 1 5 1 4 [
    (0,18,6389367944697573550579515392),
    (1,17,199707888386903565507035136),
    (2,18,6389405797417575018621110272),
    (3,18,6389519062732031705063000128),
    (4,20,6542712888708338206037475695682),
    (5,33,337936894722190713474987535458311301796212699663554)]
    (by decide +kernel) u v hu hb hc

private theorem cover8 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 4*b ≤ 1*c) (_r : 1*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-1*c
  let v := 1*c-4*b
  have e : b = (1*u+1*v) := by omega
  have f : c = (4*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 6 ≤ v
    · exact chamber8 u v hu hv
    · simpa only [Nat.add_comm (1*v) (1*u), Nat.add_comm (5*v) (4*u)] using
          side8v v u (by omega) (by omega) (by omega)
  · exact side8u u v (by omega) (by omega) (by omega)

private theorem chamber9 (u v : ℕ) (hu : 16 ≤ u) (hv : 1 ≤ v) :
    Good (9+2^(1*u+0*v)+2^(5*u+1*v)) := by
  refine ⟨5,by decide,le_trans (by decide : 5 ≤ 17) (smallBound _),?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,0),(32805,1,0),(7290,1,0),(810,1,0),(45,1,0),(1,0,1),(32805,1,0),(14580,1,0),(2430,1,0),(180,1,0),(5,1,1),(7290,1,0),(2430,1,0),(270,1,0),(10,2,1),(810,1,0),(180,1,0),(10,3,1),(45,1,0),(5,4,1),(1,1,1)]
  have he : (9+2^(1*u+0*v)+2^(5*u+1*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 1 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side9u (u v : ℕ) (hu : u < 16) (hb : 4 ≤ 1*u+0*v)
    (hc : 1*u+0*v < 5*u+1*v) : Good (9+2^(1*u+0*v)+2^(5*u+1*v)) := by
  exact stripGood 1 5 0 1 [
    (0,11,108086391056891904),
    (5,3,65536),
    (10,17,270799383593676935134183424),
    (15,0,3),
    (20,0,2),
    (25,0,2),
    (30,2,5286),
    (35,0,3),
    (40,0,3),
    (45,0,4),
    (50,0,4),
    (55,1,167),
    (60,1,169),
    (65,1,171),
    (70,1,169),
    (75,16,7487688170210437835726053)]
    (by decide +kernel) u v hu hb hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem side9v (u v : ℕ) (hu : u < 1) (hb : 4 ≤ 0*u+1*v)
    (hc : 0*u+1*v < 1*u+5*v) : Good (9+2^(0*u+1*v)+2^(1*u+5*v)) := by
  exact stripGood 0 1 1 5 [
    (0,25,307353115891743587357506658244229070848)]
    (by decide +kernel) u v hu hb hc

private theorem cover9 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 1*c) (_r : 0*c ≤ 1*b) : Good (9+2^b+2^c) := by
  let u := 1*b-0*c
  let v := 1*c-5*b
  have e : b = (1*u+0*v) := by omega
  have f : c = (5*u+1*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 1 ≤ v
    · exact chamber9 u v hu hv
    · simpa only [Nat.add_comm (0*v) (1*u), Nat.add_comm (1*v) (5*u)] using
          side9v v u (by omega) (by omega) (by omega)
  · exact side9u u v (by omega) (by omega) (by omega)

theorem finish (b c : ℕ) (hb : 4 ≤ b) (hc : b < c) : Good (9+2^b+2^c) := by
  by_cases h0 : 4*c ≤ 5*b
  · exact cover0 b c hb hc (by omega) h0
  by_cases h1 : 3*c ≤ 4*b
  · exact cover1 b c hb hc (by omega) h1
  by_cases h2 : 2*c ≤ 3*b
  · exact cover2 b c hb hc (by omega) h2
  by_cases h3 : 3*c ≤ 5*b
  · exact cover3 b c hb hc (by omega) h3
  by_cases h4 : 1*c ≤ 2*b
  · exact cover4 b c hb hc (by omega) h4
  by_cases h5 : 2*c ≤ 5*b
  · exact cover5 b c hb hc (by omega) h5
  by_cases h6 : 1*c ≤ 3*b
  · exact cover6 b c hb hc (by omega) h6
  by_cases h7 : 1*c ≤ 4*b
  · exact cover7 b c hb hc (by omega) h7
  by_cases h8 : 1*c ≤ 5*b
  · exact cover8 b c hb hc (by omega) h8
  exact cover9 b c hb hc (by omega) (by omega)

/-- Every other admissible base works by 17, and the exceptional base by 18. -/
theorem bounded (y : ℕ) (hm : y % 16 = 9) (hd : (Nat.digits 2 y).sum = 4) : Good y := by
  obtain ⟨b,c,hb,hc,rfl⟩ := decompose hm hd
  exact finish b c hb hc

set_option maxRecDepth 8000 in
/-- The exceptional base really attains the sharp bound. -/
theorem sharp : special % 16 = 9 ∧ (Nat.digits 2 special).sum = 4 ∧
    IsLeast {m : ℕ | 0 < m ∧ Odd (Nat.digits 2 (special^m)).sum} 18 := by
  refine ⟨by decide +kernel, ?_, ⟨⟨by decide, ?_⟩, ?_⟩⟩
  · rw [show special = 9 + 2^106 * 1025 by decide +kernel,
      OMA.R_oeis_a178253_R1.IFam.digits_two_add_pow_of_lt (a := 9) (k := 106)
        (b := 1025) (by decide +kernel) (by decide)]
    decide +kernel
  · exact Nat.odd_iff.mpr (bitOK_eq (by decide +kernel))
  · have even : (List.range 17).all (fun i => bitOK (special^(i+1)) 0) = true := by decide +kernel
    rintro m ⟨hm, ho⟩
    by_contra! hlt
    have h := bitOK_eq (List.all_eq_true.mp even (m-1) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hm] at h
    exact absurd ((Nat.odd_iff.mp ho).symm.trans h) (by decide)

end OdiousNine

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R1.H1 := by
  intro y hm hd
  obtain ⟨m, hm', _, h⟩ := OdiousNine.bounded y hm hd
  exact ⟨m,hm',h⟩
