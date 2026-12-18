import OMAReductions.R_oeis_a192993_R3

/-!
OEIS A192993. Six cuts are impossible.
Credit: @OnyxZeroCool
An odd-width cut expresses N as r² + 10a². For p = 2 or 5, p^(2j) | N
forces p^j | r. This controls the common factors of the two differences
of square roots from each pair of longer cuts.
-/

namespace FiveCuts
open OMA.S_oeis_a192993
open OMA.R_oeis_a192993_R3.SquareCuts

-- The two summands have valuations of opposite parity.
private lemma ramified {p : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (p2 : ¬p^2 ∣ 10)
    (j a b : ℕ) (h : (p^j)^2 ∣ a^2 + 10*b^2) : p^j ∣ a := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j, mul_pow, mul_comm ((p^j)^2)] at h
    have H := (dvd_mul_right (p^2) ((p^j)^2)).trans h
    have d := (dvd_pow_self p (by decide : 2 ≠ 0)).trans H
    have da := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_left p10 (b^2))).mp d)
    have db2 := (Nat.dvd_add_right (pow_dvd_pow_of_dvd da 2)).mp H
    have db : p ∣ b := by
      by_contra hb
      exact p2 ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right 2
        (fun k => hb (hp.dvd_of_dvd_pow k)) db2)
    obtain ⟨u,rfl⟩ := da
    obtain ⟨v,rfl⟩ := db
    rw [show (p*u)^2+10*(p*v)^2=p^2*(u^2+10*v^2) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u v ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos : 0<p^2)).mp h))

-- A small square on the odd-width side supplies the missing p-powers.
private lemma transfer {p m r a x y : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (p2 : ¬p^2 ∣ 10)
    (xy : x < y) (cong : p^m ∣ (y-x)*(y+x))
    (form : ∃ t, r^2+10*a^2=t*10^m+x^2) :
    p^m ∣ 2*r*(y-x) ∨ p^m ∣ 2*r*(y+x) := by
  have P {i : ℕ} (hi : i+i ≤ m) (d : p^i ∣ y-x) (s : p^i ∣ y+x) :
      p^i ∣ 2*r := by
    obtain ⟨t, ht⟩ := form
    have dx : p^i ∣ 2*x := by simpa only [show y+x-(y-x)=2*x by omega] using Nat.dvd_sub s d
    have dt : (p^i)^2 ∣ 10^m := by
      rw [sq, ← pow_add]
      exact (pow_dvd_pow p hi).trans (pow_dvd_pow_of_dvd p10 m)
    apply ramified hp p10 p2 i (2*r) (2*a)
    rw [show (2*r)^2+10*(2*a)^2=4*(r^2+10*a^2) by ring, ht, mul_add,
      show 4*x^2=(2*x)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dt t) 4)
      (pow_dvd_pow_of_dvd dx 2)
  have dn : y-x ≠ 0 := by omega
  have sn : y+x ≠ 0 := by omega
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero dn sn), Nat.factorization_mul dn sn,
    Finsupp.add_apply] at cong
  let i := m - max ((y-x).factorization p) ((y+x).factorization p)
  have e1 : p^i ∣ y-x := (hp.pow_dvd_iff_le_factorization dn).mpr (by dsimp [i]; omega)
  have e2 : p^i ∣ y+x := (hp.pow_dvd_iff_le_factorization sn).mpr (by dsimp [i]; omega)
  have dr := P (by dsimp [i]; omega) e1 e2
  have high : p^(m-i) ∣ y-x ∨ p^(m-i) ∣ y+x := by
    rw [hp.pow_dvd_iff_le_factorization dn, hp.pow_dvd_iff_le_factorization sn]
    dsimp [i]; omega
  have e : p^m = p^i*p^(m-i) := by rw [← pow_add, Nat.add_sub_of_le (by dsimp [i]; omega)]
  rw [e]
  exact high.imp (mul_dvd_mul dr) (mul_dvd_mul dr)

-- Signed congruence argument adapted from RacerOverlap in
-- https://github.com/lefttosolve2/open-math-agents/blob/4c289e058609b68fed08c1cb96709569ec6322af/proofs/oeis-a192993.R1.H1.lean
-- Keep the sum of the two largest roots instead of the coarser double maximum.
def SignEq (m : ℕ) (u v : ℤ) : Prop := u ≡ v [ZMOD (m:ℤ)] ∨ -u ≡ v [ZMOD (m:ℤ)]

theorem toSign {m u v : ℕ} (hv : u  ≤  v) (h : m ∣ v-u ∨ m ∣ v+u) : SignEq m u v := by
  rcases h with h|h
  · left
    apply Int.modEq_iff_dvd.mpr
    rw [← Nat.cast_sub hv]
    exact_mod_cast h
  · right
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast h

theorem diffDvd {m u v : ℕ} (hv : u  ≤  v) (h : (u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v-u := by
  have e := h.dvd
  rw [←Nat.cast_sub hv] at e
  exact_mod_cast e

theorem sumDvd {m u v : ℕ} (h : -(u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v+u := by
  have e := h.dvd
  rw [sub_neg_eq_add] at e
  exact_mod_cast e

theorem limit {m u v : ℕ} (hu : u<v) (h : SignEq m u v) : m ≤ u+v := by
  rcases h with h|h
  · have hd := Nat.le_of_dvd (by omega : 0 < v-u) (diffDvd hu.le h)
    omega
  · have hd := Nat.le_of_dvd (by omega : 0 < v+u) (sumDvd h)
    omega

theorem mix {m n u v : ℕ} (co : m.Coprime n) (hv : u<v)
    (h : ((u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ (u:ℤ) ≡ v [ZMOD (n:ℤ)]) ∨
      (-(u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ -(u:ℤ) ≡ v [ZMOD (n:ℤ)])) : SignEq (m*n) u v := by
  apply toSign hv.le
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (co.mul_dvd_of_dvd_of_dvd (diffDvd hv.le a) (diffDvd hv.le b))
  · exact Or.inr (co.mul_dvd_of_dvd_of_dvd (sumDvd a) (sumDvd b))

theorem negA {m u v w : ℤ} (a : u ≡ v [ZMOD m]) (b : -u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := a.neg.symm.trans b

theorem negB {m u v w : ℤ} (a : -u ≡ v [ZMOD m]) (b : u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := by
  have c := a.neg.symm
  simp only [neg_neg] at c
  exact c.trans b

theorem three {m n x y z : ℕ} (co : m.Coprime n) (xy : x<y) (yz : y<z)
    (ay : SignEq m x y) (by' : SignEq n x y) (az : SignEq m x z) (bz : SignEq n x z) :
    m*n ≤ y+z := by
  have xy' := fun h => (limit xy (mix co xy h)).trans (by omega : x+y ≤ y+z)
  have xz' := fun h => (limit (xy.trans yz) (mix co (xy.trans yz) h)).trans (by omega : x+z ≤ y+z)
  have yz' := fun h => limit yz (mix co yz h)
  rcases ay with a|a <;> rcases by' with b|b <;> rcases az with c|c <;> rcases bz with d|d
    <;> first
    | exact xy' (.inl ⟨a,b⟩)
    | exact xy' (.inr ⟨a,b⟩)
    | exact xz' (.inl ⟨c,d⟩)
    | exact xz' (.inr ⟨c,d⟩)
    | exact yz' (.inl ⟨a.symm.trans c,b.symm.trans d⟩)
    | exact yz' (.inr ⟨negA a c,negB b d⟩)
    | exact yz' (.inr ⟨negB a c,negA b d⟩)


-- Cut infrastructure adapted from our R3 reduction, with local abbreviations
-- for the width and cut predicate. The original implementation uses private lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/259899
-- The two inequalities from the last three suffixes, with integer exponents.
private lemma squeeze {m n l x y z : ℕ} (hm : 0 < m) (mn : m < n) (nl : n < l)
    (xy : x < y) (yz : y < z) (px : ¬10 ∣ x)
    (fy : y^2 < 10^n) (fz : z^2 < 10^l)
    (a : 10^m ∣ y^2-x^2) (b : 10^n ∣ z^2-y^2) : 4*m < 3*l+4 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le mn.le
  have P := product_bound (c:=c) hm xy yz px a (by rwa [← hc])
  rw [← hc] at P
  have f : 10*y^2 < 10^l := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show n+1 ≤ l by omega)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left fy (by decide)).trans_le q
  have lo (i j : ℕ) : 10^(10*i+3*j) ≤ (10^i * 2^j)^10 := by
    rw [pow_add, mul_pow, mul_comm 10 i, pow_mul, pow_mul, ← pow_mul 2, mul_comm j, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  have f1 : 10*m+3*n < 10*(l+1) := by
    apply Nat.lt_of_not_ge
    intro he
    have q := Nat.pow_le_pow_right (by decide : 0<10) he
    rw [mul_comm 10 (l+1), pow_mul] at q
    have r : 10^m * 2^n < 10^(l+1) := by
      rw [pow_succ]
      nlinarith [P.1, sq_nonneg ((3:ℤ)*y-z)]
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left r (by decide : 10 ≠ 0))) (q.trans (lo m n))
  have small : (10^m*2^m)^2 ≤ 256 * 10^(n+l) := by
    calc
      _ ≤ (4*((y+z)*(x+y)))^2 := Nat.pow_le_pow_left P.2 _
      _ ≤ (4*((2*z)*(2*y)))^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) _
      _ = 256*(y^2*z^2) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fy.le fz.le)
  have f2 : 10*m+3*m < 13 + (n+l)*5 := by
    have q : 10^(10*m+3*m) < 10^(13+(n+l)*5) := calc
      _ ≤ (10^m*2^m)^10 := lo m m
      _ = ((10^m*2^m)^2)^5 := by rw [← pow_mul]
      _ ≤ (256*10^(n+l))^5 := Nat.pow_le_pow_left small _
      _ < _ := by
        rw [mul_pow, pow_add 10 13, pow_mul]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    exact lt_of_not_ge fun h => (Nat.not_le_of_lt q) (Nat.pow_le_pow_right (by decide) h)
  omega

private def width (x : ℕ) := (Nat.digits 10 (x^2)).length
private def Cut (N x : ℕ) := 0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(width x) + x^2 = N

private lemma fit (x : ℕ) : x^2 < 10^(width x) :=
  Nat.lt_base_pow_length_digits (by decide)

private lemma residue {N x : ℕ} (hx : Cut N x) : N % 10^(width x) = x^2 := by
  obtain ⟨_, a, _, rfl⟩ := hx
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (fit x)]

private lemma increasing {N x y : ℕ} (hx : Cut N x) (hy : Cut N y) (lt : x < y) :
    width x < width y := by
  have e := Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left lt.le 2)
  change width x ≤ width y at e
  apply lt_of_le_of_ne e
  intro eq
  have t := residue hx
  rw [eq, residue hy] at t
  exact (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne t.symm

private lemma below {N x : ℕ} (hx : Cut N x) : 10^(width x) ≤ N := by
  obtain ⟨_, a, ha, rfl⟩ := hx
  have t : 1 ≤ a^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact le_add_right (by simpa using Nat.mul_le_mul_right (10^(width x)) t)

-- When two widths have equal parity, the next larger square forces a gap.
private lemma jump {N x y L : ℕ} (hx : Cut N x) (hy : Cut N y)
    (low : 10^L ≤ N) (lt : width x < width y) (hp : width x % 2 = width y % 2) :
    L + width x < 2 * width y := by
  let k := (width y - width x)/2
  have eq : width y = 2*k + width x := by dsimp [k]; omega
  obtain ⟨_,a,ha,ea⟩ := hx
  obtain ⟨_,d,hd,ed⟩ := hy
  have xy : x^2 < y^2 := by
    by_contra! h
    have H := Nat.le_length_digits_le 10 _ _ h
    exact (Nat.not_le_of_lt lt) H
  have e : (d * 10^k)^2 * 10^(width x) + y^2 = N := by
    rw [eq,pow_add] at ed
    convert ed using 1
    ring
  have r : d * 10^k < a := by
    by_contra! h
    have t := Nat.mul_le_mul_right (10^(width x)) (Nat.pow_le_pow_left h 2)
    omega
  have top : a^2 < (d * 10^k)^2 + (10^k)^2 := by
    by_contra! h
    have t := Nat.mul_le_mul_right (10^(width x)) h
    rw [add_mul] at t
    have f := fit y
    rw [eq,pow_add,mul_comm 2 k,pow_mul] at f
    omega
  have ltD : d < 10^k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (10^k) h, Nat.pow_le_pow_left (show d*10^k+1 ≤ a by omega) 2]
  by_contra! h
  have z := Nat.pow_le_pow_right (by decide : 0<10) (show 2*k+width y ≤ L by omega)
  rw [pow_add,mul_comm 2 k,pow_mul] at z
  have t := Nat.mul_le_mul_right (10^(width y))
    (show d^2+1 ≤ (10^k)^2 from Nat.pow_lt_pow_left ltD (by decide))
  rw [add_mul,one_mul] at t
  have := fit y
  omega

private lemma width_pos {N x : ℕ} (h : Cut N x) : 0 < width x := by
  by_contra! hz
  have t := fit x
  rw [show width x = 0 by omega, pow_zero] at t
  have := Nat.pow_pos h.1 (n:=2)
  omega

private lemma everyOther {N x y z L : ℕ} (hx : Cut N x) (hy : Cut N y) (hz : Cut N z)
    (low : 10^L ≤ N) (xy : x < y) (yz : y < z) : L + width x < 2 * width z := by
  have i := increasing hx hy xy
  have j := increasing hy hz yz
  by_cases a : width x % 2 = width y % 2
  · have := jump hx hy low i a
    omega
  by_cases b : width x % 2 = width z % 2
  · exact jump hx hz low (i.trans j) b
  have := jump hy hz low j (by omega)
  omega

private lemma divides {N x y : ℕ} (hx : Cut N x) (hy : Cut N y) (lt : x < y) :
    10^(width x) ∣ y^2 - x^2 := by
  have h : y^2 ≡ x^2 [MOD 10^(width x)] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (fit x), ← residue hy,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (increasing hx hy lt).le), residue hx]
  exact h.symm.dvd'

-- If the suffix root ends in 0, the entire number ends in 00. Every other
-- admissible suffix then has a root ending in 0 too. Remove these two digits.
private lemma dropZeros {N x : ℕ} (hx : Cut N x) (h : 10 ∣ x) :
    Cut (N/100) (x/10) ∧ 100 ∣ N := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨hu,a,ha,e⟩ := hx
  have up : 0 < u := by omega
  have len : width (10*u) = 2+width u := by
    unfold width
    rw [mul_pow,Nat.digits_base_pow_mul (by decide : 1<10) (by positivity : 0<u^2)]
    simp
    omega
  rw [len, pow_add, mul_pow] at e
  have eq : N = (a^2 * 10^(width u) + u^2)*100 := by rw [← e]; ring
  rw [eq, Nat.mul_div_left _ (by decide : 0<100), Nat.mul_div_cancel_left _ (by decide : 0<10)]
  exact ⟨⟨up,a,ha,rfl⟩, dvd_mul_left _ _⟩

private lemma ordered {N k : ℕ} (hk : 0 < k) (many : k ≤ ways N) :
    ∃ r : Fin k → ℕ, StrictMono r ∧ ∀ i, Cut N (r i) := by
  classical
  let S : Set (ℕ × ℕ) := {t | 0 < t.1 ∧ 0 < t.2 ∧
    t.1^2 * 10^(width t.2) + t.2^2 = N}
  change k ≤ S.ncard at many
  have inj : Set.InjOn Prod.snd S := by
    rintro ⟨a,x⟩ ⟨_,_,e⟩ ⟨d,y⟩ ⟨_,_,f⟩ eq
    change x = y at eq
    subst y
    have h := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^(width x))
      (Nat.add_right_cancel (e.trans f.symm))
    change a^2=d^2 at h
    have : a = d := by nlinarith
    rw [this]
  have finite := (Set.finite_of_ncard_pos (show S.ncard > 0 by omega)).image Prod.snd
  rw [← inj.ncard_image, Set.ncard_eq_toFinset_card _ finite] at many
  let f := finite.toFinset.orderEmbOfCardLe (show k ≤ finite.toFinset.card from many)
  refine ⟨f, f.strictMono, ?_⟩
  intro i
  have mem : f i ∈ Prod.snd '' S := finite.mem_toFinset.mp
    (Finset.orderEmbOfCardLe_mem _ _ i)
  obtain ⟨⟨a,x⟩,⟨ha,hx,e⟩,eq⟩ := mem
  rw [← eq]
  exact ⟨hx,a,ha,e⟩

-- All three large suffix roots, multiplied by twice the small one, are
-- congruent up to sign for each prime power separately.
private lemma scaled {N r x y p : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (p2 : ¬p^2 ∣ 10)
    (hr : Cut N r) (odd : width r % 2 = 1) (hx : Cut N x) (hy : Cut N y)
    (xy : x < y) : SignEq (p^(width x)) (↑(2*r*x) : ℤ) (↑(2*r*y) : ℤ) := by
  have prod := divides hx hy xy
  rw [Nat.sq_sub_sq, mul_comm] at prod
  let k := width r / 2
  obtain ⟨hrp,b,_,eb⟩ := hr
  have eq : r^2+10*(b*10^k)^2=N := by
    rw [show width r = 2*k+1 by dsimp [k]; omega, pow_succ 10 (2*k), mul_comm 2 k, pow_mul] at eb
    rw [← eb]
    ring
  have E := transfer (r:=r) (a:=b*10^k) hp p10 p2 xy
    ((pow_dvd_pow_of_dvd p10 (width x)).trans prod) ⟨hx.2.choose^2, eq.trans hx.2.choose_spec.2.symm⟩
  rw [Nat.mul_sub, Nat.mul_add] at E
  exact toSign (Nat.mul_le_mul_left _ xy.le) E

private lemma oddBarrier {N r x y z : ℕ}
    (hr : Cut N r) (odd : width r % 2 = 1)
    (hx : Cut N x) (hy : Cut N y) (hz : Cut N z)
    (xy : x < y) (yz : y < z) : 2*width x ≤ width z + width r := by
  have rr : 0 < 2*r := Nat.mul_pos (by decide) hr.1
  have signZ (p : ℕ) (hp : p.Prime) (d : p ∣ 10) (u : ¬p^2 ∣ 10) :=
    scaled hp d u hr odd hx hz (xy.trans yz)
  have signY (p : ℕ) (hp : p.Prime) (d : p ∣ 10) (u : ¬p^2 ∣ 10) :=
    scaled hp d u hr odd hx hy xy
  have key := three (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)
    (Nat.mul_lt_mul_of_pos_left xy rr) (Nat.mul_lt_mul_of_pos_left yz rr)
    (signY 2 (by decide) (by decide) (by decide)) (signY 5 (by decide) (by decide) (by decide))
    (signZ 2 (by decide) (by decide) (by decide)) (signZ 5 (by decide) (by decide) (by decide))
  rw [← mul_pow, ← Nat.mul_add] at key
  have Y : 10*y^2 < 10^(width z) := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show width y + 1 ≤ width z from increasing hy hz yz)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left (fit y) (by decide)).trans_le q
  have top : 4*(y+z)^2 < 10 * 10^(width z) := by
    nlinarith [fit z, sq_nonneg ((3:ℤ)*y-z)]
  have big : 10^(2*width x) < 10^(width z + width r + 1) := calc
    _ = ((2*5)^(width x))^2 := by rw [mul_comm 2, pow_mul]; rfl
    _ ≤ (2*r*(y+z))^2 := Nat.pow_le_pow_left key _
    _ = 4*(y+z)^2*r^2 := by ring
    _ < (10*10^(width z))*10^(width r) :=
      (Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos hr.1)).trans_le (Nat.mul_le_mul_left _ (fit r).le)
    _ = _ := by rw [pow_succ',pow_add,mul_assoc]
  by_contra! h
  exact (not_le_of_gt big) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma noSix (N : ℕ) (r : Fin 6 → ℕ) (inc : StrictMono r)
    (cut : ∀ i, Cut N (r i)) : False := by
  by_cases hp : 10 ∣ r 3
  · have h100 := (dropZeros (cut 3) hp).2
    have div (i : Fin 6) : 10 ∣ r i := by
      have hN : 10 ∣ N := (by decide : 10 ∣ 100).trans h100
      have e := (cut i).2.choose_spec.2
      have d := dvd_mul_of_dvd_right (dvd_pow_self 10 (width_pos (cut i)).ne')
        ((cut i).2.choose^2)
      have dd : 10 ∣ (r i)^2 := (Nat.dvd_add_right d).mp (e.symm ▸ hN)
      have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans dd)
      have h5 := (show Nat.Prime 5 by decide).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans dd)
      omega
    have Npos := lt_of_lt_of_le (by positivity : 0 < 10^(width (r 3))) (below (cut 3))
    exact noSix (N/100) (fun i => r i / 10)
      (by intro i j ij; dsimp; have := inc ij; have := div i; have := div j; omega)
      (fun i => (dropZeros (cut i) (div i)).1)
  have low := below (cut 5)
  have s2 := everyOther (cut 1) (cut 2) (cut 3) low (inc (by decide)) (inc (by decide))
  have small := increasing (cut 0) (cut 1) (inc (by decide))
  have xy : r 3 < r 4 := inc (by decide)
  have yz : r 4 < r 5 := inc (by decide)
  by_cases a : width (r 0) % 2 = 1
  · have := oddBarrier (cut 0) a (cut 3) (cut 4) (cut 5) xy yz
    omega
  by_cases b : width (r 1) % 2 = 1
  · have := oddBarrier (cut 1) b (cut 3) (cut 4) (cut 5) xy yz
    omega
  -- Two even initial widths force the fourth width too far to the left.
  have s1 := jump (cut 0) (cut 1) low small (by omega)
  have positive := width_pos (cut 0)
  have edge := squeeze (width_pos (cut 3)) (increasing (cut 3) (cut 4) xy)
    (increasing (cut 4) (cut 5) yz) xy yz hp (fit _) (fit _)
    (divides (cut 3) (cut 4) xy) (divides (cut 4) (cut 5) yz)
  omega
termination_by N
decreasing_by exact Nat.div_lt_self Npos (by decide)

/-- Every natural number has at most five decimal cuts into two nonzero squares. -/
theorem ways_le_five (N : ℕ) : ways N ≤ 5 := by
  by_contra! h
  obtain ⟨r,inc,cut⟩ := ordered (k:=6) (by decide) h
  exact noSix N r inc cut

end FiveCuts

theorem OMA.solution : OMA.R_oeis_a192993_R3.H4 := by
  intro n _ eq
  have := FiveCuts.ways_le_five n
  omega
