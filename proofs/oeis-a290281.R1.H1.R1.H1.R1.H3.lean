import OMAReductions.R_oeis_a290281_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @William7743
/-
# Six prime factors in the quotient-two case of OEIS A290281

The ratio comparison follows the four-factor argument in the earlier reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb00cb6bdcc9cbf177526b42c837dad2ce459191/reductions/oeis-a290281.R1.H1.R1.lean (via LTS Wiki)

First force the prefix 3,5,c,s with 17 ≤ c < 64 and s ≤ 770.
Write A = 15cs, T = 16(c-1)(s-1), B = lcm(4,c-1,s-1), H = A-1,
x = q-1, y = r-1 and L = lcm(B,x,y). The two final Korselt
divisibilities give x | Ay+H and y | Ax+H. Their product shows
that xy | HL, so W = HL/(xy) divides HB. Put e = (Ax+H)/y.
The equation forces Kx = H(A+e) for K = W + TH - AH.

After cancelling gcd(K,H), we enumerate the possible indices of x.
A residue test modulo three cuts the search further. All 61 prefixes,
their factorizations and every remaining index are checked in the kernel.
-/

namespace SixKorselt

/-- Lowering any of the ordered factors can only increase the product
of their ratios to their predecessors. -/
lemma lower {a b c s q r A B C S Q R : ℕ}
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c)
    (hs : S ≤ s) (hq : Q ≤ q) (hr : R ≤ r) (hA : 0 < A*B*C*S*Q*R)
    (gap : 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) < a*b*c*s*q*r) :
    2*((A-1)*(B-1)*(C-1)*(S-1)*(Q-1)*(R-1)) < A*B*C*S*Q*R := by
  have one {u v : ℕ} (h : u ≤ v) : (u-1)*v ≤ u*(v-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    omega
  have cmp :
      (2*((A-1)*(B-1)*(C-1)*(S-1)*(Q-1)*(R-1)))*(a*b*c*s*q*r) ≤
      (A*B*C*S*Q*R)*(2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1))) := by
    convert Nat.mul_le_mul_left 2
      (Nat.mul_le_mul (Nat.mul_le_mul (one ha) (one hb))
        (Nat.mul_le_mul (Nat.mul_le_mul (one hc) (one hs))
          (Nat.mul_le_mul (one hq) (one hr)))) using 1 <;> ring
  exact Nat.lt_of_mul_lt_mul_right (cmp.trans_lt (Nat.mul_lt_mul_of_pos_left gap hA))

lemma small (p : ℕ) (hp : p.Prime) (h : 3 < p) :
    (5 ≤ p) ∧ (7 < p → 11 ≤ p) ∧ (13 < p → 17 ≤ p) ∧
    (¬ 3 ∣ p-1 → 5 < p → 11 ≤ p) ∧
    (¬ 3 ∣ p-1 → 11 < p → 17 ≤ p) ∧
    (¬ 3 ∣ p-1 → 17 < p → 23 ≤ p) ∧
    (¬ 3 ∣ p-1 → 23 < p → 29 ≤ p) := by
  by_cases hb : 29 ≤ p
  · omega
  interval_cases p <;> revert hp <;> decide

set_option maxHeartbeats 750000 in
lemma bounds {a b c s q r : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hab : a < b) (hbc : b < c) (hcs : c < s) (hsq : s < q) (hqr : q < r)
    (co : ∀ z ∈ [a,b,c,s,q,r], (a*b*c*s*q*r).Coprime (z-1))
    (gap : 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) < a*b*c*s*q*r) :
    a = 3 ∧ b = 5 ∧ 17 ≤ c ∧ c < 64 ∧ s ≤ 770 := by
  have h2 := ha.two_le
  have odd (z : ℕ) (hz : z.Prime) (hz' : 2 < z) : z%2 = 1 :=
    hz.eq_two_or_odd.resolve_left (by omega)
  have ob := odd b hb (by omega)
  have oc := odd c hc (by omega)
  have os := odd s hs (by omega)
  have oq := odd q hq (by omega)
  have or' := odd r hr (by omega)
  have nd (z : ℕ) (hz : z ∈ [a,b,c,s,q,r]) : ¬ a ∣ z-1 :=
    ha.coprime_iff_not_dvd.mp ((co z hz).of_dvd_left ⟨b*c*s*q*r, by ring⟩)
  have na := nd b (by simp)
  have ha3 : 3 ≤ a := by
    by_contra! h
    apply na
    rw [show a = 2 by omega]
    omega
  have a3 : a = 3 := by
    by_contra nz
    have oa := ha.eq_two_or_odd.resolve_left (by omega)
    have c11 := (small c hc (by omega)).2.1 (by omega)
    have q17 := (small q hq (by omega)).2.2.1 (by omega)
    have bad := lower (show 5 ≤ a by omega) (show 7 ≤ b by omega) c11
      (show 13 ≤ s by omega) q17 (show 19 ≤ r by omega) (by decide) gap
    norm_num at bad
  subst a
  have b5 : b = 5 := by
    by_contra nz
    have b11 := (small b hb hab).2.2.2.1 na (by omega)
    have c17 := (small c hc (by omega)).2.2.2.2.1 (nd c (by simp)) (by omega)
    have s23 := (small s hs (by omega)).2.2.2.2.2.1 (nd s (by simp)) (by omega)
    have q29 := (small q hq (by omega)).2.2.2.2.2.2 (nd q (by simp)) (by omega)
    have bad := lower (le_refl 3) b11 c17 s23 q29 (show 31 ≤ r by omega) (by decide) gap
    norm_num at bad
  subst b
  have c11 := (small c hc (by omega)).2.2.2.1 (nd c (by simp)) hbc
  have cne : c ≠ 11 := by
    have h5 : Nat.Coprime 5 (c-1) := (co c (by simp)).of_dvd_left ⟨3*c*s*q*r, by ring⟩
    rintro rfl
    exact (by decide : ¬Nat.Coprime 5 (11-1)) h5
  have c17 := (small c hc (by omega)).2.2.2.2.1 (nd c (by simp)) (by omega)
  refine ⟨rfl,rfl,c17,?_,?_⟩
  · by_contra! h
    have bad := lower (le_refl 3) (le_refl 5) h (show 64 ≤ s by omega)
      (show 64 ≤ q by omega) (show 64 ≤ r by omega) (by decide) gap
    norm_num at bad
  · by_contra! h
    have bad := lower (le_refl 3) (le_refl 5) c17 (show 771 ≤ s by omega)
      (show 771 ≤ q by omega) (show 771 ≤ r by omega) (by decide) gap
    norm_num at bad

/-- The two Korselt divisibilities eliminate the product of the last two
predecessors from a multiple of the least common multiple. -/
lemma eliminate {A T B x y : ℕ}
    (ha : 1 < A) (hx : 0 < x) (hy : 0 < y)
    (h1 : x ∣ A*(x+1)*(y+1)-1) (h2 : y ∣ A*(x+1)*(y+1)-1)
    (heq : A*(x+1)*(y+1) = T*x*y + B.lcm (x.lcm y) + 1) :
    ∃ W, W ∣ (A-1)*B ∧
    ∃ e, 0 < e ∧ e*y = A*x+(A-1) ∧
      (W+T*(A-1)-A*(A-1))*x = (A-1)*(A+e) := by
  let H := A-1
  let L := B.lcm (x.lcm y)
  have ha' : H+1 = A := by omega
  have hsub : A*(x+1)*(y+1)-1 = A*x*y + A*(x+y) + H := by
    apply Nat.sub_eq_of_eq_add
    rw [add_assoc (A*x*y + _), ha']
    ring
  rw [hsub, show A*x*y+A*(x+y)+H = x*(A*y+A)+(A*y+H) by ring,
    Nat.dvd_add_right (dvd_mul_right ..)] at h1
  rw [hsub, show A*x*y+A*(x+y)+H = y*(A*x+A)+(A*x+H) by ring,
    Nat.dvd_add_right (dvd_mul_right ..)] at h2
  obtain ⟨e,he⟩ := h2
  have he' : e*y = A*x+H := (mul_comm ..).trans he.symm
  have ep : 0 < e := by
    by_contra! hn
    rw [show e = 0 by omega, zero_mul] at he'
    have : 0 < A*x := by positivity
    omega
  have hdiv : x*y ∣ H*(A*(x+y)+H) := by
    have hp : x*y ∣ (A*y+H)*(A*x+H) := mul_dvd_mul h1 ⟨e,he⟩
    rw [show (A*y+H)*(A*x+H) = x*y*(A*A)+H*(A*(x+y)+H) by ring,
      Nat.dvd_add_right (dvd_mul_right ..)] at hp
    exact hp
  obtain ⟨K,hk⟩ := hdiv
  have key : K*x = H*(A+e) := by
    apply Nat.eq_of_mul_eq_mul_right hy
    calc
      K*x*y = H*(A*(x+y)+H) := by rw [hk]; ring
      _ = H*(A*y+e*y) := by rw [he']; ring
      _ = H*(A+e)*y := by ring
  have balance : L + T*x*y = A*x*y + (A*(x+y)+H) := by
    rw [← add_assoc, ← hsub, heq]
    change L + T*x*y = T*x*y + L + 1 - 1
    omega
  have hL : x*y ∣ H*L := by
    have hsum : x*y ∣ H*L + x*y*(T*H) := by
      rw [show H*L+x*y*(T*H) = H*(L+T*x*y) by ring, balance, mul_add, hk]
      exact dvd_add (⟨H*A, by ring⟩) (dvd_mul_right ..)
    exact (Nat.dvd_add_left (dvd_mul_right ..)).mp hsum
  obtain ⟨W,hW⟩ := hL
  have hlcm : L ∣ B*(x*y) :=
    Nat.lcm_dvd (dvd_mul_right ..)
      (dvd_mul_of_dvd_right (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)) _)
  have wd : W ∣ H*B := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hx hy)
    rw [← hW, show x*y*(H*B) = H*(B*(x*y)) by ring]
    exact mul_dvd_mul_left _ hlcm
  have plus : W+T*H = A*H+K := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hy)
    calc
      x*y*(W+T*H) = H*(L+T*x*y) := by rw [mul_add H, hW]; ring
      _ = x*y*(A*H+K) := by rw [balance, mul_add H, hk]; ring
  refine ⟨W,wd,e,ep,he',?_⟩
  change (W+T*H-A*H)*x = H*(A+e)
  rw [plus, Nat.add_sub_cancel_left, key]

def span (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f (lo + n) && span lo f n

lemma span_spec {lo n i : ℕ} {f : ℕ → Bool} (h : span lo f n = true)
    (hl : lo ≤ i) (hu : i < lo+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [span, Bool.and_eq_true] at h
    by_cases he : i = lo+n
    · exact he ▸ h.1
    · exact ih h.2 (by omega)

def testPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && span 2 (fun i => !(n % i == 0)) (n.sqrt - 1)

lemma testPrime_spec {n : ℕ} : testPrime n = true ↔ n.Prime := by
  rw [testPrime, Bool.and_eq_true, decide_eq_true_eq, Nat.prime_def_le_sqrt]
  refine and_congr_right fun hn => ⟨fun h i hi hle hd => ?_, fun h => ?_⟩
  · have ht := span_spec (i := i) h hi (by omega)
    simp [Nat.mod_eq_zero_of_dvd hd] at ht
  · suffices ∀ k : ℕ, k < n.sqrt → span 2 (fun i => !(n % i == 0)) k = true from
      this _ (by have : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega); omega)
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      have ne : n%(2+k) ≠ 0 := fun hz => h (2+k) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)
      rw [span, Bool.and_eq_true]
      exact ⟨by simp [ne], ih (by omega)⟩

/-- Visit every divisor of the product of the given prime powers. -/
def walk : List (ℕ × ℕ) → (ℕ → Bool) → Bool
  | [], f => f 1
  | (p,k) :: ps, f =>
    span 0 (fun j => walk ps (fun w => f (p^j * w))) (k+1)

def checkIndex (A T B s H d t i : ℕ) : Bool :=
  let e := d*i-A
  let x := t*i
  let y := (A*x+H)/e
  !((A*x+H)%e == 0) || decide (x < s ∨ y ≤ x ∨
     A*(x+1)*(y+1) ≠ T*x*y+B.lcm (x.lcm y)+1)

def scanW (A T B s W : ℕ) : Bool :=
  let H := A-1
  let K := W + T*H - A*H
  let g := K.gcd H
  let d := K/g
  let lo := A/d + 1
  let hi := (2*A+H/s)/d
  let t := H/g
  decide (W%3 ≠ 2 ∨ K = 0 ∨ H*(2*A+H/s) < K*s) ||
    span (lo/3) (fun j => checkIndex A T B s H d t (t%3 + 3*j)) (hi/3+1-lo/3)

def block (c s : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  let A := 15*c*s
  let T := 16*(c-1)*(s-1)
  let B := (Nat.lcm 4 (c-1)).lcm (s-1)
  (ps.all (fun pe => testPrime pe.1)) &&
    decide ((ps.map (fun pe => pe.1^pe.2)).prod = (A-1)*B) &&
    walk ps (scanW A T B s)

lemma walk_spec (ps : List (ℕ × ℕ)) (f : ℕ → Bool)
    (pr : ps.all (fun pe => testPrime pe.1) = true)
    (hw : walk ps f = true) (w : ℕ)
    (hd : w ∣ (ps.map (fun pe => pe.1^pe.2)).prod) : f w = true := by
  induction ps generalizing w f with
  | nil =>
    have : w = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    subst w
    exact hw
  | cons pe ps ih =>
    obtain ⟨p,k⟩ := pe
    rw [List.all_cons, Bool.and_eq_true, testPrime_spec] at pr
    rw [List.map_cons, List.prod_cons] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow pr.1).mp hu
    rw [walk] at hw
    exact ih (fun z => f (p^j * z)) pr.2 (span_spec hw (Nat.zero_le j) (by omega)) v hv

lemma separate {K H x z : ℕ} (hk : 0 < K) (hz : K*x = H*z) :
    ∃ i, K / K.gcd H * i = z ∧ H / K.gcd H * i = x := by
  let g := K.gcd H
  have hg : 0 < g := Nat.gcd_pos_of_pos_left H hk
  have hk' : 0 < K/g := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _)) hg
  have h : K/g*x = H/g*z := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left K H),
      ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right K H), hz]
  obtain ⟨i,hi⟩ := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    (show K/g ∣ H/g*z from ⟨x,h.symm⟩)
  refine ⟨i, hi.symm, Nat.eq_of_mul_eq_mul_left hk' ?_⟩
  change K/g*(H/g*i) = K/g*x
  rw [h, hi, mul_left_comm]

abbrev Row := ℕ × ℕ × List (ℕ × ℕ)

def runRow (row : Row) : Bool := block row.1 row.2.1 row.2.2

def inside (c s : ℕ) : Bool :=
  decide ((15*c).Coprime (s-1) ∧
    16*(c-1)*(s-1)*s^2 < 15*c*s*(s+1)^2 ∧ s.Prime)

def covers (rs : List Row) : Bool :=
  span 17 (fun c => !decide (c.Prime ∧ Nat.Coprime 15 (c-1)) ||
    span (c+1) (fun s => !inside c s ||
      rs.any (fun r => r.1 == c && r.2.1 == s)) (770-c)) 47

-- Each row contains c, s and a factorization of (15cs - 1) lcm(4,c-1,s-1).
def part1 : List Row := [
  (17, 23, [(11,1),(733,1),(2,7)]),
  (17, 29, [(7,1),(3697,1),(2,5)]),
  (17, 47, [(7,1),(23,1),(107,1),(2,8)]),
  (17, 53, [(13,1),(29,1),(233,1),(2,5)]),
  (17, 59, [(29,1),(3761,1),(2,6)]),
  (17, 83, [(11,1),(13,1),(37,1),(41,1),(2,6)]),
  (17, 89, [(7,1),(11,1),(1621,1),(2,5)]),
  (17, 107, [(19,1),(53,1),(359,1),(2,6)]),
  (17, 113, [(7,1),(14407,1),(2,5)]),
  (17, 149, [(37,1),(157,1),(11,2),(2,5)]),
  (17, 167, [(83,1),(5323,1),(2,7)]),
  (17, 173, [(7,1),(23,1),(43,1),(137,1),(2,5)])]

def part2 : List Row := [
  (17, 179, [(89,1),(11411,1),(2,6)]),
  (17, 197, [(25117,1),(7,2),(2,5)]),
  (17, 227, [(29,1),(113,1),(499,1),(2,6)]),
  (17, 233, [(29,1),(61,1),(487,1),(2,5)])]

def part3 : List Row := [
  (17, 257, [(7,1),(31,1),(151,1),(2,9)])]

def part4 : List Row := [
  (17, 263, [(83,1),(101,1),(131,1),(2,7)]),
  (17, 269, [(67,1),(34297,1),(2,5)]),
  (17, 293, [(73,1),(37357,1),(2,5)])]

def part5 : List Row := [
  (17, 317, [(13,1),(79,1),(3109,1),(2,5)]),
  (17, 347, [(11,1),(173,1),(2011,1),(2,6)]),
  (17, 353, [(11,1),(45007,1),(2,6)]),
  (17, 359, [(179,1),(11443,1),(2,7)]),
  (17, 383, [(7,1),(109,1),(191,1),(2,11)]),
  (17, 389, [(97,1),(49597,1),(2,5)]),
  (17, 419, [(11,1),(19,1),(26711,1),(2,6)]),
  (17, 449, [(7,1),(19,1),(23,1),(131,1),(2,7)]),
  (17, 467, [(7,1),(233,1),(4253,1),(2,6)]),
  (17, 479, [(11,1),(239,1),(347,1),(2,9)]),
  (17, 503, [(251,1),(16033,1),(2,7)]),
  (17, 509, [(7,1),(73,1),(127,2),(2,5)])]

def part6 : List Row := [
  (17, 557, [(47,1),(139,1),(1511,1),(2,5)]),
  (17, 563, [(19,1),(281,1),(1889,1),(2,6)]),
  (17, 569, [(71,1),(72547,1),(2,5)]),
  (17, 587, [(23,1),(293,1),(1627,1),(2,6)]),
  (17, 593, [(37,1),(1543,1),(7,2),(2,5)]),
  (17, 599, [(13,1),(23,1),(61,1),(313,1),(2,7)]),
  (17, 617, [(7,1),(11,1),(97,1),(811,1),(2,5)]),
  (17, 653, [(163,1),(83257,1),(2,5)]),
  (17, 659, [(7,1),(43,1),(47,1),(977,1),(2,6)]),
  (17, 677, [(7,1),(11,1),(19,1),(59,1),(13,2),(2,5)]),
  (17, 683, [(11,1),(31,1),(43541,1),(2,6)]),
  (17, 719, [(7,1),(359,1),(1637,1),(2,8)]),
  (17, 743, [(7,1),(11,1),(53,1),(2153,1),(2,7)])]

def part7 : List Row := [
  (23, 29, [(7,1),(11,1),(41,1),(61,1),(2,4)]),
  (23, 53, [(7,1),(11,1),(13,1),(653,1),(2,4)]),
  (23, 59, [(11,1),(29,1),(10177,1),(2,3)]),
  (23, 83, [(11,1),(41,1),(103,1),(139,1),(2,3)]),
  (23, 89, [(11,1),(19,1),(101,1),(2,7)]),
  (23, 107, [(11,1),(53,1),(18457,1),(2,3)]),
  (23, 113, [(7,1),(443,1),(11,2),(2,7)]),
  (23, 137, [(7,1),(11,1),(17,1),(211,1),(2,8)]),
  (23, 149, [(11,1),(37,1),(71,1),(181,1),(2,4)]),
  (29, 47, [(7,1),(19,1),(23,1),(269,1),(2,4)]),
  (29, 53, [(7,1),(13,1),(11527,1),(2,3)]),
  (29, 83, [(7,1),(41,1),(4513,1),(2,5)]),
  (29, 89, [(7,1),(11,1),(13,1),(1489,1),(2,4)]),
  (47, 53, [(13,1),(23,1),(9341,1),(2,4)]),
  (47, 59, [(7,1),(23,1),(29,1),(2971,1),(2,3)]),
  (53, 59, [(11,1),(29,1),(41,1),(13,2),(2,5)])]

def table : List Row := part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7

set_option maxHeartbeats 3000000 in
lemma complete : covers table = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass1 : part1.all runRow = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass2 : part2.all runRow = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass3 : part3.all runRow = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass4 : part4.all runRow = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass5 : part5.all runRow = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass6 : part6.all runRow = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma pass7 : part7.all runRow = true := by decide +kernel

lemma all_pass : table.all runRow = true := by
  simp only [table, List.all_append, pass1, pass2, pass3, pass4, pass5, pass6, pass7, Bool.and_self]

lemma residues {A H T x y e W K : ℕ}
    (ha : A%3 = 0) (hh : H%3 = 2) (ht : T%3 = 1)
    (hx : x%3 = 1) (hy : y%3 = 1)
    (he : e*y = A*x+H) (hk : K*x = H*(A+e))
    (hs : W + T*H = K + A*H) : W%3 = 2 := by
  have em := congrArg (· % 3) he
  rw [Nat.mul_mod, hy, mul_one, Nat.mod_mod, Nat.add_mod, Nat.mul_mod, ha, hh] at em
  have km := congrArg (· % 3) hk
  rw [Nat.mul_mod, hx, mul_one, Nat.mod_mod, Nat.mul_mod, hh, Nat.add_mod, ha] at km
  have wm := congrArg (· % 3) hs
  rw [Nat.add_mod, Nat.add_mod K, Nat.mul_mod T, Nat.mul_mod A, ht, hh, ha] at wm
  omega

lemma scan_sound {A T B s x y W e : ℕ}
    (ha : 1 < A) (hs : 0 < s) (hsx : s ≤ x) (hxy : x < y)
    (am : A%3 = 0) (tm : T%3 = 1) (xm : x%3 = 1) (ym : y%3 = 1)
    (ep : 0 < e) (he : e*y = A*x+(A-1))
    (hkey : (W+T*(A-1)-A*(A-1))*x = (A-1)*(A+e))
    (pass : scanW A T B s W = true) :
    A*(x+1)*(y+1) ≠ T*x*y+B.lcm (x.lcm y)+1 := by
  let H := A-1
  let K := W+T*H-A*H
  let g := K.gcd H
  let d := K/g
  let t := H/g
  have hh : 0 < H := by omega
  have hk : 0 < K := by
    have h : K*x = H*(A+e) := hkey
    by_contra! hh'
    rw [show K = 0 by omega, zero_mul] at h
    have : 0 < H*(A+e) := by positivity
    omega
  have wm : W%3 = 2 := residues am (show H%3 = 2 by omega) tm xm ym he hkey
    (show W+T*H = K+A*H by omega)
  have bound : e ≤ A+H/s := by
    have hd : (e-A)*s ≤ H := by
      calc
        _ ≤ (e-A)*y := Nat.mul_le_mul_left _ (by omega)
        _ = e*y-A*y := Nat.sub_mul _ _ _
        _ ≤ H := by have := Nat.mul_le_mul_left A hxy.le; omega
    have := (Nat.le_div_iff_mul_le hs).mpr hd
    omega
  have small : K*s ≤ H*(2*A+H/s) := by
    calc
      _ ≤ K*x := Nat.mul_le_mul_left _ hsx
      _ = H*(A+e) := hkey
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨i,hi,hi'⟩ := separate hk hkey
  change d*i = A+e at hi
  change t*i = x at hi'
  have dp : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hi
    omega
  have hl : A/d < i := (Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm, hi]; omega)
  have hu : i ≤ (2*A+H/s)/d := (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm, hi]; omega)
  have im : t%3 + 3*(i/3) = i := by
    rw [← hi', Nat.mul_mod] at xm
    have ht : t%3 = i%3 := by
      have eq : ∀ a b : Fin 3, a.val*b.val%3 = 1 → a.val = b.val := by decide
      exact eq ⟨_,Nat.mod_lt t (by decide)⟩ ⟨_,Nat.mod_lt i (by decide)⟩ xm
    omega
  change (decide (W%3 ≠ 2 ∨ K = 0 ∨ H*(2*A+H/s) < K*s) ||
    span ((A/d+1)/3) (fun j => checkIndex A T B s H d t (t%3 + 3*j))
    ((2*A+H/s)/d/3+1-(A/d+1)/3)) = true at pass
  rw [Bool.or_eq_true, decide_eq_true_eq] at pass
  rcases pass with bad | pass
  · omega
  have hf := span_spec (i := i/3) pass (by omega) (by omega)
  change checkIndex A T B s H d t (t%3 + 3*(i/3)) = true at hf
  have rem : (A*x+H)%e = 0 := Nat.mod_eq_zero_of_dvd ⟨y, he.symm⟩
  have quo : (A*x+H)/e = y := by rw [← he, Nat.mul_div_cancel_left _ ep]
  rw [im] at hf
  simp only [checkIndex, hi, hi', Nat.add_sub_cancel_left, rem, quo, beq_self_eq_true,
    Bool.not_true, Bool.false_or, decide_eq_true_eq] at hf
  exact (hf.resolve_left (not_lt.mpr hsx)).resolve_left (not_le.mpr hxy)

lemma in_table {c s : ℕ} (hc : c.Prime) (hs : s.Prime) (hl : 17 ≤ c)
    (hu : c < 64) (hcs : c < s) (hb : s ≤ 770)
    (gc : Nat.Coprime 15 (c-1)) (gs : (15*c).Coprime (s-1))
    (rate : 16*(c-1)*(s-1)*s^2 < 15*c*s*(s+1)^2) :
    ∃ ps, block c s ps = true := by
  have htab := complete
  unfold covers at htab
  have cc := span_spec (i := c) htab hl (by omega)
  have ok : inside c s = true := by
    unfold inside
    exact decide_eq_true ⟨gs, rate, hs⟩
  have yes : decide (c.Prime ∧ Nat.Coprime 15 (c-1)) = true := decide_eq_true ⟨hc,gc⟩
  rw [yes, Bool.not_true, Bool.false_or] at cc
  have ss := span_spec (i := s) cc hcs (by omega)
  simp only [ok, Bool.not_true, Bool.false_or, List.any_eq_true] at ss
  obtain ⟨⟨c',s',ps⟩,hm,h⟩ := ss
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨ps, List.all_eq_true.mp all_pass _ hm⟩

lemma mod_three {z : ℕ} (hp : z.Prime) (hz : 3 < z)
    (hc : Nat.Coprime 3 (z-1)) : (z-1)%3 = 1 := by
  have hn := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hc
  have hn' : ¬ 3 ∣ z := fun hd => (show Nat.Prime 3 by decide).ne_one
    ((Nat.dvd_prime hp).mp hd |>.resolve_right (by omega))
  omega

lemma exclusion {c s x y : ℕ} (hc : c.Prime) (hs : s.Prime) (hl : 17 ≤ c)
    (hu : c < 64) (hcs : c < s) (hb : s ≤ 770)
    (gc : Nat.Coprime 15 (c-1)) (gs : (15*c).Coprime (s-1))
    (rate : 16*(c-1)*(s-1)*s^2 < 15*c*s*(s+1)^2)
    (hsx : s ≤ x) (hxy : x < y) (xm : x%3 = 1) (ym : y%3 = 1)
    (h1 : x ∣ 15*c*s*(x+1)*(y+1)-1) (h2 : y ∣ 15*c*s*(x+1)*(y+1)-1) :
    15*c*s*(x+1)*(y+1) ≠ 16*(c-1)*(s-1)*x*y +
      ((Nat.lcm 4 (c-1)).lcm (s-1)).lcm (x.lcm y) + 1 := by
  intro heq
  have cm := mod_three hc (by omega) (gc.of_dvd_left (by decide : 3 ∣ 15))
  have sm := mod_three hs (by omega) (gs.of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 15) c))
  have tm : 16*(c-1)*(s-1)%3 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod 16, cm, sm]
  have am : 15*c*s%3 = 0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 15) c) s)
  obtain ⟨ps,hps⟩ := in_table hc hs hl hu hcs hb gc gs rate
  have ha : 1 < 15*c*s := by
    exact lt_of_lt_of_le (by decide : 1 < 15*1*1)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc.pos) hs.pos)
  obtain ⟨W,hw,e,ep,he,hkey⟩ := eliminate ha (by omega) (by omega) h1 h2 heq
  simp only [block, Bool.and_eq_true, decide_eq_true_eq] at hps
  have good := walk_spec ps _ hps.1.1 hps.2 W (by rw [hps.1.2]; exact hw)
  exact scan_sound ha (by omega) hsx hxy am tm xm ym ep he hkey good heq

end SixKorselt

theorem OMA.solution : OMA.R_oeis_a290281_R1_H1_R1_H1_R1.H3 := by
  intro a b c s q r ha hb hc hs hq hr hab hbc hcs hsq hqr korselt eqn
  let n := a*b*c*s*q*r
  have gap : 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) < a*b*c*s*q*r := by omega
  have spos : 0 < s := hs.pos
  have cpos : 0 < c := hc.pos
  have pos : 1 ≤ n := by unfold n; omega
  have cop : ∀ z ∈ [a,b,c,s,q,r], n.Coprime (z-1) := by
    intro z hz
    apply Nat.Coprime.of_dvd_right (korselt z hz)
    change n.Coprime (n-1)
    apply Nat.coprime_of_dvd
    intro k hk hd hd'
    exact hk.ne_one (Nat.dvd_one.mp (by
      have h := Nat.dvd_sub hd hd'
      rwa [show n-(n-1) = 1 by omega] at h))
  obtain ⟨rfl,rfl,hl,hu,hbnd⟩ := SixKorselt.bounds ha hb hc hs hq hr hab hbc hcs hsq hqr cop gap
  have gc : Nat.Coprime 15 (c-1) := (cop c (by simp)).of_dvd_left
    ⟨c*s*q*r, by dsimp [n]; ring⟩
  have gs : (15*c).Coprime (s-1) := (cop s (by simp)).of_dvd_left
    ⟨s*q*r, by dsimp [n]; ring⟩
  have md (z : ℕ) (hz : z.Prime) (hz' : 3 < z) (hzl : z ∈ [3,5,c,s,q,r]) : (z-1)%3 = 1 :=
    SixKorselt.mod_three hz hz' ((cop z hzl).of_dvd_left
      ⟨5*c*s*q*r, by dsimp [n]; ring⟩)
  have rate : 16*(c-1)*(s-1)*s^2 < 15*c*s*(s+1)^2 := by
    have h := SixKorselt.lower (le_refl 3) (le_refl 5) (le_refl c) (le_refl s)
      (show s+1 ≤ q by omega) (show s+1 ≤ r by omega) (by positivity) gap
    simp only [Nat.add_sub_cancel] at h
    norm_num at h
    convert h using 1 <;> ring
  have kq := korselt q (by simp)
  have kr := korselt r (by simp)
  have eq' : 15*c*s*q*r = 16*(c-1)*(s-1)*(q-1)*(r-1) +
      ((Nat.lcm 4 (c-1)).lcm (s-1)).lcm ((q-1).lcm (r-1)) + 1 := by
    change 15*c*s*q*r = 2*(8*(c-1)*(s-1)*(q-1)*(r-1)) +
      ((Nat.lcm 4 (c-1)).lcm (s-1)).lcm ((q-1).lcm (r-1)) + 1 at eqn
    convert eqn using 1
    ring
  apply SixKorselt.exclusion hc hs hl hu hcs hbnd gc gs rate
    (show s ≤ q-1 by omega) (show q-1 < r-1 by omega)
    (md q hq (by omega) (by simp)) (md r hr (by omega) (by simp))
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact kq
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact kr
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact eq'
