import OMAReductions.R_oeis_a385678_R1

/-!
# Finite totient polynomial certificates for OEIS A385678

Credit: @Cameron-Lyons. Reduction by @vmancier.
The proposed primes come from Zhi-Wei Sun’s table at
https://oeis.org/A385678/b385678.txt . Only existence is required.
This proves the registered range 11 ≤ n ≤ 100.

Each certificate gives a prime and two polynomials. The first polynomial
estimates quotients during reduction. The second is a candidate inverse
of the product of the Frobenius differences. Their construction is
untrusted. Integer evaluations at a large base certify each multiplication
in the quotient. The final value must equal one. A common root of any
listed difference and the original polynomial would make it zero.
-/

namespace DigitPoly

open Polynomial

-- Integers represent nonnegative polynomials evaluated at B. Each slot
-- has 128 bits. Failures are represented by zero.
def B : ℕ := 2^128

def mask (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => B * mask m k + m

def clip (x : ℕ) : ℕ := x &&& mask 4095 128

def carry (p x : ℕ) : ℕ :=
  (x * ((2^68+p-1)/p) / 2^68) &&& mask (2^60-1) 256

def reduce (p x : ℕ) : ℕ := x - p * carry p x

-- The quotient estimate is only a hint. Its accuracy is never assumed.
def estimate (p g w h : ℕ) : ℕ := clip (reduce p (h * g / w))

def mm (p f g w a b : ℕ) : ℕ :=
  let h := a*b
  let v := reduce p (h + estimate p g w h * f)
  if v == clip v then v else 0

def raise (p f g w a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, e =>
    if e == 1 then a else
    let y := raise p f g w a k (e/2)
    let z := mm p f g w y y
    if e%2 == 1 then mm p f g w z a else z

-- Multiply all Frobenius differences by a proposed inverse of their product.
def checkAll (p f g w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | m+1, y, s =>
    let u := raise p f g w y 12 p
    if u == 0 then 0 else
    checkAll p f g w m u (mm p f g w s (u + (p-1)*B))

def verify (n p f g inv : ℕ) : ℕ :=
  checkAll p f g (B^(2*(n-1))) ((n-1)/2) B (clip inv)


-- A bound on evaluation at one suffices to exclude carries in every coefficient.
theorem peel (f : ℕ[X]) (b : ℕ) :
    f.eval b = b * f.divX.eval b + f.coeff 0 := by
  simpa only [eval_add, eval_mul, eval_C, eval_X] using
    congrArg (Polynomial.eval b) (X_mul_divX_add f).symm

theorem recover (f : ℕ[X]) (hf : f.eval 1 < B) (i : ℕ) :
    f.eval B / B^i % B = f.coeff i := by
  have ht := peel f 1
  rw [one_mul] at ht
  have h0 : f.coeff 0 < B := by omega
  induction i generalizing f with
  | zero => rw [pow_zero, Nat.div_one, peel, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have hB : B > 0 := by decide
    have hd : f.divX.eval 1 < B := by omega
    have ht' := peel f.divX 1
    rw [one_mul] at ht'
    rw [pow_succ', ← Nat.div_div_eq_div_mul, peel, Nat.mul_add_div hB,
      Nat.div_eq_of_lt h0, add_zero]
    exact (ih f.divX hd ht' (by omega)).trans coeff_divX

theorem unique (f g : ℕ[X]) (hf : f.eval 1 < B) (hg : g.eval 1 < B)
    (eq : f.eval B = g.eval B) : f = g := by
  ext i
  rw [← recover f hf i, ← recover g hg i, eq]

theorem clipped (k m x : ℕ) (hm : m < B) :
    ∃ f : ℕ[X], f.eval B = (x &&& mask m k) ∧ f.eval 1 ≤ k * m := by
  induction k generalizing x with
  | zero => exact ⟨0, by simp [mask], by simp⟩
  | succ k ih =>
    obtain ⟨f,hf,hb⟩ := ih (x/B)
    let a := (x%B) &&& m
    have ha : a ≤ m := Nat.and_le_right
    have hB : 0 < B := by decide
    refine ⟨X * f + C a, ?_, ?_⟩
    · have h := Nat.div_add_mod (x &&& mask m (k+1)) B
      have hd : (x &&& mask m (k+1)) / B = x/B &&& mask m k := by
        rw [mask, show (x &&& (B * mask m k + m)) / B =
          (x/B &&& ((B * mask m k + m) / B)) from Nat.and_div_two_pow,
          Nat.mul_add_div hB, Nat.div_eq_of_lt hm, add_zero]
      have he : (x &&& mask m (k+1)) % B = a := by
        rw [mask, show (x &&& (B * mask m k + m)) % B =
          (x%B &&& ((B * mask m k + m) % B)) from Nat.and_mod_two_pow,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      rw [hd, he] at h
      rw [eval_add, eval_mul, eval_X, hf, eval_C]
      exact h
    · rw [eval_add, eval_mul, eval_X, one_mul, eval_C, Nat.succ_mul]
      exact Nat.add_le_add hb ha

variable {R : Type} [CommRing R]

def Rep (t : R) (x : ℕ) (v : R) (L : ℕ) : Prop :=
  ∃ f : ℕ[X], f.eval B = x ∧ f.eval 1 ≤ L ∧ f.eval₂ (Nat.castRingHom R) t = v

variable {t : R} {v w : R} {x y l k : ℕ}

theorem Rep.weaken (h : Rep t x v l) (hle : l ≤ k) : Rep t x v k := by
  obtain ⟨f,r,s,u⟩ := h
  exact ⟨f,r,s.trans hle,u⟩

theorem Rep.eq (h : Rep t x v l) (h' : Rep t x w k) (hl : l < B) (hk : k < B) :
    v = w := by
  obtain ⟨f,a,b,c⟩ := h
  obtain ⟨g,d,e,j⟩ := h'
  have hfg := unique f g (b.trans_lt hl) (e.trans_lt hk) (a.trans d.symm)
  subst g
  exact c.symm.trans j

theorem Rep.add (h : Rep t x v l) (h' : Rep t y w k) : Rep t (x+y) (v+w) (l+k) := by
  obtain ⟨f,a,b,c⟩ := h
  obtain ⟨g,d,e,j⟩ := h'
  exact ⟨f+g, by rw [eval_add,a,d], by rw [eval_add]; exact Nat.add_le_add b e,
    by rw [eval₂_add,c,j]⟩

theorem Rep.mul (h : Rep t x v l) (h' : Rep t y w k) : Rep t (x*y) (v*w) (l*k) := by
  obtain ⟨f,a,b,c⟩ := h
  obtain ⟨g,d,e,j⟩ := h'
  exact ⟨f*g, by rw [eval_mul,a,d], by rw [eval_mul]; exact Nat.mul_le_mul b e,
    by rw [eval₂_mul,c,j]⟩

theorem repC (t : R) (n : ℕ) : Rep t n (n : R) n :=
  ⟨C n, eval_C, eval_C.le, eval₂_C ..⟩

theorem repX (t : R) : Rep t B t 1 :=
  ⟨X, eval_X, eval_X.le, eval₂_X ..⟩

theorem repClip (t : R) (x : ℕ) : ∃ v : R, Rep t (clip x) v 524288 := by
  obtain ⟨f,a,b⟩ := clipped 128 4095 x (by decide)
  exact ⟨_, f, a, b.trans (by decide), rfl⟩


variable {R : Type} [CommRing R] {t a b : R}
variable {p f g w x y : ℕ}

-- No correctness assumption is made about reciprocal multiplication or
-- polynomial division. The two numerical hints give candidate quotients.
-- A nonzero output certifies a carry-free polynomial identity.
theorem mm_ne (h : mm p f g w x y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  have : x * y ≠ 0 := by
    intro hx
    simp [mm, hx, estimate, reduce, carry, clip] at h
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩

theorem mm_ok (hp : p ≤ 4096) (hz : (p : R) = 0)
    (hf : Rep t f 0 524288)
    (ha : Rep t x a 1048576) (hb : Rep t y b 1048576)
    (hne : mm p f g w x y ≠ 0) :
    Rep t (mm p f g w x y) (a*b) 524288 := by
  let h := x*y
  let q := estimate p g w h
  let s := h + q*f
  let v := reduce p s
  have hr : mm p f g w x y = if v == clip v then v else 0 := rfl
  rw [hr] at hne ⊢
  by_cases hc : v = clip v
  · rw [if_pos (beq_iff_eq.mpr hc)] at hne ⊢
    obtain ⟨u,hu⟩ : ∃ u : R, Rep t q u 524288 :=
      repClip t (reduce p (h * g / w))
    obtain ⟨z,hv⟩ := repClip t v
    rw [← hc] at hv
    have hs : Rep t s (a*b) (1048576*1048576+524288*524288) := by
      have e := (ha.mul hb).add (hu.mul hf)
      rw [mul_zero, add_zero] at e
      exact e
    obtain ⟨k,hk,hkl⟩ := clipped 256 (2^60-1) (s * ((2^68+p-1)/p) / 2^68) (by decide)
    have hcarry : Rep t (carry p s) (k.eval₂ (Nat.castRingHom R) t) (256*(2^60-1)) :=
      ⟨k,hk,hkl,rfl⟩
    have hc' := hv.add (((repC t p).weaken hp).mul hcarry)
    have he : v + p*carry p s = s := by
      change s - p*carry p s ≠ 0 at hne
      change s - p*carry p s + p*carry p s = s
      omega
    rw [he,hz,zero_mul,add_zero] at hc'
    have heq := hc'.eq hs (by decide) (by decide)
    rwa [← heq]
  · rw [if_neg (by simpa using hc)] at hne
    contradiction

theorem raise_ok (hp : p ≤ 4096) (hz : (p : R) = 0)
    (hf : Rep t f 0 524288) (ha : Rep t x a 524288)
    (k e : ℕ) (hne : raise p f g w x k e ≠ 0) :
    Rep t (raise p f g w x k e) (a^e) 524288 := by
  induction k generalizing e with
  | zero => simp [raise] at hne
  | succ k ih =>
    by_cases he : e = 1
    · subst e
      simpa [raise] using ha
    simp only [raise, beq_iff_eq, he, ↓reduceIte] at hne ⊢
    let r := raise p f g w x k (e / 2)
    let z := mm p f g w r r
    have hsq (hn : z ≠ 0) : Rep t z (a^(e/2+e/2)) 524288 := by
      have hu := (ih (e/2) (mm_ne hn).1).weaken (show 524288 ≤ 1048576 by decide)
      rw [pow_add]
      exact mm_ok hp hz hf hu hu hn
    by_cases ho : e%2 = 1
    · rw [if_pos ho] at hne ⊢
      have hv := hsq (mm_ne hne).1
      have hy := mm_ok hp hz hf (hv.weaken (by decide)) (ha.weaken (by decide)) hne
      rw [← pow_succ, show e / 2 + e / 2 + 1 = e by omega] at hy
      exact hy
    · rw [if_neg ho] at hne ⊢
      have hv := hsq hne
      rw [show e / 2 + e / 2 = e by omega] at hv
      exact hv


variable {R : Type} [CommRing R] {t z : R} {p f g w y s : ℕ}

theorem seed_ne (m : ℕ) (h : checkAll p f g w m y s = 1) : s ≠ 0 := by
  induction m generalizing y s with
  | zero =>
    change s = 1 at h
    omega
  | succ m ih =>
    rw [checkAll] at h
    split at h
    · contradiction
    · exact (mm_ne (ih h)).1

-- In any ring with p = 0, a common root of the input polynomial and
-- one listed Frobenius difference would force the ring to be trivial.
theorem checkAll_ok (hp : 0 < p) (hl : p ≤ 4096) (hz : (p : R) = 0)
    (hf : Rep t f 0 524288) (n m : ℕ)
    (hy : Rep t y (t^(p^n)) 524288) (hs : Rep t s z 524288)
    (good : checkAll p f g w m y s = 1) :
    (z = 0 → (1:R) = 0) ∧
    ∀ i : ℕ, n < i → i ≤ n + m → t^(p^i) = t → (1:R) = 0 := by
  induction m generalizing n y s z with
  | zero =>
    change s = 1 at good
    subst s
    have he := hs.eq (repC t 1) (by decide) (by decide)
    rw [Nat.cast_one] at he
    exact ⟨he.symm.trans, fun i h h' => by omega⟩
  | succ m ih =>
    rw [checkAll] at good
    split at good
    · contradiction
    rename_i hu
    have hn : raise p f g w y 12 p ≠ 0 := by simpa using hu
    have hy' := raise_ok hl hz hf hy 12 p hn
    rw [← pow_mul, ← pow_succ] at hy'
    have hd := hy'.add (((repC t (p-1)).weaken (show p-1 ≤ 4096 by omega)).mul (repX t))
    rw [Nat.cast_sub hp, hz, Nat.cast_one, zero_sub, neg_one_mul, ← sub_eq_add_neg] at hd
    have hs' := mm_ok hl hz hf (hs.weaken (by decide)) (hd.weaken (by decide)) (seed_ne m good)
    have recH := ih (n+1) hy' hs' good
    constructor
    · intro h
      exact recH.1 (by rw [h,zero_mul])
    · intro i hi hle hroot
      by_cases e : i = n+1
      · subst i
        exact recH.1 (by rw [hroot,sub_self,mul_zero])
      exact recH.2 i (by omega) (by omega) hroot

noncomputable def series (a : ℕ → ℕ) (p n : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Icc 1 n, C (a k : ZMod p) * X^(n-k)

def code (a : ℕ → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => B * code a p n + (p - a (n+1) % p)

theorem series_next (a : ℕ → ℕ) (p n : ℕ) :
    series a p (n+1) = X * series a p n + C (a (n+1) : ZMod p) := by
  rw [series,series,Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),
    Nat.sub_self,pow_zero,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_Icc.mp hi).2
  rw [show n+1-i = n-i+1 by omega,pow_succ']
  ring

theorem repCode (a : ℕ → ℕ) (hp : 0 < p) (hz : (p : R) = 0)
    (j : (ZMod p)[X] →+* R) (n : ℕ) :
    Rep (j X) (code a p n) (-j (series a p n)) (n*p) := by
  induction n with
  | zero =>
    simpa [series,code] using repC (j X) 0
  | succ n ih =>
    let c := a (n+1)
    have he : ((c%p : ℕ) : R) = (c : R) := by
      have h := congrArg (fun u : ℕ => (u : R)) (Nat.mod_add_div c p)
      simpa [hz] using h
    have hd := (repC (j X) (p-c%p)).weaken (Nat.sub_le p (c%p))
    rw [Nat.cast_sub (Nat.mod_lt c hp).le, hz, he, zero_sub] at hd
    rw [code,series_next,map_add,map_mul,neg_add, Nat.succ_mul, ← one_mul (n*p)]
    rw [← mul_neg]
    simp only [map_natCast]
    exact ((repX (j X)).mul ih).add hd

theorem frob (a : ℕ → ℕ) {n inv : ℕ} (hn : n ≤ 128)
    (hp : 0 < p) (hl : p ≤ 4096)
    (ok : verify n p (code a p n) g inv = 1) :
    ∀ i : ℕ, 1 ≤ i → i ≤ (n-1)/2 → IsCoprime (series a p n) (X^(p^i)-X) := by
  intro i hi hu
  let I : Ideal (ZMod p)[X] := Ideal.span {series a p n,X^(p^i)-X}
  let j := Ideal.Quotient.mk I
  have hf0 : j (series a p n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hg0 : j (X^(p^i)-X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub,map_pow,sub_eq_zero] at hg0
  have hz : (p : (ZMod p)[X] ⧸ I) = 0 := by
    have he := congrArg (fun x : ZMod p => j (C x)) (ZMod.natCast_self p)
    simpa only [map_natCast,map_zero] using he
  have hf := (repCode a hp hz j n).weaken (show n*p ≤ 524288 from Nat.mul_le_mul hn hl)
  rw [hf0,neg_zero] at hf
  have hx : Rep (j X) B ((j X)^(p^0)) 524288 := by
    rw [pow_zero,pow_one]
    exact (repX _).weaken (by decide)
  obtain ⟨v,hv⟩ := repClip (j X) inv
  have h1 := (checkAll_ok hp hl hz hf 0 ((n-1)/2) hx hv ok).2 i hi (by omega) hg0
  have hmem : (1 : (ZMod p)[X]) ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((map_one j).trans h1)
  exact Ideal.mem_span_pair.mp hmem


-- Each hint lists its coefficients in base 4096, constant term first.
-- Its only role is to speed up the arithmetic checked below.
def unpack : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => B * unpack k (x/4096) + x%4096


def Row (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≤ n^2 - 2*n + 4 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ (n-1)/2 →
      IsCoprime (series Nat.totient p n) (X^(p^k)-X)

theorem certify (n p g i : ℕ) (hn : n ≤ 128) (hp : p.Prime)
    (hl : p ≤ 4096) (hu : p ≤ n^2 - 2*n + 4)
    (ok : verify n p (code Nat.totient p n) (unpack 128 g) (unpack 128 i) = 1) :
    Row n := ⟨p, hp, hu, frob Nat.totient hn hp.pos hl ok⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case11 : Row 11 :=
  certify 11 67
    0x104204200104200304004200703a005
    0x3e01d01102100501f02d00102b028
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case12 : Row 12 :=
  certify 12 13
    0x100c00c00100c00300a00c00700400500c
    0x200800900c00400a00b00b008008006
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case13 : Row 13 :=
  certify 13 53
    0x103403400103400303203400702c00503402e
    0x203400f01b00c02f02d01e012007004009
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case14 : Row 14 :=
  certify 14 7
    0x1006006001006003004006000005005006000004
    0x1006006005001003001004006001001001002
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case15 : Row 15 :=
  certify 15 11
    0x100a00a00100a00300800a00700200500a004003006
    0x600100a00700200400a008008009009008001007
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case16 : Row 16 :=
  certify 16 19
    0x101201200101200301001200700a00501200c00600b010
    0x500000200200100d00200300300700a00800600e011
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case17 : Row 17 :=
  certify 17 101
    0x106406400106400306206400705c00506405e01904a06201d
    0x4502b04005d01301801400d01600b06105602004c061043
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case18 : Row 18 :=
  certify 18 239
    0x10ee0ee0010ee0030ec0ee0070e60050ee0e80190d40ec01d0c6
    0x6305a04809a0960a304f09007908509300a0e506b08e0c3043
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case19 : Row 19 :=
  certify 19 37
    0x102402400102400302202400701c00502401e01900a02201d021012
    0xa00f00300601801500301700c01000f02100a01e00e013012012
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case20 : Row 20 :=
  certify 20 23
    0x101601600101600301401600700e005016010002013014006005009015
    0xe00700a00d00c00900900800700a01201400800000800900a003010
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case21 : Row 21 :=
  certify 21 13
    0x100c00c00100c00300a00c00700400500c00600c00c00a00300b003001005
    0x600a00400700500200000400000400000800500800800b004006001002
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case22 : Row 22 :=
  certify 22 103
    0x106606600106600306406600705e00506606001904c06401d03e03704e01e03a
    0x6201905001503b01101205202902205500100a04b05604b011001025058054
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case23 : Row 23 :=
  certify 23 263
    0x11061060011060031041060070fe0051061000190ec10401d0de0370ee0be0a1078
    0x4500805e06c0750b40ea0730af0280ab06b0fd0880b60e007709f0c2048016039
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case24 : Row 24 :=
  certify 24 89
    0x105805800105800305605800705000505805201903e05601d03003704001004802304e
    0x204900401703300a01200805805103f04203b03604304802d01400a01c04601f01a
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case25 : Row 25 :=
  certify 25 79
    0x104e04e00104e00304c04e00704600504e04801903404c01d02603703600600300f04403b
    0x1701603102f01d04303302401001603f03002b00700401703704703d01004800801c025
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case26 : Row 26 :=
  certify 26 29
    0x101c01c00101c00301a01c00701400501c01601900201a00001101a00400e01000201200e013
    0x500200e01901001c00401401501900701800e01900e00601501100300c01400000401500a
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case27 : Row 27 :=
  certify 27 47
    0x102e02e00102e00302c02e00702600502e02801901402c01d00600801601501402d02401d024018
    0x1c00700402202a02e00502502e02701c02300301201802d01c01702800101f02001b00001f004
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case28 : Row 28 :=
  certify 28 23
    0x101601600101600301401600700e00501601000201301400600500901501300001200c00a00400a010
    0x700200801400000400900d00900101600800c00101600e00e01501300300a00900801100b001004
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case29 : Row 29 :=
  certify 29 167
    0x10a60a60010a60030a40a600709e0050a60a001908c0a401d07e03708e05e0a101809c032072071044062
    0x5809e07c04405f01306905e09f03705804b08602d02409b00103705308d03c04500109509e05201e034
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case30 : Row 30 :=
  certify 30 317
    0x113c13c00113c00313a13c00713400513c13601912213a01d1140371240f40a10ae1320d90f70820da0d606d
    0x880d409209706411c06305b05408c04104d0cc1031010710f40f10c309501d0100af02f1250d20191120b9
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case31 : Row 31 :=
  certify 31 139
    0x108a08a00108a00308808a00708200508a08401907008801d06203707204201608708004e01e01e02806107e020
    0x503004a02f04705d01306e07104a07b03b05308a06100708904308102801502503f06c04806c07c082032006
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case32 : Row 32 :=
  certify 32 73
    0x104804800104800304604800704000504804201902e04601d02003703000000f00303e04703300902f04203f01603f
    0x4103703703001302400a00301d02200a02002903a04803a01801300e01402004701d00901901d01800c02802f012
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case33 : Row 33 :=
  certify 33 283
    0x111a11a00111a00311811a00711200511a11401910011801d0f20371020d20a108c1100d90b30a40b80700f50c40d103f
    0xd00620b003c0840f904d0f704a0cf0ad03504109609a0c008200b09505c06309000f01d0c40a009f01409d060112062
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case34 : Row 34 :=
  certify 34 7
    0x1006006001006003004006000005005006000004001004001001006003004000004003000005006006005005006006004005
    0x6005002000005005004006000002001002003005000004006006006005006002005006006001004006003003000005005
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case35 : Row 35 :=
  certify 35 223
    0x10de0de0010de0030dc0de0070d60050de0d80190c40dc01d0b60370c60960a10500d40d903b00107c09b0270770d10c800f078
    0x8b0c00ce0020a008307602a0680c60a00070040c708e0560d40b10d80030220d20890370a80390da03d05d01d0560ac0c40a5
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case36 : Row 36 :=
  certify 36 71
    0x104604600104600304404600703e00504604001902c04401d01e03702e04501304603c00402701502b02c01c03b04303903001a031
    0x2702e04200604503801600f01801602000f01302903503301f01702902903a02303e03600d03200502400603901f04103503d00b
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case37 : Row 37 :=
  certify 37 83
    0x105205200105200305005200704a00505204c01903805001d02a03703a00a04e01704803301c02004300a03101a02b01204402904b001
    0x3e04201303105004f03e04f04f02404904904404200c00104a01e04803601100c04705105200404e01f00d03301903c00105004103d
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case38 : Row 38 :=
  certify 38 29
    0x101c01c00101c00301a01c00701400501c01601900201a00001101a00400e01000201200e01300c01101100e01c00601500300700f019008
    0x1500a00600701500100700200101b01000500200100600500401201600101901201600800301300d00300001001000401b00b004006012
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case39 : Row 39 :=
  certify 39 1117
    0x145c45c00145c00345a45c00745400545c45601944245a01d4340374444140a13ce4520d92da1bf3fa17c1043f70d12841d53ee01e1121253a1
    0x9d45419301434e1f62912ab02a41e3e62a50122521fe2a735d1e22344163b627816c06134410a19a1041ce22322343509222a0ad37319c266
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case40 : Row 40 :=
  certify 40 503
    0x11f61f60011f60031f41f60071ee0051f61f00191dc1f401d1ce0371de1ae0a11681ec0d90741bf19410d1731220d10fc01914d1a60de18d0640c4
    0x9611f0cd0810731bf1af05707100f0261340ed1900010961ae09412a0641be1dd14611c1e60051be10402404b1251d10401ed0800dd00316703f
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case41 : Row 41 :=
  certify 41 83
    0x105205200105200305005200704a00505204c01903805001d02a03703a00a04e01704803301c02004300a03101a02b01204402904b00100903a04b006
    0x2101701f02d03300d02700d02b01803f01503203a00b00604102b01001304a02e00d00503700100b02504302902d02e01702903804202100704e003
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case42 : Row 42 :=
  certify 42 167
    0x10a60a60010a60030a40a600709e0050a60a001908c0a401d07e03708e05e0a101809c03207207104406202907502a05b00900f05202106b03202f00d064
    0x5407a08b08502102404104305b09709904800f05901308f03708e05f07508a03406b06e05b07705209a03c03f04a09503403707b07504b01b063093072
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case43 : Row 43 :=
  certify 43 811
    0x132a32a00132a00332832a00732200532a32401931032801d3020373122e20a129c3200d91a81bf2c804a2361930d108b03812e21716e06d1f529c21c0762d2
    0x2f816400523004300012d2333000d910514809b22712a23526c0bb3142b62221810aa2910fc0990fd1632970f912319f02915b31204513929e22225f02e01c
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case44 : Row 44 :=
  certify 44 349
    0x115c15c00115c00315a15c00715400515c15601914215a01d1340371441140a10ce1520d91370620fa13614a0b10d10100bd0a91351111270590ba08d016064002
    0xde05113f11a0e001c0251000bc0b40a10800f501208206904d03414913f1091550070be1210b10ff08001f1310da13c09610011a0e50c800312b0bb0430110c1
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case45 : Row 45 :=
  certify 45 17
    0x101001000101000300e01000700800501000a00800700e00c00a00400900c00800a00600d00400500300b00000500500a00d00500100a00500300e00600000b006002
    0xf00900801000f01000d00400000500700800500f00900700100500c00600c00100600100000c00400300300f00300f00500100100a00600000700f00e001009003
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case46 : Row 46 :=
  certify 46 3
    0x1002002001002000000002001000002002002001000000002001001002002002001001001000000000001000002002000000001002002000002001000002001001000002
    0x2001000002000002001001000000001000002000000002001001000002000000001001001001002000001002002000001001002002002002000002001001002000000
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case47 : Row 47 :=
  certify 47 263
    0x11061060011060031041060070fe0051061000190ec10401d0de0370ee0be0a10780fc0d908b0b80a403403e0600d10b70d10950e40d409a0950fc0510050b20f90f100d0a9
    0xc507c0120d20f405a0d008307b0c502a0ea07407801b1010d80510a202c04e02b04b01001c0910a00d406d0f90500c008f0730120cc04d0d904f10403c0980801020a8095
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case48 : Row 48 :=
  certify 48 37
    0x102402400102400302202400701c00502401e01900a02201d02101200c00100d00501a02001400300c00300800201801602201c01701101e01f01800e01301a01100101400b01b
    0x2100001001601301601a00f01f01701f00401c01e00e00200101800401100d00602200b00f02100201e02301500202401801e01d00d01400702000701000301c019018016015
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case49 : Row 49 :=
  certify 49 157
    0x109c09c00109c00309a09c00709400509c09601908209a01d07403708405400400e09203c05408503a03007902503402205307600c01b00205500d09109703c04300a035011068077
    0x7a03401200c09c02d09905107f03b00c00003205b06805c05906009908d08003a08203b06502807501e06000a06103907906408906d04805a03e05604003f04006005700b05e00f
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case50 : Row 50 :=
  certify 50 317
    0x113c13c00113c00313a13c00713400513c13601912213a01d1140371240f40a10ae1320d90f70820da0d606d0310d10b007a0ec0b504e0330cd11d0190980a50d30ba08c08c03e0bc0ee
    0x1812e0b001a0360b80de00f0a80060f206511c0350500570460c211a0de10a09e01c10212d0e602c0820ea12205400f12f0560010060140c111008302105213c13b1080e501e0de082
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case51 : Row 51 :=
  certify 51 11
    0x100a00a00100a00300800a00700200500a00400300600800700300000800400700000000800900700000000200200000100500100200200100a00400000a00900a00100a003006002004002
    0x100000000900300800000500800900700900700200000200a00400800200200700a00500400300200100a00900800400100600700500400a00100100000500300500700300800400600a
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case52 : Row 52 :=
  certify 52 7
    0x1006006001006003004006000005005006000004001004001001006003004000004003000005006006005005006006004005003005002004006005000005003003006003004005000001004005
    0x6004000000005005002006006002006000005006003004005001002000002002003005005001003005002005006000001001002001000000006004004002000002001006006006001003003
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case53 : Row 53 :=
  certify 53 43
    0x102a02a00102a00302802a00702200502a02401901002801d00200c01200d02001d02000200001101e02500101c02502900000e01f01501902602401401400a00200100d00700301c00301800c008
    0x100c01f00701e00c02802001c01a00201802300a00501600300f01a01601000401802300500a02501201900400600600b01f02901200800b01300a00301e02501f00e01201600300701300d000
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case54 : Row 54 :=
  certify 54 283
    0x111a11a00111a00311811a00711200511a11401910011801d0f20371020d20a108c1100d90b30a40b80700f50c40d103f0f607002d04208f1040c30fd10504411505b0d00ef0d80b10450c411a106005
    0x1b0590460ee0a60940481090900070aa0600c70c70680a70ec01510c0dc0ae00304409610c0a60080390af11900d0040110d808d00109600700603302502807a0c20aa00903304a08c0480be0e10f2
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case55 : Row 55 :=
  certify 55 17
    0x101001000101000300e01000700800501000a00800700e00c00a00400900c00800a00600d00400500300b00000500500a00d00500100a00500300e00600000b00600200b00900500600a00d00d00c00c002
    0x500600600a00500400600c00300c00c00700600400101000300e01000d00300800500d00e00301000e00400400800b00000400c00601000a00b00a00000400e00200100f00e00200700e00300f00300e
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case56 : Row 56 :=
  certify 56 79
    0x104e04e00104e00304c04e00704600504e04801903404c01d02603703600600300f04403b00803403b03502202d03301701e00c01303d00800703e04102f03200504b01e01604b00502902803d03300b037022
    0x3502b03f01802504603004b03c03803102701f04401003802703200404c01304100601703001f00b00002603403d00302902d02401204002703d02400a01a00701700f03b00004004002404004b01d01a031
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case57 : Row 57 :=
  certify 57 193
    0x10c00c00010c00030be0c00070b80050c00ba0190a60be01d0980370a80780a10320b60180c003d05e02301a08401001803606f04705d04c04605b0a003f02e03107d0a107c0240b507605008d0bf0bf0a1092017
    0x3809901705905408f0b80460bd06507208a08000e04b07c0bd07a01f07e0110ae02108109700c09601c0230610a60a50af05b05305306704205e0c006208d03a02906300106d07401908e0b606108707109c074
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case58 : Row 58 :=
  certify 58 293
    0x112412400112400312212400711c00512411e01910a12201d0fc03710c0dc0a109611a0d90c709a0c208e0cd0f60d10030670ff05510002407c02306a10d0a30e709f0f107504008c10a00d12407a0eb01d06203d0d5
    0x7c09302e1240b003a0fd0960ca0c90dd09807802e0fe09e01606406c05f0b804811204d0bc00302804409c00f0b704807401a0c302d07003408c0ce1210690af0400000b308300c0dd01b09611d0680c70320e411c
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case59 : Row 59 :=
  certify 59 257
    0x11001000011000030fe1000070f80051000fa0190e60fe01d0d80370e80b80a10720f60d907f0be09e02205c0420d10db0710f50c605609b07606107001402009e0d00150ab02a0ac0630380b708307903701106a0aa0bf
    0x320be0930540c30350be0cb0f903903f07b0c90990f10b90ff0c20730190b20400ae09904607a00e0460e90110bd05d0390ee0340360410580ee0dc08e0a80ee0cb00a03902d0720c005c07b0c80a106c0ff0a9061036
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case60 : Row 60 :=
  certify 60 233
    0x10e80e80010e80030e60e80070e00050e80e20190ce0e601d0c00370d00a00a105a0de0d904f0d60860c30d40b30d10820c30a304e03002e06b03f07b0ba0a108c0b60510900d50a70240e50390750e109609709a09a08e069
    0xcb0b708d05301f0980ac0de0e107104d0540a900b0e200c0b60c506d0770c309f0820360d60c403100401305d0bd02e0e70d70070cb07705106002008608400a0e30000b80300a905306509a0300380d70e6034074049077
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case61 : Row 61 :=
  certify 61 463
    0x11ce1ce0011ce0031cc1ce0071c60051ce1c80191b41cc01d1a60371b61860a11401c40d904c1bf16c0bd1c30aa0d11740a80be12e0f515f01a05d0cc0cb19a1120bb0c807206212a1ad01d17a18a16407e1a41ce03e0f207816f
    0xf400709508c0f80d20110bd09606915c1c60f510a0ff02b1151041251b41500d51b71431a605d05d0ab0f604517714718b1870e50f40cf01016c03c06802d15014e1320d519f16414b1531161b705718808b18409303d0510f8
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case62 : Row 62 :=
  certify 62 53
    0x103403400103400303203400702c00503402e01901a03201d00c00201c02100201002a00502501700700503400003200c01d00b01a02a00f02100602602d02b02f02000e01203200300700003300902e01600102c025001025015013
    0x2b01d02c00003001402001c02d02403400500301203402b02700802000901802301c03101e00b00a01400400b01600b01502700c00301701f01e00e02b02d02402500002600e02200800501101900c01101d01501001b01b017028
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case63 : Row 63 :=
  certify 63 127
    0x107e07e00107e00307c07e00707600507e07801906407c01d05603706603602206f07405a07904201c01906b03305206e04102703801702106201800500e06806c03303d00002806a05105301704507706d02103600200500f018053076
    0x5501107705f03902e00a00800501f06501705d02d01206406e06d06106307e02d05302903101204700105c04e07404b03104b00e05b06a07300004c01801305302303d04401e05d04501c04c02b008004025075071035009023013004
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case64 : Row 64 :=
  certify 64 353
    0x116016000116000315e16000715800516015a01914615e01d1380371481180a10d21560d913f05e0fe14213e0c10d115d0ed0791451510a70e908615e0310090ae12b0750d410412e04d0740470600e80901531040f600d0460d509313f033
    0xb20f10020b210e15f13504f0c61190210e70d406c08200307305712505407509e09809c15f08e0300ca1380c50fc0521240b709706c03a0ff0830af1131170000660460bf0ad0fd0590be0f016007115a12508d01c0290e602a01e09d094
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case65 : Row 65 :=
  certify 65 197
    0x10c40c40010c40030c20c40070bc0050c40be0190aa0c201d09c0370ac07c0a10360ba0140070350620330c30a000c0b908a01705f0080250850c00610a001e0a404103e05c05e02a02e0a302308d02004604b0950750ba07903101c078039039
    0x5f01604802a05d05604b00c00e00002c00c07105107908c05a05203e05b0bf07601d0af0b50b50c101d0ad0a50bd00303e05008703806e09201e04c0670b205000208105b02c07d0b70aa0250c404904304101004301e01109d05205f03005b
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case66 : Row 66 :=
  certify 66 23
    0x101601600101600301401600700e00501601000201301400600500901501300001200c00a00400a01001601400000200d00300a01100200900e00800900a00f00e00500300600c01500d01400e00301201501201000000400e00300500c00000b011
    0x200700601100200800c00300200400a00900a01400c00700900901300501100a00a01600b00400a00500300a00d00801501100900900b00b01200800e00e00800d00e00300b00301100400300601601400f00c01400500100b01600200f011
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case67 : Row 67 :=
  certify 67 79
    0x104e04e00104e00304c04e00704600504e04801903404c01d02603703600600300f04403b00803403b03502202d03301701e00c01303d00800703e04102f03200504b01e01604b00502902803d03300b03702203800800704800f01c00a04104603f001
    0x1604202002c02d02700b03203101702c01f02d00004d01b02a02a04d00002e02404401d03001a02704b00a04a03d03e03900e03701403500404c03500e04901504201304900601402003000c00904d01402c00f01202a00101002d02b02503302f015
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case68 : Row 68 :=
  certify 68 5
    0x1004004001004003002004002001000004003000003002004004000000002001002004002003002001003002001004001001002003004003000003000002004000004000000004000000004001002002001001001003004001001001003001002003003002
    0x3003001000000001000002004000001004001003001002003003002004004004000003000003002001000001000002001000001000003004004004004000003001002000004004001001000003000000001000002001002003004004002000004001000
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case69 : Row 69 :=
  certify 69 113
    0x107007000107000306e07000706800507006a01905606e01d04803705802803005306606804106c00e03601501806004204503f02b00003204405a03105905001801d05502801d00103902a02d07004501702104503804b04904506f018005001051014038047
    0x2106c05204e01301d02000705f01400f05f01106306c02800506600f05304302902706c06004a00b04506b00e05303003f06e03a00805a04500105802204f06400c00004e02b04e01703406b00105301906505e01604900206d01000404a02900103a03d007
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case70 : Row 70 :=
  certify 70 421
    0x11a41a40011a40031a21a400719c0051a419e01918a1a201d17c03718c15c0a111619a0d902201a14206907202c0d104d0d30930b00a206009b05c04b07e06b09716b18700c17d0ec09517b02304404607e0b001918d00416e0de01b0cd18d1690330d412d03504a
    0x11102e10c04f0481681050780d519d1870c70f408e0b30f71341a00a701803f05906b11c0990a212c0bb11305008d0ba1011a012c1851871800f10fa02008714e1270830770150801820520ac0df0c503216810217a1a206d02d03117c0980b301315e0cb03d09d
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case71 : Row 71 :=
  certify 71 47
    0x102e02e00102e00302c02e00702600502e02801901402c01d00600801601501402d02401d02401802a00f00e00301501602b02102900002a01b01700f00201102300e00a01d01f02102202901800802200901e02a01101100200d01801c00400a02e00901f00800b00b
    0x500f02c01800a02402b02201900002901c00c02a02900801000002502902b01401a02e02a01a00800500e01a01802200d01c01402501c00e02e01802101902002700d00e02000901401c02401202802c00c00f00502400602902e02300a02201e00000202c01d02a
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case72 : Row 72 :=
  certify 72 431
    0x11ae1ae0011ae0031ac1ae0071a60051ae1a80191941ac01d1860371961660a11201a40d902c01014c07d05404a0d102513702f0ce12410101819d0ce03603105015519606018a0c91631510601130ab00209c1381170fc1730b412f1a10580370b514718e02f193152124
    0x4616c1940e107215d08f08e16c0e30e40291540f318e1470d80ab0fa0990de0b80c41200031a00330f60a206b1a60e407309e18a0e60e404f01a05e02e0770f214004b0880af06311a0b713314406706718b0380f301304516405719a05a0ad17b12816c0f614604e123
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case73 : Row 73 :=
  certify 73 109
    0x106c06c00106c00306a06c00706400506c06601905206a01d04403705402403404b06206c03100b00a01a04505906401102206a00301e01203c02403d00302302506100f05d06000301a00f03b03f05d05002c04f06202306100e01204100b01606100f039032019020020023
    0x2e02506101a02c01201f01d06c02505403e03000804203c05400502102303806704f03705203801401b01103606203801000d01002f00603d04805204600402601103205706b05700e03a03502902b01002d00402305002806306803102903004404a04b02f03f035023050
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case74 : Row 74 :=
  certify 74 127
    0x107e07e00107e00307c07e00707600507e07801906407c01d05603706603602206f07405a07904201c01906b03305206e04102703801702106201800500e06806c03303d00002806a05105301704507706d02103600200500f01805307606f07d01f03304302206e050062008049
    0x2e01906704603b01b04106d05d05800502504703900f02607d01105704004f04504e01701400c07d00603c07d02c04600707602401905003001902d05e07303d00a03902102701e01806f06804103506601203704200f01e01000b01501800c07506404603c00601a02a060076
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case75 : Row 75 :=
  certify 75 109
    0x106c06c00106c00306a06c00706400506c06601905206a01d04403705402403404b06206c03100b00a01a04505906401102206a00301e01203c02403d00302302506100f05d06000301a00f03b03f05d05002c04f06202306100e01204100b01606100f039032019020020023007002
    0x2c03604f05801f00204f03306706800d02201d04800b06c06504003003a01103c02301202a01d02403b00105b05003203204801805102e00905603a03f05902c06903500503b01500f05104401300302e03801c02a04c05b01d04f06302203f05f05802b05105500401e05d04e016
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case76 : Row 76 :=
  certify 76 97
    0x106006000106000305e06000705800506005a01904605e01d03803704801804003305601700103b05f02701302a00f00f04b05904d01801102604305f02902701e01005101c02e05b01801a01f00402d04602500205602103d04703c04100d01802304800703600700802204e03f03c02a
    0x1d00705e00000303e00600402800605002a05105000f04f05904002604c05501e03b04e00d02802901e04b02202a01c05404b00003403204200c04600300205f03505901001605d02b00704605b00800202905c01100204a04304a04c02502404a02305d02304003802e01a03d015042
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case77 : Row 77 :=
  certify 77 47
    0x102e02e00102e00302c02e00702600502e02801901402c01d00600801601501402d02401d02401802a00f00e00301501602b02102900002a01b01700f00201102300e00a01d01f02102202901800802200901e02a01101100200d01801c00400a02e00901f00800b00b01100002a00101401c
    0x2701a01502502e01402d01301701602700400e01b01d00a01a02101301502600702402e02a00100b01f02402900901400601e00302700f00d01501a02201f00000d02c01500c00802900200501101e02200d00102402a01500001000402a01a02a02d01602900301002d01b016006006018
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case78 : Row 78 :=
  certify 78 359
    0x116616600116600316416600715e00516616001914c16401d13e03714e11e0a10d815c0d914b05810415412c0d90d114513503115d04a14e05a03808c0fe0430490b501114b03c0ac0e91120131310e30c40320bb12511d1210c406f08614b0150dd07f0c605c15d03101209d13a0220a007a031
    0x3c1580a00370470771120e70e70310cd02302013205316308d0170020c601e00f0a71160c807503707009111b0270fe01411002f0190ad07b0571640740d806c0f20350170bf04c1560830631221240020691350f10e612709f09303e08214a0af0ab0f40a50c00a50680961031260f5165127
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case79 : Row 79 :=
  certify 79 163
    0x10a20a20010a20030a00a200709a0050a209c0190880a001d07a03708a05a0a101409803606607904004e04905502e08304c07703604403504c09f09a07702d09a02c01404b09900e02609705f08204905808808b02004d06008302d09504a00700e00f01e09d09e01707504e02607007808a074025
    0x3801907408103f07e05803103608604608d08e08106700702408b09306308100801906a01b04a07a09800100c03609901a08902402901d08207504505303c01c06503506303e02401309f04108f04b09408503809906002c02005301302609904701c02909f07604700e03605807907308a065070
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case80 : Row 80 :=
  certify 80 653
    0x128c28c00128c00328a28c00728400528c28601927228a01d2640372742440a11fe2820d910a1bf22a2390470570d11c723c1b70db23616a24909812a0aa13800e10517323e04616a25c12c01715623b1b80741b20ce10b1231931fb07f14914b1f811b25923325b20e0030be2161210cf0491ef0bc243
    0x4613d14325e00908419116e0d41ac0110fc0ca1b522f24619f04d12f13018d0971f82681e71232311ad2060a50b503314c1471a807011b24d16e17401f05a1a40110fb10514c15005002726b1132881c70591e202817b2461230f324f0f41b90be02801e08c0450ee1130691511e12401c41ea05201b
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case81 : Row 81 :=
  certify 81 179
    0x10b20b20010b20030b00b20070aa0050b20ac0190980b001d08a03709a06a0a10240a802609605905009e07c02201e09607603d0a603b0070370450af0a10af01f05305a01102004702607305e0a008b0a608903604700708d01a0380530080470a109f0aa07d0020a300b00806e0aa0920a908b005079001
    0x8508608f01a0a305f04300406100c04206908f08108a03e06004d05102a0800750a104603c04102109e0a603901601e00a02a05b07d04c09f09301d01a01b02606307808a07102d08007607c02501d03f08f08105e04f00f02506b0b201304709103708903309b00b0610a102e02300506c0a20090a808d
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case82 : Row 82 :=
  certify 82 569
    0x123823800123800323623800723000523823201921e23601d2100372201f00a11aa22e0d90b61bf1d61910ef1e80d103622917603317b05302b0ab0bb1b609316611500e10b0d61011431be1350890430d010d19910d06d1b917c1130e90a30e81161ec18f03c12f09719b0a41341ec11f0e01fa0e21fb18a04b
    0x2508d0e21030ff14801a0ec0d31801d201b0081e51c31520571050c51c00ac0100811fc2160d61bb02a07006b00313c02422617a21008a22e0a10190fc09616d15c12406e1cd18103211605721d0292020ea0170ff12404b06712b0db1df1d121f03c17d1490630e71630601e41771280751501751ae1810bf
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case83 : Row 83 :=
  certify 83 1471
    0x15be5be0015be0035bc5be0075b60055be5b80195a45bc01d5960375a65760a15305b40d943c1bf55c2de5610fc0d112219e58718023d48e2fc1363a92bc25149812f2f23685214d12f22d618046452d31044d12f0874fe17f2f345111a01328c4f24705922bd0251bc0fc2993112f84d94ca3a53e74ad4405a049d
    0x10d3b607c00c0314bc2be16b21821b29d0e20f051337d3083ae4f30d657a1920db53432c2790d74b92cd5be48c2f343b4dd0c60515a251a46953f3611713353f34090212bc3145983ab0dd09c0fb56959409845514e0352e021d43c39b14e36245804c4fa15b29d09b57f1f62bf37c3270ef10532c10a3af4ba097
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case84 : Row 84 :=
  certify 84 1049
    0x14184180014180034164180074100054184120193fe41601d3f00374003d00a138a40e0d92961bf3b613814836f0d12c80c50a13f33d73cd07120f0751b301a2da29910f38130207b2e81a63b83a50de0203ac21b00703e39f2273c11d515e1010c32c83823aa3b23e119b1c31d415300b36f01718319b3be2b71f6347
    0x3a0e00db1f90420b519006236d04418c13435f2150f71ba27e2d63481e226621d3f41a422e2863b32b13ef30333436006136e41433f23a3283372e706c3ef37a1552b61240c23272fe3ae1ed0013be3be1391842a92051b40f131d2160241bc1f02410183bd0e227e3990d138d01d1bc40a21702e2911b92121c6383
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case85 : Row 85 :=
  certify 85 701
    0x12bc2bc0012bc0032ba2bc0072b40052bc2b60192a22ba01d2940372a42740a122e2b20d913a1bf25a2992a40b70d11670cf09713b1290f708f20505720311c1a10310381d212425c1402b312a0740d425a2b61730be2670821401e119010f26e2781f319b21200d21f29d01217c1f71720120c51550670ce25f29b113027
    0x15924425b26414403b1851ae0d716d1261dd2701520a92751781a207315113e0251030e91ab11019c23b18b27c05229409f15b1331b702d1182661931f200e0b626d0432751e20f502211b0642ac2060a825008d18011816e12b28e16904218a06511811613327003d07d29412827016412416e2331ee2830191911d627e
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case86 : Row 86 :=
  certify 86 199
    0x10c60c60010c60030c40c60070be0050c60c00190ac0c401d09e0370ae07e0a10380bc01200b03106403b0b70ae00a0a90b40b206b03e07803e0920a806402207701708b02808d06307d00b07f02605400e06f01806e02b06d03e08b0380c10000530220160ab07209003106709204b0060540000b5018081010092002078095
    0xad0c307c02b0b20630200950ba06802502f03900b0b805a03707502902c0a801603305902c06f02109e04c07d04300903e07b03f05c0480350960140a90b307300d06806e0960bf0160530bf0a90660590210a90620960a50c000801a0970450c101b07100b0800210890820450b701001b0070080250af07209808b0b2025
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case87 : Row 87 :=
  certify 87 379
    0x117a17a00117a00317817a00717200517a17401916017801d1520371621320a10ec1700d91730441180150f01290d10f50aa0bc03217605d0200af0c60db0b509b0f611b0a804815205c0a60a312d15212b1710e611f15903f0f113c15702f1760600f01681411530820f106916313009a01f08f05f05a08704812b0040c000a065
    0xd007c06b07b0cc0a30330e50bd08815013a0a702e10910404f0010b90ce0350a60aa12309c01217307001a0091511670ca13f0b111f0090f50220da0a207800b07c04a0f70580290051610990d10f911e14605217a17a0a301d0c801b16711008004e0f207311c01605601f1410a109912b0b71550c402213615504f087053097
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case88 : Row 88 :=
  certify 88 29
    0x101c01c00101c00301a01c00701400501c01601900201a00001101a00400e01000201200e01300c01101100e01c00601500300700f01900801801900300e00801100200500900a00c00b00f00c01800601b01a01900601200f01900401b01a01901100b00100701400200e01401401600d01000500c00b00b01b00001401500a01300c
    0x401200d01500400d00901a01200701601201800900b00e01901700401201801b00400e01800600b01c00a01701b00300001201700e01a01000e01200701301b00101500000201101a00e00201501801100601600a00200001900500301900a00301301b01501101501201a01901900d00800900400a00400f011013014004013019
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case89 : Row 89 :=
  certify 89 181
    0x10b40b40010b40030b20b40070ac0050b40ae01909a0b201d08c03709c06c0a10260aa02409c0550520a806e03001c0840a400d0b407703c00e0110230ab0690120710a600609607d04c03f08a0b301400f01206d02b08002200d07a02600c05603c0060740770a405f0a80a306205801d09a03e03404804704407a00d07107a09e0af07b
    0x6800b0100680ac06d09e02207003c09a09b09603103605600306702d03506507400e03202702d0930090430830930240220350160b401208902b0a109a06401a01403100402600402608303f04c06407407104c05108c04a09806303d07e02a0500a207c0ac07407708601d08f07703401009e0620360a105a00c00501909e04a0a3077
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case90 : Row 90 :=
  certify 90 17
    0x101001000101000300e01000700800501000a00800700e00c00a00400900c00800a00600d00400500300b00000500500a00d00500100a00500300e00600000b00600200b00900500600a00d00d00c00c00200b00000400d00100100b00200a00000300100900f00800200700000400300401000e00e00900300500800100100100600f00b006
    0xf00500700700400b00c00500a00e00500101000600200300400600b00800d00e00400300800400700200100f00700200400500600800c00900c00d00200800400f00800900b00f00b00c00300600800f00e00400000901000e00800100300f00300d00500a00f00d00400f00c00700400c00200c00000700b00f00100700f00600000d005
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case91 : Row 91 :=
  certify 91 137
    0x108808800108800308608800708000508808201906e08601d06003707004001808307e05001802402605500700e04807506f06e00902005c08104106501504404104704105201106104a06004400c06808106f04304902706904402005600d00406503c03206e05f03705307203703300905908603708102f04c08202001707b040054015072029
    0x7300902803402b01d01d08003303608008301604a00902405001e07000006c06804601d05e01905c03305002c02205a00302c07004708006e06804207d02a05d07803004502e02800602805f02c03105503f08007b04103405502a01a00302506307701702703202b00a03c05b02603f01603201407e04301805104907001308502602506e02f
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case92 : Row 92 :=
  certify 92 257
    0x11001000011000030fe1000070f80051000fa0190e60fe01d0d80370e80b80a10720f60d907f0be09e02205c0420d10db0710f50c605609b07606107001402009e0d00150ab02a0ac0630380b708307903701106a0aa0bf0460390ac0a20d20c10940ce02509c03608f0130b30220db0150ec04b0f80ec0ca0b301107109801001d06c03e04f0dd00b
    0x8604b0680cf0500230b007e0d105e04801809f04c05702400004b0ad0a809107708e0760b002f0270c90dc0920b30f10ab0e10d20450d808c03105a0300e50d90790f00e50310bb09e03b04805e0dc00306c04b0c407804f03905a02905d06c10001809402e0210b909d0ec01402e0930980a60ce0990ae0f40610da0260c20d10480e50ba0630e2
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case93 : Row 93 :=
  certify 93 269
    0x110c10c00110c00310a10c00710400510c1060190f210a01d0e40370f40c40a107e1020d90970b20aa04602007e0d10930240351020450a50a809603e0df06703b0ee06502f0c80a810202908610101106206c1050670f707b0ac07002a07c0780ab0f406303d0590b808407d05e0bb01908e0470410a703806a09b0b607e03802403504d0c60a10390a3
    0xd00100730d40150d50311060de0d30eb02c0650ba0e808107d0f10a10a30570a001903204f0fd0410660b709f09308c0be07a01d0230fb0b710502a0a404b0c20390990dd0810430dc0aa0d50710150d803700604009b0730df00110c0be0260110df0150c70660b11010e70e80a605d1060fc07b0610760000d20ae0d50890030f308e09c0ea04607b
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case94 : Row 94 :=
  certify 94 5
    0x1004004001004003002004002001000004003000003002004004000000002001002004002003002001003002001004001001002003004003000003000002004000004000000004000000004001002002001001001003004001001001003001002003003002004002003001000004003001004004004003002000004001003004000002001001002004001001
    0x2001000003003004000001000001002004001002004002004000001000002004004003001003002003002001004000001000001001003001004001000004004000001001003001002003000004003000002000004000001004000000000002000003002002003000003000000002001000001001002002003000002003003001004004003001002002001
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case95 : Row 95 :=
  certify 95 211
    0x10d20d20010d20030d00d20070ca0050d20cc0190b80d001d0aa0370ba08a0a10440c800602301907006b06f02f0d104900a0890b30af0450b905102d0cd00f0bb0190b104402a01108c0150070100010780930930c40b601e0ae08408d0350a204b02901d0b60320c909c0520b60ad01805c0af0bb0730c901009c05304e0730b30b90940260000c407304a08a
    0x4505c08700308102506e0d107f09c0370490330960b30570920360680940380c00110a101802706b0c505d0ad09501a0bf0cf05a0040ba07e08a01203007a0930ae08e06b0a70190210200ac0d009e07509a05a0c902103701405903906b09207404a05401a09a0bd05108507704903a0010ad0b503300702d0580740b905d0ab0240bb09e0390160b300d0aa
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case96 : Row 96 :=
  certify 96 503
    0x11f61f60011f60031f41f60071ee0051f61f00191dc1f401d1ce0371de1ae0a11681ec0d90741bf19410d1731220d10fc01914d1a60de18d0640c408204106c0550d11c01151c018200b12c0971ac16514507717d1e41c70980561720491ad12804c06b05f1b11db1691330921401360c914d1241c307911f0550020e61300a80d104e0d116b01601110804d18a13b
    0xe614914a0191971c506118e04d0d70e70f00091d906612f0ab0b51010f01af1b911207516707208d1b50af1351e206219818402f17a01d0461b40c402b09808f0d60610321a91980d20590ca1a502603908b10c1c91a40020e100014714f0051841710f81741b915c19e1670bc03d0881ac1c51a51581661cd1521151e81941b11ab08e1a40680680341dc00715d
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case97 : Row 97 :=
  certify 97 2309
    0x19049040019040039029040078fc0059048fe0198ea90201d8dc0378ec8bc0a18768fa0d97821bf8a26245614420d16e126b8004c66508b35630694885de7674867971b22ea48a04b29f3711990dd3778aa1bf4de0441004aa8003b24571ba5791592f429026330412a3306858753c98e159762a8e75c036e8592604154055b753300c02d3ec58b2e17aa50c0ba634048
    0x86a1077893b74147d46df41f57a20252e1ce39219b6072dd59774c8e31172f789f63448962b2de2168763be1266b01220082bd89e7af0567716813284585907e84ca1802ef3915125e66a937d4b357015941c5781a819d5270ec2657f841206334d23b0152390a936f1df3bd3f649e7df8b37648b77835b78a84017f028d2d136e4cd1408335c553834549e30558c03d
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case98 : Row 98 :=
  certify 98 479
    0x11de1de0011de0031dc1de0071d60051de1d80191c41dc01d1b60371c61960a11501d40d905c1bf17c0dd1a30da0d114413802e15e1b51be1ca19c0fb18d0281431bd1b10aa08e1d31a00a51760ec0bf11410d0cf0680d41240281a80ba06f1980fe0000941a218615f14a1de0c50571920080d61d20f302911c07315109a07910c1801cf09c1b40f805e17913312b0950cb
    0x1c00450f90551dd05918919503302905d11e03901419818818117208510d0fc12618d1ae0c50f918e0ac1171981431af1de16717b0dd17117a1451900ee02615e0d305c15210107d0c014a19803d1580121200ba1341230dc0fb1a308a0b00d31191971b61960430a61501a508307a1130221b706700a0f41480b003b05c10f19916d0dd18616e17115c1d700e1170730c0
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case99 : Row 99 :=
  certify 99 193
    0x10c00c00010c00030be0c00070b80050c00ba0190a60be01d0980370a80780a10320b60180c003d05e02301a08401001803606f04705d04c04605b0a003f02e03107d0a107c0240b507605008d0bf0bf0a10920170ae0590360a104003a03904907d01301205f09c07c0510b70500b003401804803901d0810830b201006901b05103c03d0b90b109702d01608d02f0a9024098
    0xbc0990060ab07a0410070620260310a502501008505000f0ad0560a605c09a08807408b0b20c00350bb0b706d08d0b100c04f0840500b00310340550470560a104801103704601609f05204909e08a0590b608208f0050a00400ae0630a30a60bf01a01200f06b0b400802e00508806e04d06509d09f02302102602807e0ab08905804f09c03f0390350ac02304909908a0a2
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem case100 : Row 100 :=
  certify 100 29
    0x101c01c00101c00301a01c00701400501c01601900201a00001101a00400e01000201200e01300c01101100e01c00601500300700f01900801801900300e00801100200500900a00c00b00f00c01800601b01a01900601200f01900401b01a01901100b00100701400200e01401401600d01000500c00b00b01b00001401500a01300c01c01200101a01501501801a01a00a00c015
    0x101300e01600c00901701b01701800201100e01300f01301900a01601901901b00601700700601701101001c01101901c00800a01101c00000000901900e01100100101200301201901401601701200101400701400b00200c01701c00601701401701700f01901401c01b00201600700200800701c00301b00400401700701301201800301001c01a00c00301401501c014010
    (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)

end DigitPoly

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a385678_R1.H1 := by
  intro n hn hmax
  change DigitPoly.Row n
  interval_cases n
  · exact DigitPoly.case11
  · exact DigitPoly.case12
  · exact DigitPoly.case13
  · exact DigitPoly.case14
  · exact DigitPoly.case15
  · exact DigitPoly.case16
  · exact DigitPoly.case17
  · exact DigitPoly.case18
  · exact DigitPoly.case19
  · exact DigitPoly.case20
  · exact DigitPoly.case21
  · exact DigitPoly.case22
  · exact DigitPoly.case23
  · exact DigitPoly.case24
  · exact DigitPoly.case25
  · exact DigitPoly.case26
  · exact DigitPoly.case27
  · exact DigitPoly.case28
  · exact DigitPoly.case29
  · exact DigitPoly.case30
  · exact DigitPoly.case31
  · exact DigitPoly.case32
  · exact DigitPoly.case33
  · exact DigitPoly.case34
  · exact DigitPoly.case35
  · exact DigitPoly.case36
  · exact DigitPoly.case37
  · exact DigitPoly.case38
  · exact DigitPoly.case39
  · exact DigitPoly.case40
  · exact DigitPoly.case41
  · exact DigitPoly.case42
  · exact DigitPoly.case43
  · exact DigitPoly.case44
  · exact DigitPoly.case45
  · exact DigitPoly.case46
  · exact DigitPoly.case47
  · exact DigitPoly.case48
  · exact DigitPoly.case49
  · exact DigitPoly.case50
  · exact DigitPoly.case51
  · exact DigitPoly.case52
  · exact DigitPoly.case53
  · exact DigitPoly.case54
  · exact DigitPoly.case55
  · exact DigitPoly.case56
  · exact DigitPoly.case57
  · exact DigitPoly.case58
  · exact DigitPoly.case59
  · exact DigitPoly.case60
  · exact DigitPoly.case61
  · exact DigitPoly.case62
  · exact DigitPoly.case63
  · exact DigitPoly.case64
  · exact DigitPoly.case65
  · exact DigitPoly.case66
  · exact DigitPoly.case67
  · exact DigitPoly.case68
  · exact DigitPoly.case69
  · exact DigitPoly.case70
  · exact DigitPoly.case71
  · exact DigitPoly.case72
  · exact DigitPoly.case73
  · exact DigitPoly.case74
  · exact DigitPoly.case75
  · exact DigitPoly.case76
  · exact DigitPoly.case77
  · exact DigitPoly.case78
  · exact DigitPoly.case79
  · exact DigitPoly.case80
  · exact DigitPoly.case81
  · exact DigitPoly.case82
  · exact DigitPoly.case83
  · exact DigitPoly.case84
  · exact DigitPoly.case85
  · exact DigitPoly.case86
  · exact DigitPoly.case87
  · exact DigitPoly.case88
  · exact DigitPoly.case89
  · exact DigitPoly.case90
  · exact DigitPoly.case91
  · exact DigitPoly.case92
  · exact DigitPoly.case93
  · exact DigitPoly.case94
  · exact DigitPoly.case95
  · exact DigitPoly.case96
  · exact DigitPoly.case97
  · exact DigitPoly.case98
  · exact DigitPoly.case99
  · exact DigitPoly.case100
