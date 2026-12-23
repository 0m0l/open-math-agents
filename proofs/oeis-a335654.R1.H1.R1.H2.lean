import OMAReductions.R_oeis_a335654_R1_H1_R1
import Mathlib

/-!
OEIS A335654, step R1.H1.R1.H2.
Credit: @Valdemar1703

We need neither 7 ∣ m nor a box containing 1. Take the least prime p ≥ 11
dividing m. The theorem missing forces one of m/p, m/(2p), m/(3p) to be
absent from every box. No bound on the exponent of 7 is used.

The coindex approach is from @perturbedmuffin (#146706), with earlier
calculations by @lania980 and reduction by @green87945 (#215459).
This builds on @NIGHTPURI (desk 2578716) and especially @vavo (2589105,
2589412), who localized p and used 2p in the upper interval. Here the
odd difference after division by 2 handles the upper interval directly.
For 6L < p < 7L, L a power of seven, we use 3p throughout. Its row forces
p^2 = 40 L^2 + 9, impossible by factoring (p-3)(p+3). This replaces the
case splits on exponents and the exceptional-prime tables.
The extraction of coindices and the least prime adapts @Zihanbubu's
#326868. The proof does not depend on that pending reduction.
-/

namespace ThreeCoindices
open OMA.S_oeis_a335654 OMA.R_oeis_a335654_R1_H1_R1

def Row (a b c d : ℕ) : Prop :=
  b^2 * c^2 * d^2 = a^2 * (b^2 * c^2 + b^2 * d^2 + c^2 * d^2)

variable {a b c d p q m L t : ℕ}

lemma Row.flip (e : Row a b c d) : Row a b d c := by
  unfold Row at *
  convert e using 1 <;> ring

lemma Row.swap (e : Row a b c d) : Row a c b d := by
  unfold Row at *
  convert e using 1 <;> ring

/-- Cancel the common factor in the last two entries. -/
lemma Row.pair (e : Row a b c d) (hc : 0 < c) (_hd : 0 < d) :
    ∃ r s z : ℕ, r.Coprime s ∧ 0 < r ∧ c ∣ z ∧ d ∣ z ∧
      b^2*z^2 = a^2*z^2 + (a*b)^2 * (r^2 + s^2) := by
  obtain ⟨r,s,co,hc',hd'⟩ := Nat.exists_coprime c d
  let g := c.gcd d
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d hc
  change c = r*g at hc'
  change d = s*g at hd'
  have rp : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hc'; omega)
  refine ⟨r,s,r*s*g,co,rp,⟨s,?_⟩,⟨r,?_⟩,?_⟩
  · rw [hc']; ring
  · rw [hd']; ring
  apply Nat.eq_of_mul_eq_mul_left (pow_pos gp 2)
  unfold Row at e
  rw [hc',hd'] at e
  convert e using 1 <;> ring

lemma no_inert {r s : ℕ} (co : r.Coprime s) (hr : 0 < r)
    (pq : q.Prime) (hq : q % 4 = 3) : ¬q ∣ r^2 + s^2 := by
  intro h
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨pq,h,by positivity⟩)
    (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl co) hq

/-- A 3 mod 4 prime power in one leg coindex divides the diagonal times any other leg coindex. -/
lemma Row.inert (e : Row a b c d) (hc : 0 < c) (hd : 0 < d)
    (pq : q.Prime) (hq : q % 4 = 3) (h : q^t ∣ c) : q^t ∣ a*b := by
  obtain ⟨r,s,z,co,hr,cz,_,he⟩ := e.pair hc hd
  have dz : (q^t)^2 ∣ z^2 := pow_dvd_pow_of_dvd (h.trans cz) 2
  have hh : (q^t)^2 ∣ (a*b)^2 * (r^2+s^2) :=
    (Nat.dvd_add_right (dz.trans (dvd_mul_left _ (a^2)))).mp
      (he ▸ dz.trans (dvd_mul_left _ (b^2)) : (q^t)^2 ∣ a^2*z^2 + (a*b)^2 * (r^2 + s^2))
  have hs := pq.coprime_iff_not_dvd.mpr (no_inert co hr pq hq)
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (((hs.pow_left t).pow_left 2).dvd_of_dvd_mul_right hh)

lemma one_mod_four (n : ℕ) (odd : n % 2 = 1)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → l % 4 ≠ 3) : n % 4 = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => decide
  | prime p hp =>
    have := h p hp dvd_rfl
    omega
  | mul x y hx hy =>
    have ox : x % 2 = 1 := by
      by_contra hb
      have := dvd_trans (show 2 ∣ x by omega) (dvd_mul_right x y)
      omega
    have oy : y % 2 = 1 := by
      by_contra hb
      have := dvd_trans (show 2 ∣ y by omega) (dvd_mul_left y x)
      omega
    rw [Nat.mul_mod, hx ox (fun l pl hl => h l pl (hl.trans (dvd_mul_right _ _))),
      hy oy (fun l pl hl => h l pl (hl.trans (dvd_mul_left _ _)))]

lemma Row.diff (e : Row a b c d) (hc : 0 < c) (hd : 0 < d)
    {n : ℕ} (hn : n % 2 = 1) (div : n ∣ b - a)
    (lt : a < b) (cop : n.Coprime (a*b)) : n % 4 = 1 := by
  obtain ⟨r,s,z,co,hr,_,_,he⟩ := e.pair hc hd
  apply one_mod_four n hn
  intro l pl hl h3
  have eq : (b-a)*((b+a)*z^2) = (a*b)^2 * (r^2 + s^2) := by
    apply Nat.add_left_cancel (n := a^2*z^2)
    rw [← he]
    have hba := Nat.sub_add_cancel lt.le
    generalize b-a = k at *
    rw [← hba]; ring
  have tmp : l ∣ (a*b)^2 * (r^2 + s^2) :=
    eq ▸ (hl.trans div).trans (dvd_mul_right _ _)
  exact no_inert co hr pl h3
    (((Nat.Coprime.coprime_dvd_left hl cop).pow_right 2).dvd_of_dvd_mul_left tmp)

lemma Row.transfer (e : Row a b c d) (hc : 0 < c) (hd : 0 < d)
    (pq : q.Prime) (hq : q % 4 = 3) (ha : ¬q ∣ a) (h : q ∣ c) : q ∣ b :=
  (pq.dvd_mul.mp (show q ∣ a*b by
    simpa using e.inert (t := 1) hc hd pq hq (by simpa using h))).resolve_left ha

lemma Row.three (e : Row a b c d) (hc : 0 < c) (hd : 0 < d)
    (h : ¬3 ∣ a) : 3 ∣ b := by
  by_contra hb
  have nc : ¬3 ∣ c := fun x => hb (e.transfer hc hd Nat.prime_three rfl h x)
  have nd : ¬3 ∣ d := fun x => hb (e.flip.transfer hd hc Nat.prime_three rfl h x)
  unfold Row at e
  have r := congrArg (fun x : ℕ => x % 3) e
  change _ % 3 = _ % 3 at r
  rw [Nat.mul_mod, Nat.mul_mod (b^2), Nat.mul_mod (a^2), Nat.add_mod,
    Nat.add_mod (b^2*c^2), Nat.mul_mod (b^2), Nat.mul_mod (b^2), Nat.mul_mod (c^2),
    sq3, sq3, sq3, sq3, if_neg h, if_neg hb, if_neg nc, if_neg nd] at r
  contradiction

-- The parity descent and passage to coindices here adapt @Zihanbubu's
-- https://github.com/lefttosolve2/open-math-agents/pull/326868
-- using @green87945's box and @perturbedmuffin's quad_classify.
lemma even_smallest (a w : ℕ) (hw : 0 < w) (x y z : ℕ)
    (hx : x ∣ w*a) (hy : y ∣ w*a) (hz : z ∣ w*a)
    (E : x^2+y^2+z^2=w^2) : 2 ∣ a := by
  induction w using Nat.strong_induction_on generalizing x y z with
  | h w ih =>
    have mod4 := congrArg (fun t : ℕ => t % 4) E
    change (x^2+y^2+z^2)%4 = w^2%4 at mod4
    rw [Nat.add_mod, Nat.add_mod (x^2), sq4, sq4, sq4, sq4] at mod4
    by_cases hw2 : 2 ∣ w
    · obtain ⟨W,rfl⟩ := hw2
      obtain ⟨X,rfl⟩ : 2 ∣ x := by omega
      obtain ⟨Y,rfl⟩ : 2 ∣ y := by omega
      obtain ⟨Z,rfl⟩ : 2 ∣ z := by omega
      rw [mul_assoc] at hx hy hz
      exact ih W (by omega) (by omega) X Y Z
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hx)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hy)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hz) (by nlinarith)
    · apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ w*a from ?_)).resolve_left hw2
      have alt : 2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by omega
      rcases alt with h | h | h
      · exact h.trans hx
      · exact h.trans hy
      · exact h.trans hz

-- Adapt the clearing of denominators in R1.quad_classify.
lemma indices {m t e : ℕ} (hm : 0 < m) (me : m = e*t) (he : e ∈ quadElems m) :
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 2 ∣ a ∧
      a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ Row a b c d ∧
      (t = a ∨ t = b ∨ t = c ∨ t = d) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hx0,hxy,hyz,hzw,heq,which⟩ := box hm he
  obtain ⟨d,hd⟩ := hx
  obtain ⟨c,hc⟩ := hy
  obtain ⟨b,hb⟩ := hz
  obtain ⟨a,ha⟩ := hw
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at ha; omega)
  have ab : a < b := by nlinarith
  have bc : b < c := by nlinarith
  have cd : c < d := by nlinarith
  have key : Row a b c d := by
    unfold Row
    symm
    have hm2 : 0 < m ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hm2
    have e1 : m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) = (a * b * c * d) ^ 2 * x ^ 2 := by rw [hd]; ring
    have e2 : m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * y ^ 2 := by rw [hc]; ring
    have e3 : m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * z ^ 2 := by rw [hb]; ring
    have e4 : m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * w ^ 2 := by rw [ha]; ring
    calc m ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2))
        = m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) + m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) +
            m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) := by ring
      _ = (a * b * c * d) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [e1, e2, e3]; ring
      _ = (a * b * c * d) ^ 2 * w ^ 2 := by rw [heq]
      _ = m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) := by rw [e4]
  have evena := even_smallest a w (by omega) x y z
    (by rw [← ha]; exact ⟨d,hd⟩) (by rw [← ha]; exact ⟨c,hc⟩)
    (by rw [← ha]; exact ⟨b,hb⟩) heq
  refine ⟨a,b,c,d,ha0,ab,bc,cd,evena,⟨w,ha.trans (mul_comm _ _)⟩,
    ⟨z,hb.trans (mul_comm _ _)⟩,⟨y,hc.trans (mul_comm _ _)⟩,
    ⟨x,hd.trans (mul_comm _ _)⟩,key,?_⟩
  rcases which with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hx0 (me.symm.trans hd))))
  · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans hc))))
  · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans hb)))
  · exact Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans ha))

def wt (x : ℕ) : ℚ := ((x : ℚ) ^ 2)⁻¹

lemma wt_pos (ha : 0 < a) : 0 < wt a := by
  unfold wt
  positivity

lemma wt_decr (ha : 0 < a) (h : a < b) : wt b < wt a := by
  unfold wt
  have hb : 0 < b := ha.trans h
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)

lemma wt_mono (ha : 0 < a) (h : a ≤ b) : wt b ≤ wt a :=
  h.eq_or_lt.elim (fun e => by rw [e]) (fun l => (wt_decr ha l).le)

lemma wt_mul (x y : ℕ) : wt (x*y) = wt y / (x : ℚ)^2 := by
  unfold wt
  rw [Nat.cast_mul, mul_pow, mul_inv_rev, div_eq_mul_inv]

lemma Row.sum (e : Row a b c d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : wt a = wt b + wt c + wt d := by
  unfold Row at e
  have ee : (b:ℚ)^2 * c^2 * d^2 = (a:ℚ)^2 * (b^2*c^2+b^2*d^2+c^2*d^2) := by
    exact_mod_cast e
  unfold wt
  field_simp
  linarith only [ee]

lemma Row.small (e : Row a b c d) (ha : 0 < a) (hb : 2*a ≤ b) (hc : 2*a ≤ c)
    (hd : 2*a ≤ d) : False := by
  have he := e.sum ha (by omega) (by omega) (by omega)
  have f : 0 < 2*a := by omega
  have h := wt_mono f hb
  have i := wt_mono f hc
  have j := wt_mono f hd
  rw [wt_mul] at h i j
  norm_num at h i j
  linarith only [he, h, i, j, wt_pos ha]

lemma Row.bound (e : Row a p c d) (ha : 0 < a) (hp : a < p)
    (h : p ≤ c) (k : 2*p ≤ d) : 2*p ≤ 3*a := by
  by_contra! hbad
  have pp := ha.trans hp
  have he := e.sum ha pp (by omega) (by omega)
  have i := wt_mono pp h
  have j := wt_mono (by omega) k
  have l := wt_decr (by omega) hbad
  rw [wt_mul] at j
  rw [wt_mul,wt_mul] at l
  norm_num at j l
  linarith only [he,i,j,l]

def Sparse (m p : ℕ) : Prop :=
  0 < m ∧ ¬ 8 ∣ m ∧ ¬ 9 ∣ m ∧ 11 ≤ p ∧ p.Prime ∧
  ∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = 3 ∨ q = 7 ∨ p ≤ q

def Scale (n : ℕ) : Prop := ∃ i : ℕ, n = 7^i

lemma Scale.pos (s : Scale L) : 0 < L := by
  obtain ⟨i,rfl⟩ := s
  positivity

lemma Scale.lower {U : ℕ} (s : Scale L) (u : Scale U) (low : L < U) : 7*L ≤ U := by
  obtain ⟨i,rfl⟩ := s
  obtain ⟨j,rfl⟩ := u
  have ij : i < j := by
    by_contra! h
    exact low.not_ge (Nat.pow_le_pow_right (by decide) h)
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) ij

lemma Scale.cop (s : Scale L) (h : ¬7 ∣ t) : L.Coprime t := by
  obtain ⟨i,rfl⟩ := s
  exact ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr h).pow_left i

lemma Sparse.shape (S : Sparse m p) {k : ℕ} (am : a ∣ m) (ka : k ∣ a)
    (hk : k < p) (h : a < k*p) :
    ∃ U x : ℕ, Scale U ∧ x ∣ 12 ∧ 0 < x ∧ a = x*U := by
  obtain ⟨hm,h8,h9,_,_,sup⟩ := S
  have ha := Nat.pos_of_dvd_of_pos am hm
  obtain ⟨j,x,hx,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 7 (by decide)
  have xp : 0 < x := by by_contra! z; rw [show x = 0 by omega,mul_zero] at eq; omega
  refine ⟨7^j,x,⟨j,rfl⟩,?_,xp,eq.trans (mul_comm _ _)⟩
  have xa : x ∣ a := ⟨7^j,eq.trans (mul_comm _ _)⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q i hq qi
  by_cases z : i = 0
  · simp [z]
  have qx := (dvd_pow_self q z).trans qi
  rcases sup q hq (qx.trans (xa.trans am)) with rfl | rfl | rfl | pq
  · have il : i < 3 := by
      by_contra! ge
      exact h8 (((pow_dvd_pow 2 ge).trans qi).trans (xa.trans am))
    interval_cases i <;> decide
  · have il : i < 2 := by
      by_contra! ge
      exact h9 (((pow_dvd_pow 3 ge).trans qi).trans (xa.trans am))
    interval_cases i <;> decide
  · exact (hx qx).elim
  · have kp := Nat.pos_of_dvd_of_pos ka ha
    have co := hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt kp (hk.trans_le pq))
    have kaq := co.symm.mul_dvd_of_dvd_of_dvd ka (qx.trans xa)
    exact (h.not_ge ((Nat.mul_le_mul_left k pq).trans (Nat.le_of_dvd ha kaq))).elim

lemma Sparse.six (S : Sparse m p) (am : a ∣ m) (da : 6 ∣ a) (h : a < 3*p) :
    ∃ U, Scale U ∧ (a = 6*U ∨ a = 12*U) := by
  have := S.2.2.2.1
  obtain ⟨U,x,s,x12,xp,ax⟩ := S.shape am da (by omega) (by omega)
  rw [ax] at da ⊢
  have x6 := (s.cop (t := 6) (by decide)).symm.dvd_of_dvd_mul_right da
  have lim := Nat.le_of_dvd (by decide) x12
  rcases (show x = 6 ∨ x = 12 by omega) with rfl | rfl
  · exact ⟨U,s,Or.inl rfl⟩
  · exact ⟨U,s,Or.inr rfl⟩

lemma Row.gap (e : Row a b c d) (S : Sparse m p) (nb : ¬7 ∣ b)
    (cm : c ∣ m) (ac : a < c) (hd : 0 < d)
    (form : a = 6*L ∨ a = 12*L) : p ≤ c ∨ 2*a ≤ c := by
  by_cases h : p ≤ c
  · exact Or.inl h
  right
  have hp := S.2.2.2.1
  obtain ⟨U,x,s,x12,_,cx⟩ :=
    S.shape (k := 1) cm (one_dvd _) (by omega) (by omega)
  have hc : 0 < c := by omega
  have ua : U ∣ a := by
    apply (s.cop nb).dvd_of_dvd_mul_right
    obtain ⟨i,rfl⟩ := s
    exact e.inert hc hd (by decide : Nat.Prime 7) rfl ⟨x,cx.trans (mul_comm _ _)⟩
  have ul : U ∣ L := by
    rcases form with f | f
    · rw [f] at ua
      exact (s.cop (t := 6) (by decide)).dvd_of_dvd_mul_left ua
    · rw [f] at ua
      exact (s.cop (t := 12) (by decide)).dvd_of_dvd_mul_left ua
  have cv : c ∣ 2*a := by
    have cl : c ∣ 12*L := cx.symm ▸ Nat.mul_dvd_mul x12 ul
    rcases form with f | f
    · rwa [f, ← mul_assoc]
    · rw [f]; exact cl.trans (dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := cv
  by_cases z : k = 0
  · rw [z,mul_zero] at hk; omega
  by_cases o : k = 1
  · rw [o,mul_one] at hk; omega
  have hh := Nat.mul_le_mul_left c (show 2 ≤ k by omega)
  omega

def Active (m t : ℕ) : Prop := ∃ x, m = x*t ∧ x ∈ quadElems m

def Leg (m a b c d : ℕ) : Prop :=
  0 < a ∧ 2 ∣ a ∧ a ∣ m ∧ a < b ∧ a < c ∧ c < d ∧ b ≠ c ∧ b ≠ d ∧
  c ∣ m ∧ d ∣ m ∧ Row a b c d

lemma Active.cases (h : Active m t) (hm : 0 < m) :
    (∃ b c d, 2 ∣ t ∧ t < b ∧ b < c ∧ c < d ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ Row t b c d) ∨
    ∃ a c d, Leg m a t c d := by
  obtain ⟨x,xt,act⟩ := h
  obtain ⟨a,b,c,d,ha,ab,bc,cd,ea,am,bm,cm,dm,e,h⟩ := indices hm xt act
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,c,d,ea,ab,bc,cd,bm,cm,dm,e⟩
  · exact Or.inr ⟨a,c,d,ha,ea,am,ab,ab.trans bc,cd,bc.ne,(bc.trans cd).ne,cm,dm,e⟩
  · exact Or.inr ⟨a,b,d,ha,ea,am,ab.trans bc,ab,bc.trans cd,bc.ne',cd.ne,bm,dm,e.swap⟩
  · exact Or.inr ⟨a,b,c,ha,ea,am,ab.trans (bc.trans cd),ab,bc,
      (bc.trans cd).ne',cd.ne',bm,cm,e.flip.swap⟩

lemma Active.odd (h : Active m t) (hm : 0 < m) (odd : ¬2 ∣ t) :
    ∃ a c d, Leg m a t c d := by
  rcases h.cases hm with ⟨_,_,_,even,_⟩ | r
  · exact (odd even).elim
  · exact r

lemma Row.diff_coprime (e : Row a b c d) (hc : 0 < c) (hd : 0 < d)
    (lt : a < b) (co : a.Coprime b) (odd : (b-a) % 2 = 1) : (b-a) % 4 = 1 :=
  e.diff hc hd odd dvd_rfl lt
    (((Nat.coprime_sub_self_left lt.le).mpr co.symm).mul_right
      ((Nat.coprime_self_sub_left lt.le).mpr co))

lemma Row.prime_twice (e : Row a p c d) (ha : 0 < a) (ap : a < p)
    (pp : p.Prime) (pc : p < c) (cd : c < d) : 2*p ≤ d := by
  have div : p ∣ a^2*(p^2*c^2+p^2*d^2+c^2*d^2) := by
    rw [← show _ = _ from e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) _
  have pa := Nat.not_dvd_of_pos_of_lt ha ap
  have x := (pp.dvd_mul.mp div).resolve_left (fun h => pa (pp.dvd_of_dvd_pow h))
  have p2 : p ∣ p^2 := dvd_pow_self _ (by decide)
  have last := (Nat.dvd_add_right
    (dvd_add (dvd_mul_of_dvd_left p2 (c^2)) (dvd_mul_of_dvd_left p2 (d^2)))).mp x
  have f (n : ℕ) (ln : p < n) (pn : p ∣ n^2) : 2*p ≤ n := by
    obtain ⟨z,hz⟩ := pp.dvd_of_dvd_pow pn
    have := Nat.mul_le_mul_left p (show 2 ≤ z by
      by_contra! h
      have := Nat.mul_le_mul_left p (show z ≤ 1 by omega)
      omega)
    omega
  rcases pp.dvd_mul.mp last with h | h
  · exact (f c pc h).trans cd.le
  · exact f d (pc.trans cd) h

lemma Sparse.excludes (S : Sparse m p) (h : 2 ≤ q) (l : q ≤ 10) : ¬q ∣ p := by
  obtain ⟨_,_,_,hp,pp,_⟩ := S
  intro d
  have := pp.eq_one_or_self_of_dvd q d
  omega

lemma bump {k x n : ℕ} (dv : n ∣ x) (h : k*n < x) : (k+1)*n ≤ x := by
  obtain ⟨r,hr⟩ := dv
  rw [hr,mul_comm n] at h ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)

lemma Row.both (e : Row a p c d) (hc : 0 < c) (hd : 0 < d)
    (pp : p.Prime) (p3 : p % 4 = 3) (pa : ¬ p ∣ a) : p ∣ c ∧ p ∣ d := by
  have hp := pp.pos
  exact ⟨e.swap.transfer hp hd pp p3 pa dvd_rfl,
    e.flip.swap.transfer hp hc pp p3 pa dvd_rfl⟩

-- The bound 6p ≤ 7a is due to @NIGHTPURI, desk note 2578716.
lemma Row.tight (e : Row a p c d) (ha : 0 < a) (ap : a < p)
    (pp : p.Prime) (p3 : p % 4 = 3) (pc : p < c) (cd : c < d) : 6*p ≤ 7*a := by
  have hp := pp.pos
  obtain ⟨cv,dv⟩ := e.both (by omega) (by omega) pp p3
    (Nat.not_dvd_of_pos_of_lt ha ap)
  have hc : 2*p ≤ c := bump (k := 1) cv (by omega)
  have hd : 3*p ≤ d := bump (k := 2) dv (by omega)
  by_contra! hbad
  have he := e.sum ha hp (by omega) (by omega)
  have i := wt_mono (by omega) hc
  have j := wt_mono (by omega) hd
  have l := wt_decr (by omega) hbad
  rw [wt_mul] at i j
  rw [wt_mul,wt_mul] at l
  norm_num at i j l
  linarith only [he,i,j,l]

lemma localize (S : Sparse m p) (act : Active m p) :
    ∃ L, Scale L ∧ ((p % 4 = 3 ∧ 6*L < p ∧ p < 7*L) ∨
      (p % 4 = 1 ∧ 12*L < p ∧ p ≤ 18*L)) := by
  have hp := S.2.2.2.1
  have pp := S.2.2.2.2.1
  obtain ⟨a,c,d,ha,da,am,ap,ac,cd,ne,_,cm,dm,e⟩ :=
    act.odd S.1 (S.excludes (by decide) (by decide))
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have da3 : 3 ∣ a := by
    by_contra h
    exact S.excludes (q := 3) (by decide) (by decide) (e.three hc hd h)
  obtain ⟨L,s,f⟩ := S.six am (by omega) (by omega)
  have np7 : ¬7 ∣ p := S.excludes (by decide) (by decide)
  have cl := e.gap S np7 cm ac hd f
  have dl := e.flip.gap S np7 dm (ac.trans cd) hc f
  have small : p < 2*a := by
    by_contra! g
    exact e.small ha g (by omega) (by omega)
  have pc : p < c := by omega
  have co := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha ap)).symm
  have op := pp.eq_two_or_odd
  have rem := e.diff_coprime hc hd ap co (by omega)
  have od : L.Coprime 2 := s.cop (by decide)
  have nu : ¬2 ∣ L := Nat.prime_two.coprime_iff_not_dvd.mp od.symm
  refine ⟨L,s,?_⟩
  rcases f with f | f
  · have p3 : p % 4 = 3 := by omega
    have := e.tight ha ap pp p3 pc cd
    have ne' : p ≠ 7*L := fun k => np7 ⟨L,k⟩
    exact Or.inl ⟨p3,by omega,by omega⟩
  · have := e.bound ha ap pc.le (e.prime_twice ha ap pp pc cd)
    exact Or.inr ⟨by omega,by omega,by omega⟩

lemma Row.even (e : Row a b c d) (da : 2 ∣ a) : 2 ∣ b ∨ 2 ∣ c ∨ 2 ∣ d := by
  have dv : 2 ∣ b^2 * c^2 * d^2 := by
    unfold Row at e
    rw [e]
    exact dvd_mul_of_dvd_left (da.trans (dvd_pow_self _ (by decide))) _
  have f := Nat.prime_two
  rw [f.dvd_mul, f.dvd_mul] at dv
  rcases dv with (h|h)|h
  · exact Or.inl (f.dvd_of_dvd_pow h)
  · exact Or.inr (Or.inl (f.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inr (f.dvd_of_dvd_pow h))

lemma Row.normal (e : Row (2*p) b c d) (hp : 0 < p) (hb : 3*p ≤ b)
    (hc : 3*p < c) (hd : 6*p ≤ d) : False := by
  have he := e.sum (by omega) (by omega) (by omega) (by omega)
  have i := wt_mono (by omega) hb
  have j := wt_decr (by omega) hc
  have k := wt_mono (by omega) hd
  rw [wt_mul] at he i j k
  norm_num at he i j k
  linarith only [he,i,j,k]

lemma Sparse.high (S : Sparse m p) (s : Scale L) (low : 6*L < p)
    (am : a ∣ m) (ab : 2*p < a) {k : ℕ} (ka : k ∣ a) (kp : k < p)
    (small : a < k*p) : 7*L ∣ a := by
  obtain ⟨U,x,su,dx,_,ax⟩ := S.shape am ka kp small
  have xu := Nat.le_of_dvd (by decide) dx
  have le := Nat.mul_le_mul_right U xu
  have lu : L < U := by omega
  apply dvd_trans _ (show U ∣ a from ⟨x,ax.trans (mul_comm _ _)⟩)
  obtain ⟨i,rfl⟩ := s
  obtain ⟨j,rfl⟩ := su
  have ij : i < j := by
    by_contra! h
    exact lu.not_ge (Nat.pow_le_pow_right (by decide) h)
  rw [mul_comm, ← pow_succ]
  exact pow_dvd_pow _ ij

lemma Row.all_high (e : Row (2*p) b c d) (S : Sparse m p)
    (s : Scale L) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 7*L ∣ b ∨ 7*L ∣ c ∨ 7*L ∣ d) :
    7*L ∣ b ∧ 7*L ∣ c ∧ 7*L ∣ d := by
  obtain ⟨i,rfl⟩ := s
  have co : (7*7^i).Coprime (2*p) := by
    rw [mul_comm, ← pow_succ]
    exact ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
      (show ¬7 ∣ 2*p from fun h =>
        S.excludes (q := 7) (by decide) (by decide)
          ((((show Nat.Prime 7 by decide).dvd_mul).mp h).resolve_left (by decide)))).pow_left _
  have f {x y z : ℕ} (r : Row (2*p) x y z) (hy : 0 < y) (hz : 0 < z)
      (g : 7*7^i ∣ y) : 7*7^i ∣ x := by
    apply co.dvd_of_dvd_mul_left
    rw [mul_comm, ← pow_succ] at g ⊢
    exact r.inert hy hz (by decide : Nat.Prime 7) rfl g
  rcases h with h | h | h
  · exact ⟨h, f e.swap hb hd h, f e.flip.swap hb hc h⟩
  · exact ⟨f e hc hd h, h, f e.flip.swap.flip hc hb h⟩
  · exact ⟨f e.flip hd hc h, f e.swap.flip hd hb h, h⟩

lemma Sparse.jump (S : Sparse m p) (am : a ∣ m) (dv : 21*L ∣ a)
    (lt : c < a) {k : ℕ} (kc : k*(21*L) ≤ c)
    (forbid : 9 ∣ 21*(k+1) ∨ 5 ∣ 21*(k+1)) :
    (k+2)*(21*L) ≤ a := by
  have x := bump dv (kc.trans_lt lt)
  have ne : a ≠ (k+1)*(21*L) := by
    intro eq
    have dm : 21*(k+1) ∣ m := dvd_trans
      (show 21*(k+1) ∣ a from ⟨L,by rw [eq]; ring⟩) am
    rcases forbid with h | h
    · exact S.2.2.1 (h.trans dm)
    · have hp := S.2.2.2.1
      have := S.2.2.2.2.2 5 (by decide) (h.trans dm)
      omega
  exact bump dv (lt_of_le_of_ne x (Ne.symm ne))

lemma Row.exceptional (e : Row (2*p) b c d) (S : Sparse m p) (s : Scale L)
    (low : 6*L < p) (rng : p < 7*L ∨ (12*L < p ∧ p < 18*L))
    (ab : 2*p < b) (bc : b < c) (cd : c < d) (cm : c ∣ m) (dm : d ∣ m)
    (hb : 21*L ∣ b) (hc : 21*L ∣ c) (hd : 21*L ∣ d) : False := by
  have lp := s.pos
  have bp := Nat.le_of_dvd (show 0 < b by omega) hb
  have cc : 42*L ≤ c := by
    have := bump (k := 1) hc (by omega)
    omega
  rcases rng with u | ⟨u,v⟩
  · exact e.normal (by omega) (by omega) (by omega) (by omega)
  have bb : 42*L ≤ b := by
    have := bump (k := 1) hb (by omega)
    omega
  have cc' : 84*L ≤ c := by
    have := S.jump cm hc bc (k := 2) (by omega) (by decide)
    omega
  have dd : 126*L ≤ d := by
    have := S.jump dm hd cd (k := 4) (by omega) (by decide)
    omega
  have he := e.sum (by omega) (by omega) (by omega) (by omega)
  have i := wt_mono (by omega) bb
  have j := wt_mono (by omega) cc'
  have k := wt_mono (by omega) dd
  have l := wt_decr (a := 2*p) (b := 36*L) (by omega) (by omega)
  rw [wt_mul] at i j k l
  norm_num at i j k l
  linarith only [he,i,j,k,l]

lemma Row.no_diagonal (e : Row (2*p) b c d) (S : Sparse m p) (s : Scale L)
    (low : 6*L < p) (rng : p < 7*L ∨ (12*L < p ∧ p < 18*L))
    (ab : 2*p < b) (bc : b < c) (cd : c < d) (bm : b ∣ m) (cm : c ∣ m)
    (dm : d ∣ m) : False := by
  have hp := S.2.2.2.1
  have nb : ¬3 ∣ 2*p := fun h =>
    S.excludes (q := 3) (by decide) (by decide)
      ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have hb := e.three (by omega) (by omega) nb
  have hc := e.swap.three (by omega) (by omega) nb
  have hd := e.flip.swap.three (by omega) (by omega) nb
  by_cases h : 7*L ∣ b ∨ 7*L ∣ c ∨ 7*L ∣ d
  · obtain ⟨x,y,z⟩ := e.all_high S s (by omega) (by omega) (by omega) h
    have co : Nat.Coprime 3 (7*L) :=
      (show Nat.Coprime 3 7 by decide).mul_right (s.cop (by decide)).symm
    exact e.exceptional S s low rng ab bc cd cm dm
      (by rw [show 21*L = 3*(7*L) by ring]; exact co.mul_dvd_of_dvd_of_dvd hb x)
      (by rw [show 21*L = 3*(7*L) by ring]; exact co.mul_dvd_of_dvd_of_dvd hc y)
      (by rw [show 21*L = 3*(7*L) by ring]; exact co.mul_dvd_of_dvd_of_dvd hd z)
  have lb : 3*p ≤ b := by
    by_contra! h'
    exact h (Or.inl (S.high s low bm ab hb (by omega) h'))
  have ld : 6*p ≤ d := by
    by_contra! small
    apply h
    rcases e.even (dvd_mul_right _ _) with u|u|u
    · exact Or.inl (S.high (k := 6) s low bm ab (by omega) (by omega) (by omega))
    · exact Or.inr (Or.inl (S.high (k := 6) s low cm (by omega) (by omega)
        (by omega) (by omega)))
    · exact Or.inr (Or.inr (S.high (k := 6) s low dm (by omega) (by omega)
        (by omega) (by omega)))
  exact e.normal (by omega) lb (lb.trans_lt bc) ld

/-- A row containing 2p rules out the entire upper interval.
For a diagonal index 12U use the odd difference p-6U. -/
lemma upper (S : Sparse m p) (s : Scale L) (p1 : p % 4 = 1)
    (low : 12*L < p) (high : p ≤ 18*L) (act : Active m (2*p)) : False := by
  have hp := S.2.2.2.1
  have pp := S.2.2.2.2.1
  rcases act.cases S.1 with ⟨b,c,d,_,ab,bc,cd,bm,cm,dm,e⟩ | ⟨a,c,d,r⟩
  · exact e.no_diagonal S s (by omega) (Or.inr ⟨low,by omega⟩) ab bc cd bm cm dm
  obtain ⟨ha,ea,am,ab,ac,cd,_,_,cm,dm,e⟩ := r
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have na3 : ¬3 ∣ 2*p := fun h =>
    S.excludes (q := 3) (by decide) (by decide)
      ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have da3 : 3 ∣ a := by
    by_contra h
    exact na3 (e.three hc hd h)
  obtain ⟨U,u,f⟩ := S.six am (by omega) (by omega)
  have ul : U ≤ L := by
    by_contra! h
    have := s.lower u h
    omega
  have np7 : ¬7 ∣ 2*p := fun h =>
    S.excludes (q := 7) (by decide) (by decide)
      ((((show Nat.Prime 7 by decide).dvd_mul).mp h).resolve_left (by decide))
  have cl := e.gap S np7 cm ac hd f
  rcases f with f | f
  · exact e.small ha (by omega) (by omega) (by omega)
  · have h : 6*U < p := by omega
    have c0 := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (show 0 < 6*U by omega) h)).symm
    have c1 := (Nat.coprime_sub_self_left h.le).mpr c0.symm
    have c2 := (Nat.coprime_self_sub_left h.le).mpr c0
    have c3 : (p-6*U).Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    have co : (p-6*U).Coprime (a*(2*p)) := by
      rw [show a = 2*(6*U) by omega]
      exact (c3.mul_right c1).mul_right (c3.mul_right c2)
    have hdiff := e.diff hc hd (by omega) (show p-6*U ∣ 2*p-a from ⟨2,by omega⟩) ab co
    have odd : ¬2 ∣ U := Nat.prime_two.coprime_iff_not_dvd.mp (u.cop (by decide)).symm
    omega

lemma narrow_size (e : Row a (3*p) c d) (ha : 0 < a) (hp : 6*L < p)
    (lp : 0 < L) (pc : p ≤ c) (cd : c < d) : 4*L < a := by
  by_contra! h
  have he := e.sum ha (by omega) (by omega) (by omega)
  have i := wt_mono ha h
  have j := wt_mono (by omega) pc
  have k := wt_mono (show 0 < p by omega) (pc.trans cd.le)
  have l := wt_decr (by omega) hp
  rw [wt_mul] at he i l
  norm_num at he i l
  linarith only [he,i,j,k,l,wt_pos lp]

lemma twelve_excluded (e : Row (12*L) (3*p) c d) (lp : 0 < L)
    (lo : 6*L < p) (hi : p < 7*L) (ac : 12*L < c)
    (cd : c < d) (pc : p ∣ c) (pd : p ∣ d) (ne : 3*p ≠ c) : False := by
  have he := e.sum (by omega) (by omega) (by omega) (by omega)
  have c2 : 2*p ≤ c := bump (k := 1) pc (by omega)
  have h : c ≠ 2*p := by
    intro ce
    rw [ce,wt_mul,wt_mul 3,wt_mul 2] at he
    have j := wt_decr (by omega) hi
    rw [wt_mul] at j
    norm_num at he j
    linarith only [he,j,wt_pos lp,wt_pos (show 0 < d by omega)]
  have c3 : 3*p ≤ c := bump (k := 2) pc (by omega)
  have c4 : 4*p ≤ c := bump (k := 3) pc (by omega)
  have d5 : 5*p ≤ d := bump (k := 4) pd (by omega)
  have i := wt_mono (by omega) c4
  have j := wt_mono (by omega) d5
  have k := wt_decr (by omega) lo
  rw [wt_mul,wt_mul] at he
  rw [wt_mul] at i j k
  norm_num at he i j k
  linarith only [he,i,j,k,wt_pos lp]

lemma endgame (S : Sparse m p) (s : Scale L) (lo : 6*L < p) (hi : p < 7*L)
    (e : p^2 = 40*L^2 + 3^2) : False := by
  have hp := S.2.2.2.1
  have lp := s.pos
  have big : 7 ≤ L := by
    have := (show Scale 1 from ⟨0,rfl⟩).lower s (by omega)
    omega
  have h : (p-3)*(p+3) = 40*L*L := by
    have h1 : p-3+3 = p := by omega
    generalize p-3 = n at *
    rw [← h1] at e ⊢
    nlinarith only [e]
  have dvd : L ∣ (p-3)*(p+3) := by rw [h]; exact dvd_mul_left _ _
  have split : L ∣ p-3 ∨ L ∣ p+3 := by
    by_cases y : 7 ∣ p-3
    · exact Or.inl ((s.cop (show ¬7 ∣ p+3 by omega)).dvd_of_dvd_mul_right dvd)
    · exact Or.inr ((s.cop y).dvd_of_dvd_mul_left dvd)
  rcases split with h | h
  · have x := bump (k := 5) h (by omega)
    have y : p-3 = 6*L := by
      by_contra ne
      have := bump (k := 6) h (by omega)
      omega
    exact S.excludes (q := 3) (by decide) (by decide) (by omega)
  · have x := bump (k := 6) h (by omega)
    have y : p+3 = 7*L := by
      by_contra ne
      have := bump (k := 7) h (by omega)
      omega
    have n := S.excludes (q := 2) (by decide) (by decide)
    have o : ¬2 ∣ L := Nat.prime_two.coprime_iff_not_dvd.mp (s.cop (by decide)).symm
    omega

lemma six_excluded (S : Sparse m p) (s : Scale L) (lo : 6*L < p) (hi : p < 7*L)
    (e : Row (6*L) (3*p) p d) (hd : 0 < d) (pd : p ∣ d) : False := by
  have hp := S.2.2.2.1
  obtain ⟨t,rfl⟩ := pd
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hd; omega)
  have he : p^2 * t^2 = 40*L^2 * t^2 + (6*L)^2 := by
    unfold Row at e
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*p^4 by positivity)
    linarith only [e]
  have dt : t^2 ∣ (6*L)^2 := (Nat.dvd_add_right (dvd_mul_left (t^2) (40*L^2))).mp
    (he ▸ dvd_mul_left (t^2) (p^2) : t^2 ∣ 40*L^2 * t^2 + (6*L)^2)
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dt
  have eq : p^2 = 40*L^2+w^2 := by
    rw [hw,mul_pow, mul_comm (t^2) (w^2), ← add_mul] at he
    exact Nat.eq_of_mul_eq_mul_right (by positivity) he
  have nw : ¬7 ∣ w := by
    intro h
    have np := S.excludes (q := 7) (by decide) (by decide)
    have h1 : 7 ∣ 6*L := h.trans ⟨t,hw.trans (mul_comm _ _)⟩
    have h2 := ((show Nat.Prime 7 by decide).dvd_mul.mp h1).resolve_left (by decide)
    apply np
    apply (show Nat.Prime 7 by decide).dvd_of_dvd_pow (n := 2)
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right (h2.trans (dvd_pow_self _ (by decide))) _)
      (h.trans (dvd_pow_self _ (by decide)))
  have d6 := (s.cop nw).symm.dvd_of_dvd_mul_right
    (show w ∣ 6*L from ⟨t,hw.trans (mul_comm _ _)⟩)
  have ub := Nat.le_of_dvd (by decide) d6
  have op := S.excludes (q := 2) (by decide) (by decide)
  have np := S.excludes (q := 3) (by decide) (by decide)
  have nl : ¬3 ∣ L := Nat.prime_three.coprime_iff_not_dvd.mp (s.cop (by decide)).symm
  have m3 := congrArg (fun x : ℕ => x%3) eq
  change _ % 3 = _ % 3 at m3
  rw [Nat.add_mod,Nat.mul_mod,sq3,sq3,sq3, if_neg np,if_neg nl] at m3
  have w3 : 3 ∣ w := by split at m3 <;> first | assumption | contradiction
  have w2 : ¬2 ∣ w := by
    intro h
    apply op
    apply Nat.prime_two.dvd_of_dvd_pow (n := 2)
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_left (by decide : 2 ∣ 40) _)
      (h.trans (dvd_pow_self _ (by decide)))
  rw [show w = 3 by omega] at eq
  exact endgame S s lo hi eq

lemma force_six (S : Sparse m p) (s : Scale L) (p3 : p % 4 = 3)
    (hi : p < 7*L) (e : Row a (3*p) c d) (ac : a < c) (cd : c < d)
    (low : 4*L < a) (ab : a < 3*p) (am : a ∣ m) (da : 2 ∣ a)
    (na : ¬p ∣ a) : 6 ∣ a := by
  have hp := S.2.2.2.1
  have pp := S.2.2.2.2.1
  by_contra no
  have n3 : ¬3 ∣ a := by omega
  have co : a.Coprime (3*p) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr n3).mul_left
      (pp.coprime_iff_not_dvd.mpr na)).symm
  have := e.diff_coprime (by omega) (by omega) ab co (by omega)
  have da4 : 4 ∣ a := by omega
  obtain ⟨U,x,u,dx,_,ax⟩ := S.shape am da4 (by omega) (by omega)
  have fx := (u.cop (t := 4) (by decide)).symm.dvd_of_dvd_mul_right
    (show 4 ∣ x*U by rwa [← ax])
  have nx : ¬3 ∣ x := fun h => n3 (h.trans ⟨U,ax⟩)
  have xl := Nat.le_of_dvd (by decide) dx
  have x4 : x = 4 := by
    interval_cases x <;> omega
  rw [x4] at ax
  have := s.lower u (by omega)
  omega

lemma lower (S : Sparse m p) (s : Scale L) (p3 : p % 4 = 3)
    (lo : 6*L < p) (hi : p < 7*L) (act : Active m (3*p)) : False := by
  have hp := S.2.2.2.1
  have pp := S.2.2.2.2.1
  have lp := s.pos
  obtain ⟨a,c,d,ha,da,am,ab,ac,cd,bc,bd,cm,dm,e⟩ := act.odd S.1 (by omega)
  have na : ¬p ∣ a := by
    intro h
    obtain ⟨z,hz⟩ := h
    have z2 : z < 3 := Nat.lt_of_mul_lt_mul_left (by rw [← hz, mul_comm p]; omega : p*z < p*3)
    have eq : a = 2*p := by interval_cases z <;> norm_num at hz <;> omega
    rw [eq] at e ac
    have pm : 3*p ∣ m := by obtain ⟨x,hx,_⟩ := act; exact ⟨x,hx.trans (mul_comm _ _)⟩
    rcases lt_or_gt_of_ne bc with i | i
    · exact e.no_diagonal S s lo (Or.inl hi) (by omega) i cd pm cm dm
    rcases lt_or_gt_of_ne bd with j | j
    · exact e.swap.no_diagonal S s lo (Or.inl hi) ac i j cm pm dm
    · exact e.swap.flip.no_diagonal S s lo (Or.inl hi) ac cd j cm dm pm
  have cv := e.swap.transfer (by omega) (by omega) pp p3 na (dvd_mul_left _ _)
  have dv := e.flip.swap.transfer (by omega) (by omega) pp p3 na (dvd_mul_left _ _)
  have pc := Nat.le_of_dvd (show 0 < c by omega) cv
  have low := narrow_size e ha lo lp pc cd
  have sixa := force_six S s p3 hi e ac cd low ab am da na
  obtain ⟨U,u,f⟩ := S.six am sixa ab
  have ul : U = L := by
    rcases lt_trichotomy U L with h | h | h
    · have := u.lower s h
      omega
    · exact h
    · have := s.lower u h
      omega
  subst U
  rcases f with rfl | rfl
  · have eq : c = p := by
      by_contra ne
      have := bump (k := 1) cv (by omega)
      exact e.small ha (by omega) (by omega) (by omega)
    rw [eq] at e
    exact six_excluded S s lo hi e (by omega) dv
  · exact twelve_excluded e lp lo hi ac cd cv dv bc

/-- The three coindices cannot occur simultaneously, even in three different boxes. -/
theorem obstruction (S : Sparse m p) : ¬ (Active m p ∧ Active m (2*p) ∧ Active m (3*p)) := by
  rintro ⟨h1,h2,h3⟩
  obtain ⟨L,s,⟨r,l,u⟩|⟨r,l,u⟩⟩ := localize S h1
  · exact lower S s r l u h3
  · exact upper S s r l u h2

theorem missing (S : Sparse m p) (dv : 6 ∣ m) (pm : p ∣ m) :
    ∃ f t : ℕ, (t = p ∨ t = 2*p ∨ t = 3*p) ∧ m = f*t ∧ f ∉ quadElems m := by
  have two := dvd_trans (by decide : 2 ∣ 6) dv
  have three := dvd_trans (by decide : 3 ∣ 6) dv
  have pp := S.2.2.2.2.1
  have h := S.2.2.2.1
  have d2 := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 2) (by omega))).symm.mul_dvd_of_dvd_of_dvd two pm
  have d3 := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 3) (by omega))).symm.mul_dvd_of_dvd_of_dvd three pm
  by_contra! no
  apply obstruction S
  have go (k : ℕ) (d : k ∣ m) (alt : k = p ∨ k = 2*p ∨ k = 3*p) : Active m k := by
    obtain ⟨f,hf⟩ := d
    have eq := hf.trans (mul_comm _ _)
    exact ⟨f,eq,no f k alt eq⟩
  exact ⟨go p pm (Or.inl rfl),go (2*p) d2 (Or.inr (Or.inl rfl)),
    go (3*p) d3 (Or.inr (Or.inr rfl))⟩

theorem gap (hm : 0 < m) (h6 : 6 ∣ m) (h8 : ¬8 ∣ m) (h9 : ¬9 ∣ m)
    (h5 : ¬5 ∣ m) (big : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 11 ≤ p) :
    ∃ f : ℕ, f ∣ m ∧ 6*f ≤ m ∧ f ∉ quadElems m := by
  let P := {p : ℕ | p.Prime ∧ p ∣ m ∧ 11 ≤ p}
  let p := sInf P
  obtain ⟨pp,pm,p11⟩ : p ∈ P := Nat.sInf_mem big
  have S : Sparse m p := by
    refine ⟨hm,h8,h9,p11,pp,?_⟩
    intro q hq qm
    by_cases large : 11 ≤ q
    · exact Or.inr (Or.inr (Or.inr (Nat.sInf_le (show q ∈ P from ⟨hq,qm,large⟩))))
    have ne : q ≠ 5 := fun e => h5 (e ▸ qm)
    have small : ∀ x : Fin 11, x.val.Prime → x.val ≠ 5 →
        x.val = 2 ∨ x.val = 3 ∨ x.val = 7 := by decide
    have : q = 2 ∨ q = 3 ∨ q = 7 := small ⟨q,by omega⟩ hq ne
    omega
  obtain ⟨f,t,alt,eq,hf⟩ := missing S h6 pm
  refine ⟨f,⟨t,eq⟩,?_,hf⟩
  rw [eq,mul_comm f t]
  exact Nat.mul_le_mul_right f (by omega)

end ThreeCoindices

theorem OMA.solution : OMA.R_oeis_a335654_R1_H1_R1.H2 := by
  intro m hm h42 h8 h9 h5 big _
  exact ThreeCoindices.gap hm (dvd_trans (by decide : 6 ∣ 42) h42) h8 h9 h5 big
