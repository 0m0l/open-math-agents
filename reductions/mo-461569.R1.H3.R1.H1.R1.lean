import OMAReductions.R_mo_461569_R1_H3_R1
import Mathlib

/-!
## The two-and-three pattern in squares ending in 04

We prove that x² = 2·10^a + 3·10^b + 4 forces x ≤ 48, even if a=b.
The initial sieve puts (a,b) in the classes of (0,0), (0,1), (1,2)
or (3,2) modulo 3360. These pairs really give squares, so a fixed
coprime sieve cannot eliminate all their lifts.

Write the exponent differences from the corresponding seed as 2^k u
and 2^k v with k ≥ 5, 105 dividing both u,v and at least one odd.
For r dividing 105 put t = 10^(r·2^k). Negative Jacobi symbols
modulo t+1 and t²+1 exclude all but one pattern. The cycle checks
adapt our mo-461569.R1.H3.R1.H4 argument to the new coefficients.

In the last pattern, use t⁴+1. Multiplying the square by t² gives
4t²−2t+3 or 4t²+2t−3 modulo t⁴+1. Reciprocity reduces these two
tests to fixed numerators 449 and 17, respectively.

The two-and-three argument is reused from our sibling reduction #296048.
For the one-and-four pattern the positive sign forces x = L+2 whenever
the larger exponent is even. Only an odd larger exponent can remain.
-/
open scoped NumberTheorySymbols
namespace OMA.R_mo_461569_R1_H3_R1_H1_R1

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]

private def rs := [1,3,5,15,7,21,35,105]

private def pm (z r m : ℕ) := z^r % m

private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]

private def simple (p z : ℕ) := rs.any fun r => hit p ((pm z r (4*p) + 1) % (4*p))

private def lin (c d i l z : ℕ) := rs.any fun r =>
  let p := c*c+d*d
  let m := 4*p*l
  hit p (((d*pm z r m + (if i*r%4=1 then c else m-c)) % m)/l)

private def step (m z : ℕ) := z*z%m
private def scan (f : ℕ → Bool) (m w : ℕ) : ℕ → ℕ → Bool
  | 0, z => f z && step m z == w
  | n+1,z => f z && scan f m w n (step m z)

private def Path (f : ℕ → Bool) (m z w : ℕ) : Prop :=
  ∀ k : ℕ, f ((step m)^[k] z) = true ∨ ∃ j < k, (step m)^[k] z = (step m)^[j] w

private theorem segment {f : ℕ → Bool} {m z w n : ℕ} (h : scan f m w n z = true) :
    Path f m z w := by
  induction n generalizing z with
  | zero =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at h
    rintro (_|k)
    · exact .inl h.1
    · exact .inr ⟨k,by omega,by rw [Function.iterate_succ_apply,h.2]⟩
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rintro (_|k)
    · exact .inl h.1
    · rw [Function.iterate_succ_apply]
      rcases ih h.2 k with a|⟨j,hj,e⟩
      · exact .inl a
      · exact .inr ⟨j,by omega,e⟩

private theorem Path.join {f : ℕ → Bool} {m z w u : ℕ}
    (h : Path f m z w) (g : Path f m w u) : Path f m z u := by
  intro k
  rcases h k with a|⟨j,hj,e⟩
  · exact .inl a
  rw [e]
  rcases g j with b|⟨i,hi,t⟩
  · exact .inl b
  exact .inr ⟨i,by omega,t⟩

private theorem cycle {f : ℕ → Bool} {m z : ℕ} (h : Path f m z z) (n : ℕ) :
    f ((step m)^[n] z) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases h n with a|⟨j,hj,e⟩
    · exact a
    rw [e]; exact ih j hj

private theorem states {f : ℕ → Bool} {m : ℕ}
    (h : ∀ n : ℕ, f ((step m)^[n] (10^32%m)) = true)
    (k : ℕ) (hk : 5 ≤ k) : f (10^(2^k)%m) = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices (step m)^[n] (10^32%m) = 10^(2^(5+n))%m by rw [← this]; exact h n
  clear h hk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, pow_succ (2:ℕ), pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm
private theorem divisor {r : ℕ} (hr : r ∈ rs) : r ∣ 105 := by
  have h : ∀ i ∈ rs, i ∣ 105 := by decide
  exact h _ hr

private theorem hit_full {p b : ℕ} (h : hit p (b%(4*p)) = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  rw [jacobiSym.mod_right' p (Nat.odd_iff.mpr hb)]
  apply hit_ok h
  rwa [Nat.mod_mod_of_dvd _ (show 2 ∣ 4*p from dvd_mul_of_dvd_left (by decide) _)]

private theorem simple_ok {p k : ℕ} (hk : 5 ≤ k)
    (cert : ∀ n : ℕ, (simple p) ((step (4*p))^[n] (10^32%(4*p))) = true) :
    ∃ r : ℕ, r ∣ 105 ∧ J(p | 10^(2^k*r)+1) = -1 := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (states cert k hk)
  refine ⟨r, divisor hr, hit_full ?_ ?_⟩
  · rw [pow_mul]
    have he : (10^(2^k))^r ≡ pm (10^(2^k)%(4*p)) r (4*p) [MOD 4*p] := by
      unfold Nat.ModEq pm
      rw [Nat.mod_mod, Nat.pow_mod]
    rw [show _ % (4*p) = _ % (4*p) from he.add (Nat.ModEq.refl 1)]
    exact h
  · have hpos := Nat.pos_of_dvd_of_pos (divisor hr) (by decide)
    have h4 : 4 ∣ (10:ℕ)^(2^k*r) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
      (pow_dvd_pow _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
                         exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hpos)))
    omega
private theorem times {k r : ℕ} (hk : 5 ≤ k) (hr : r ∣ 105) :
    4 ∣ 10^(2^k*r) ∧ 5 ∣ 10^(2^k*r) ∧ 100 ≤ (10:ℕ)^(2^k*r) := by
  have hp := Nat.pos_of_dvd_of_pos hr (by decide)
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he : 2 ≤ 2^k*r := le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)
  have hd := pow_dvd_pow 10 he
  exact ⟨dvd_trans (by decide) hd, dvd_trans (by decide) hd,
    Nat.pow_le_pow_right (by decide : 0 < 10) he⟩

private theorem flip {p : ℕ} {a : ℤ} (h : p%4=1) :
    J(-a | p) = J(a | p) := by
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_mod_four, h]
  simp

private theorem linearQR {c d t D : ℕ} (ht : 4 ∣ t) (ho : D%2=1) (hlt : c < d*t)
    (hd : D ∣ d*t+c ∨ D ∣ d*t-c) (h : J(↑(c*c+d*d) | D) = -1) :
    J(D | t^2+1) = -1 := by
  have he : d^2*(t^2+1) ≡ c*c+d*d [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rcases hd with hd|hd
    · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hz
      linear_combination ((d : ZMod D)*(t : ZMod D)-(c : ZMod D))*hz
    · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub hlt.le, Nat.cast_mul] at hz
      linear_combination ((d : ZMod D)*(t : ZMod D)+(c : ZMod D))*hz
  have he' : J(↑(d^2*(t^2+1) : ℕ) | D) = J(↑(c*c+d*d) | D) := by
    apply jacobiSym.mod_left'
    unfold Nat.ModEq at he; rw [← Int.natCast_mod, ← Int.natCast_mod, he]
  have hm : (t^2+1)%4=1 := by
    have : 4 ∣ t^2 := dvd_pow ht (by decide)
    omega
  rw [h, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left] at he'
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr ho) hm]
  rcases jacobiSym.trichotomy (↑(t^2+1 : ℕ)) D with e|e|e
  · rw [e] at he'; norm_num at he'
  · rw [e] at he'; nlinarith [sq_nonneg J(↑d | D)]
  · exact e

private theorem linear_ok {c d i l k : ℕ} (hk : 5 ≤ k)
    (hc : (l=1 ∧ c%2=1) ∨ (l=4 ∧ c=4)) (hl : c < d*100)
    (cert : ∀ n : ℕ, lin c d i l ((step (4*(c*c+d*d)*l))^[n] (10^32%(4*(c*c+d*d)*l))) = true) :
    ∃ r : ℕ, r ∣ 105 ∧
      let t := (10:ℕ)^(2^k*r)
      J((if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t) | t^2+1) = -1 := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (states cert k hk)
  refine ⟨r, divisor hr, ?_⟩
  let t := (10:ℕ)^(2^k*r)
  let m := 4*(c*c+d*d)*l
  have ht := times hk (divisor hr)
  have hd : c < d*t := lt_of_lt_of_le hl (Nat.mul_le_mul_left d ht.2.2)
  have hdiv : 4 ∣ d*t := dvd_mul_of_dvd_right ht.1 _
  have cm : c ≤ m := by unfold m; rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> nlinarith
  have hm : t ≡ pm (10^(2^k)%m) r m [MOD m] := by
    unfold Nat.ModEq pm t
    rw [pow_mul, Nat.mod_mod, Nat.pow_mod]
  let D := if i*r%4=1 then d*t+c else d*t-c
  have h8 : 8 ∣ d*t := by
    have H := Nat.pos_of_dvd_of_pos (divisor hr) (by decide)
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact dvd_mul_of_dvd_right (dvd_trans (by decide : 8 ∣ (10:ℕ)^3)
      (pow_dvd_pow _ (le_trans (by omega) (Nat.le_mul_of_pos_right _ H)))) _
  have ho : (D/l)%2=1 := by
    unfold D
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split <;> omega
  have e : D ≡ d*pm (10^(2^k)%m) r m + (if i*r%4=1 then c else m-c) [MOD m] := by
    apply Nat.ModEq.trans _ ((hm.mul_left d).add (Nat.ModEq.refl _))
    unfold D
    split
    · exact Nat.ModEq.refl _
    · rw [show d*t+(m-c)=d*t-c+m by omega]
      unfold Nat.ModEq; rw [Nat.add_mod_right]
  have q : J(↑(c*c+d*d) | D/l) = -1 := by
    apply hit_full _ ho
    rw [← Nat.mod_mul_left_div_self]
    change hit _ (D%m/l) = true
    rw [show _ % m = _ % m from e]
    exact h
  have dv : D/l ∣ D := by
    apply Nat.div_dvd_of_dvd
    unfold D
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split <;> omega
  have side : D/l ∣ d*t+c ∨ D/l ∣ d*t-c := by
    unfold D at dv ⊢
    split_ifs at dv ⊢ <;> first | exact .inl dv | exact .inr dv
  have u0 := linearQR (t:=t) ht.1 ho hd side q
  have u : J(D | t^2+1) = -1 := by
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
    · simpa using u0
    · have oddM : Odd (t^2+1) := Nat.odd_iff.mpr (by have : 4 ∣ t^2 := dvd_pow ht.1 (by decide); omega)
      have hd4 : D = 4*(D/4) := by unfold D; split <;> omega
      rw [hd4, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.at_four oddM, one_mul]
      exact u0
  change J((if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t) | t^2+1) = -1
  unfold D at u
  split_ifs at u ⊢
  · rw [Nat.cast_add, Nat.cast_mul, add_comm] at u; exact u
  · have m4 : (t^2+1)%4=1 := by
      have : 4 ∣ t^2 := dvd_pow ht.1 (by decide)
      omega
    rw [Nat.cast_sub hd.le, Nat.cast_mul] at u
    rw [← neg_sub, flip m4]
    exact u

private lemma oddr {r : ℕ} (hr : r ∣ 105) : r%2 = 1 := by
  by_contra h
  have hd : 2 ∣ r := by omega
  exact (by decide : ¬2 ∣ (105:ℕ)) (hd.trans hr)

private lemma power {M k r u : ℕ} (hr : r ∣ 105) (hu : 105 ∣ u)
    (w : ZMod M) (h : (10:ZMod M)^(2^k*r) = w) :
    (10:ZMod M)^(2^k*u) = w^(u/r) := by
  obtain ⟨y,rfl⟩ := hr.trans hu
  rw [← mul_assoc, pow_mul, h, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hr (by decide))]

private lemma signPow {M k r u : ℕ} (hr : r ∣ 105) (hu : 105 ∣ u)
    (h : (10:ZMod M)^(2^k*r) = -1) :
    (10:ZMod M)^(2^k*u) = (-1)^(u%2) := by
  have hq : u%2 = (u/r)%2 := by
    conv_lhs => rw [← Nat.mul_div_cancel' (hr.trans hu), Nat.mul_mod, oddr hr, one_mul, Nat.mod_mod]
  rw [power hr hu _ h, hq]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem simpleReject {k u v x A B p : ℕ} (hk : 5 ≤ k)
    (hu : 105 ∣ u) (hv : 105 ∣ v)
    (e : x^2 = 2*10^(A + 2^k*u) + 3*10^(B + 2^k*v) + 4)
    (cert : ∀ n : ℕ, (simple p) ((step (4*p))^[n] (10^32%(4*p))) = true)
    (eq : 2*((10:ℤ)^A * (-1)^(u%2)) + 3*(10^B * (-1)^(v%2)) + 4 = p ∨
          2*((10:ℤ)^A * (-1)^(u%2)) + 3*(10^B * (-1)^(v%2)) + 4 = -(p:ℤ)) : False := by
  obtain ⟨r,hr,h⟩ := simple_ok hk cert
  let M := (10:ℕ)^(2^k*r)+1
  have m4 : M%4=1 := by have := (times hk hr).1; unfold M; omega
  have hh : (10:ZMod M)^(2^k*r) = -1 := by
    have hz : (M : ZMod M) = 0 := ZMod.natCast_self _
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast hz
  let y := 2*((10:ℤ)^A * (-1)^(u%2)) + 3*(10^B * (-1)^(v%2)) + 4
  have hy : J(y | M) = -1 := by
    change y = p ∨ y = -(p:ℤ) at eq
    rcases eq with q|q
    · rw [q]; exact h
    · rw [q, flip m4]; exact h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hy
  refine ⟨x, ?_⟩
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) e
  push_cast at hx
  rw [pow_add, pow_add _ B, signPow hr hu hh, signPow hr hv hh] at hx
  unfold y
  push_cast
  rw [← sq, hx]

private theorem fourth {M k r u : ℕ} (hr : r ∣ 105) (hu : 105 ∣ u)
    {w : ZMod M} (h : (10:ZMod M)^(2^k*r) = w) (h2 : w^2 = -1) :
    (10:ZMod M)^(2^k*u) = w^((u%4)*r%4) := by
  have hr2 : r*r ≡ 1 [MOD 4] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    have := oddr hr
    rcases (by omega : r%4=1 ∨ r%4=3) with e|e <;> rw [e]
  have hy : (u%4)*r%4 = u/r%4 := by
    have hc := hr2.mul_right (u/r)
    rw [one_mul, mul_assoc, Nat.mul_div_cancel' (hr.trans hu), mul_comm] at hc
    exact (show u%4 * r ≡ u*r [MOD 4] from (Nat.mod_modEq _ _).mul_right _).trans hc
  have h4 : w^4 = 1 := by rw [show 4=2*2 by decide, pow_mul,h2,neg_one_sq]
  rw [power hr hu _ h, hy]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 4]
  rw [pow_add, pow_mul, h4, one_pow, mul_one]

private def re (n : ℕ) : ℤ := if n=0 then 1 else if n=2 then -1 else 0
private def im (n : ℕ) : ℤ := if n=1 then 1 else if n=3 then -1 else 0

private lemma parts {M : ℕ} (w : ZMod M) (h : w^2 = -1) (u r : ℕ) :
    w^((u%4)*r%4) = (re (u%4*(r%4)%4) : ZMod M) + (im (u%4*(r%4)%4) : ZMod M)*w := by
  rw [← Nat.mul_mod_mod (u%4) r 4]
  have hw : w^3 = -w := by rw [pow_succ,h,neg_one_mul]
  have ht := Nat.mod_lt (u%4*(r%4)) (by decide : 0<4)
  generalize u%4*(r%4)%4 = z at *
  interval_cases z <;> norm_num [re,im,h,hw]

private def matchLin (A B i j c d a : ℕ) (g : ℤ) : Prop :=
  ∀ r ∈ [1,3], 2*(10:ℤ)^A*re (i*r%4) + 3*10^B*re (j*r%4)+4 = g*c ∧
    2*(10:ℤ)^A*im (i*r%4) + 3*10^B*im (j*r%4) = g*(if a*r%4=1 then (d:ℤ) else -(d:ℤ))

private instance (A B i j c d a : ℕ) (g : ℤ) : Decidable (matchLin A B i j c d a g) := by
  unfold matchLin; infer_instance

private theorem linReject {k u v x A B c d i l : ℕ} {g : ℤ} (hk : 5 ≤ k)
    (hu : 105 ∣ u) (hv : 105 ∣ v)
    (e : x^2 = 2*10^(A + 2^k*u) + 3*10^(B + 2^k*v) + 4)
    (hc : (l=1 ∧ c%2=1) ∨ (l=4 ∧ c=4)) (hl : c < d*100)
    (cert : ∀ n : ℕ, lin c d i l ((step (4*(c*c+d*d)*l))^[n] (10^32%(4*(c*c+d*d)*l))) = true)
    (hg : g=1 ∨ g=2 ∨ g= -2) (par : matchLin A B (u%4) (v%4) c d i g) : False := by
  obtain ⟨r,hr,h⟩ := linear_ok hk hc hl cert
  let t := (10:ℕ)^(2^k*r)
  let M := t^2+1
  let y : ℤ := if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t
  change J(y | M) = -1 at h
  have hh : (10:ZMod M)^(2^k*r) = t := by unfold t; push_cast; rfl
  have h2 : (t:ZMod M)^2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self M)
  have m8 : M%8=1 := by
    have := (times hk hr).1
    have he : 8 ∣ t^2 := by rw [sq]; exact dvd_trans (by decide : 8 ∣ (4:ℕ)*4) (Nat.mul_dvd_mul this this)
    unfold M; omega
  have hJ : J(2 | M) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight,
        show M%2=1 by omega, m8]; decide
  have hj : J(g*y | M) = -1 := by
    rw [jacobiSym.mul_left,h]
    rcases hg with rfl|rfl|rfl
    · simp
    · rw [hJ,one_mul]
    · rw [flip (by omega),hJ,one_mul]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨x,?_⟩
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) e
  push_cast at hx
  rw [pow_add, pow_add _ B, fourth hr hu hh h2, fourth hr hv hh h2,
      parts _ h2, parts _ h2] at hx
  have rr : r%4 ∈ [1,3] := by simp; have := oddr hr; omega
  obtain ⟨a,b⟩ := par _ rr
  rw [Nat.mul_mod_mod i r 4] at b
  have he : g*y = 2*(10:ℤ)^A*(re (u%4*(r%4)%4)+im (u%4*(r%4)%4)*t) +
      3*10^B*(re (v%4*(r%4)%4)+im (v%4*(r%4)%4)*t)+4 := by
    unfold y
    split_ifs at b ⊢ <;> linear_combination -a - (t:ℤ)*b
  rw [he, ← sq,hx]
  push_cast
  ring
private theorem reduceJ {a b : ℤ} {m : ℕ} (c : ℤ) (e : a=b+c*m) :
    J(a | m) = J(b | m) := by
  apply jacobiSym.mod_left'
  rw [e, Int.add_mul_emod_self_right]

private theorem jac64 {F : ℕ} (h : F%2=1) : J(64 | F) = 1 := by
  rw [show (64:ℤ)=4^3 by decide,jacobiSym.pow_left,jacobiSym.at_four (Nat.odd_iff.mpr h)]
  decide

private theorem toQuartic {t F D : ℕ} {u : ℤ} (hm : (t^4+1)%4=1) (ho : F%2=1)
    (q : ℤ) (e : 64*((t:ℤ)^4+1) = u*D+q*F) (hu : J(u | F) * J(D | F) = -1)
    : J(F | t^4+1) = -1 := by
  have h := reduceJ q e
  rw [jacobiSym.mul_left,jac64 ho,one_mul,jacobiSym.mul_left,hu] at h
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr ho) hm]
  push_cast
  exact h

private theorem quarticA {t F : ℕ} (ht : 100 ≤ t) (h8 : 8 ∣ t)
    (ht4 : t%449=1) (hf : F+2*t=4*t^2+3) : J(F | t^4+1) = -1 := by
  let D := 5*t-11
  have d : D+11=5*t := by unfold D; omega
  have h4 : 4 ∣ 4*t^2 := dvd_mul_right _ _
  have f4 : F%4=3 := by omega
  have h8' : 8 ∣ 4*t^2 := dvd_mul_of_dvd_right (dvd_pow h8 (by decide)) _
  have f8 : F%8=3 := by omega
  have d4 : D%4=1 := by omega
  have d449 : D%449=443 := by omega
  have hn : J(449 | D) = -1 := by
    have H := hit_ok (p:=443) (b:=449) (by decide +kernel) (by decide)
    have h : J(D | 449) = J(↑(443:ℕ) | 449) := by
      apply jacobiSym.mod_left'
      exact_mod_cast (show D%449 = 443%449 by omega)
    rw [← show ((449:ℕ):ℤ)=449 by decide, jacobiSym.quadratic_reciprocity_one_mod_four
      (by decide) (Nat.odd_iff.mpr (by omega))]
    exact h.trans H
  have od := Nat.odd_iff.mpr (by omega : F%2=1)
  have he : 25*(F:ℤ) = 449 + (20*(t:ℤ)+34)*D := by
    zify at hf d
    linear_combination 25*hf - (20*(t:ℤ)+34)*d
  have hj := reduceJ (20*(t:ℤ)+34) he
  rw [jacobiSym.mul_left, hn, show (25:ℤ)=5^2 by decide, jacobiSym.pow_left] at hj
  have hd : J(D | F) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four d4 od]
    rcases jacobiSym.trichotomy (F:ℤ) D with h|h|h
    · rw [h] at hj; norm_num at hj
    · rw [h] at hj; nlinarith [sq_nonneg J(5 | D)]
    · exact h
  have hM : (t^4+1)%4=1 := by have : 8 ∣ t^4 := dvd_pow h8 (by decide); omega
  have hj8 : J(-8 | F) = 1 := by
    rw [show (-8:ℤ)=(-1)*2^3 by decide,jacobiSym.mul_left,jacobiSym.pow_left,
      jacobiSym.at_neg_one od, ZMod.χ₄_nat_mod_four, f4,
      jacobiSym.at_two od,ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp od, f8]
    decide
  apply toQuartic hM (Nat.odd_iff.mp od) (16*(t:ℤ)^2+8*t-8) (u:=-8) (D:=D) _ (by rw [hj8,hd]; decide)
  zify at hf d
  linear_combination 8*d - (16*(t:ℤ)^2+8*t-8)*hf

private theorem quarticB {t F : ℕ} (ht : 100 ≤ t) (h8 : 8 ∣ t)
    (ht7 : t%7=1) (ht17 : t%17=1) (hf : F+3=4*t^2+2*t) : J(F | t^4+1) = -1 := by
  let D := t/2-1
  have d : 2*D+2=t := by unfold D; omega
  have h4 : 4 ∣ 4*t^2 := dvd_mul_right _ _
  have f4 : F%4=1 := by omega
  have d17 : D%17=8 := by omega
  have h7 : t^2%7=1 := by rw [Nat.pow_mod,ht7]
  have f7 : F%7=3 := by omega
  have ho := Nat.odd_iff.mpr (by omega : F%2=1)
  have od := Nat.odd_iff.mpr (by omega : D%2=1)
  have hu : J(-112 | F) = -1 := by
    rw [flip f4, show (112:ℤ)=4^2*(7:ℕ) by decide,jacobiSym.mul_left,jacobiSym.pow_left,
      jacobiSym.at_four ho,one_pow,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four'
        (by decide) f4]
    exact hit_ok (by unfold hit; rw [f7]; decide +kernel) (by decide)
  have hd : J(D | F) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' od f4]
    have he : (F:ℤ) = ↑(17:ℕ)+(8*(t:ℤ)+20)*D := by
      zify at hf d
      linear_combination hf - (4*(t:ℤ)+10)*d
    rw [reduceJ _ he, jacobiSym.quadratic_reciprocity_one_mod_four (by decide) od]
    have hj : J(D | 17) = J(↑(8:ℕ) | 17) := by
      apply jacobiSym.mod_left'
      exact_mod_cast (show D%17=8%17 by omega)
    rw [hj, ← ev_ok 64 _ _ (by decide) (by decide +kernel)]
    decide +kernel
  have hM : (t^4+1)%4=1 := by have : 8 ∣ t^4 := dvd_pow h8 (by decide); omega
  apply toQuartic hM (Nat.odd_iff.mp ho) (16*(t:ℤ)^2-8*t+16)
    (u:=-112) (D:=D) _ (by rw [hu,hd]; decide)
  zify at hf d
  linear_combination 56*d - (16*(t:ℤ)^2-8*t+16)*hf
private theorem eighth {M k r u : ℕ} (hr : r ∣ 105) (hu : 105 ∣ u)
    {w : ZMod M} (h : (10:ZMod M)^(2^k*r) = w) (h2 : w^4 = -1) :
    (10:ZMod M)^(2^k*u) = w^((u%8)*r%8) := by
  have hr2 : r*r ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    have := oddr hr
    rcases (by omega : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7) with e|e|e|e <;> rw [e]
  have hy : (u%8)*r%8 = u/r%8 := by
    have hc := hr2.mul_right (u/r)
    rw [one_mul, mul_assoc, Nat.mul_div_cancel' (hr.trans hu), mul_comm] at hc
    exact (show u%8 * r ≡ u*r [MOD 8] from (Nat.mod_modEq _ _).mul_right _).trans hc
  have h4 : w^8 = 1 := by rw [show 8=4*2 by decide, pow_mul,h2,neg_one_sq]
  rw [power hr hu _ h, hy]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 8]
  rw [pow_add, pow_mul, h4, one_pow, mul_one]

private theorem choice (u v : ℕ) (hu : u%2=1) (hv : v%4=2) :
    ∃ r ∈ rs, ((u%8)*r%8=3 ∧ (v%8)*r%8=6) ∨
      ((u%8)*r%8=7 ∧ (v%8)*r%8=2 ∧ 3 ∣ r) := by
  have t : ∀ i j : Fin 8, i.val%2=1 → j.val%4=2 →
      ∃ r ∈ rs, (i.val*r%8=3 ∧ j.val*r%8=6) ∨
        (i.val*r%8=7 ∧ j.val*r%8=2 ∧ 3 ∣ r) := by decide +kernel
  exact t ⟨u%8,by omega⟩ ⟨v%8,by omega⟩ (by simp only; omega) (by simp only; omega)

private theorem quarticReject {k u v x : ℕ} (hk : 5 ≤ k)
    (hu : 105 ∣ u) (hv : 105 ∣ v) (uo : u%2=1) (vo : v%4=2)
    (e : x^2 = 2*10^(2^k*u) + 3*10^(2^k*v) + 4) : False := by
  obtain ⟨r,hr,h⟩ := choice u v uo vo
  have dr := divisor hr
  let t := (10:ℕ)^(2^k*r)
  let M := t^4+1
  have hh : (10:ZMod M)^(2^k*r) = t := by unfold t; push_cast; rfl
  have h4 : (t:ZMod M)^4 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self M)
  have ht : 100 ≤ t := (times hk dr).2.2
  have h32 : 32 ∣ 2^k := pow_dvd_pow 2 hk
  have hm (p l : ℕ) (hl : l ∣ r) (h0 : (10:ℕ)^(32*l)%p=1) (hp : 1<p) : t%p=1 := by
    obtain ⟨n,hn⟩ := Nat.mul_dvd_mul h32 hl
    have hc : (10:ℕ)^(32*l) ≡ 1 [MOD p] := h0.trans (Nat.mod_eq_of_lt hp).symm
    have hd := hc.pow n
    rw [← pow_mul, ← hn, one_pow] at hd
    unfold Nat.ModEq at hd; exact hd.trans (Nat.mod_eq_of_lt hp)
  have h8 : 8 ∣ t := dvd_trans (by decide : 8 ∣ (10:ℕ)^32)
    (pow_dvd_pow 10 (Nat.le_of_dvd (by have := Nat.pos_of_dvd_of_pos dr (by decide); positivity)
      (dvd_mul_of_dvd_left h32 r)))
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) e
  push_cast at hx
  rw [eighth dr hu hh h4,eighth dr hv hh h4] at hx
  rcases h with ⟨a,b⟩|⟨a,b,div⟩
  · rw [a,b] at hx
    let F := 4*t^2+3-2*t
    have hf : F+2*t=4*t^2+3 := Nat.sub_add_cancel (by nlinarith)
    have hq := quarticA ht h8 (hm 449 1 (one_dvd _) (by decide) (by decide)) hf
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hq
    refine ⟨(x:ZMod M)*t, ?_⟩
    change ((F:ℤ):ZMod M) = _
    have fc := congrArg (fun z : ℕ => (z : ZMod M)) hf
    push_cast at fc ⊢
    rw [← sq, mul_pow, hx]
    linear_combination fc - (2*(t:ZMod M)+3*((t:ZMod M)^4-1))*h4
  · rw [a,b] at hx
    let F := 4*t^2+2*t-3
    have hf : F+3=4*t^2+2*t := Nat.sub_add_cancel (by nlinarith)
    have hq := quarticB ht h8 (hm 7 3 div (by decide) (by decide))
      (hm 17 1 (one_dvd _) (by decide) (by decide)) hf
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hq
    refine ⟨(x:ZMod M)*t, ?_⟩
    change ((F:ℤ):ZMod M) = _
    have fc := congrArg (fun z : ℕ => (z : ZMod M)) hf
    push_cast at fc ⊢
    rw [← sq, mul_pow, hx]
    linear_combination fc - (2*(t:ZMod M)*((t:ZMod M)^4-1)+3)*h4
private theorem s3 : ∀ n : ℕ, (simple 3) ((step 12)^[n] (10^32%12)) = true := by
  have h : Path (simple 3) 12 4 4 := segment (n:=0) (by decide +kernel)
  exact cycle h

private theorem s24 : ∀ n : ℕ, (simple 24) ((step 96)^[n] (10^32%96)) = true := by
  have h : Path (simple 24) 96 64 64 := segment (n:=0) (by decide +kernel)
  exact cycle h

private theorem s28 : ∀ n : ℕ, (simple 28) ((step 112)^[n] (10^32%112)) = true := by
  have h : Path (simple 28) 112 16 16 := segment (n:=1) (by decide +kernel)
  exact cycle h

private theorem s276 : ∀ n : ℕ, (simple 276) ((step 1104)^[n] (10^32%1104)) = true := by
  have h : Path (simple 276) 1104 16 16 := segment (n:=9) (by decide +kernel)
  exact cycle h

private theorem s284 : ∀ n : ℕ, (simple 284) ((step 1136)^[n] (10^32%1136)) = true := by
  have h : Path (simple 284) 1136 864 864 := segment (n:=11) (by decide +kernel)
  exact cycle h

private theorem s316 : ∀ n : ℕ, (simple 316) ((step 1264)^[n] (10^32%1264)) = true := by
  have h : Path (simple 316) 1264 176 176 := segment (n:=11) (by decide +kernel)
  exact cycle h

private theorem s1704 : ∀ n : ℕ, (simple 1704) ((step 6816)^[n] (10^32%6816)) = true := by
  have h : Path (simple 1704) 6816 3136 3136 := segment (n:=11) (by decide +kernel)
  exact cycle h

private theorem s1696 : ∀ n : ℕ, (simple 1696) ((step 6784)^[n] (10^32%6784)) = true := by
  have h : Path (simple 1696) 6784 6144 6144 := segment (n:=11) (by decide +kernel)
  exact cycle h

private theorem s2296 : ∀ n : ℕ, (simple 2296) ((step 9184)^[n] (10^32%9184)) = true := by
  have h : Path (simple 2296) 9184 1248 1248 := segment (n:=3) (by decide +kernel)
  exact cycle h

private theorem l7_2_1 : ∀ n : ℕ, (lin 7 2 1 1) ((step 212)^[n] (10^32%212)) = true := by
  have h : Path (lin 7 2 1 1) 212 208 208 := segment (n:=11) (by decide +kernel)
  exact cycle h

private theorem l7_2_3 : ∀ n : ℕ, (lin 7 2 3 1) ((step 212)^[n] (10^32%212)) = true := by
  have h : Path (lin 7 2 3 1) 212 208 208 := segment (n:=11) (by decide +kernel)
  exact cycle h

private theorem l4_5_1 : ∀ n : ℕ, (lin 4 5 1 4) ((step 656)^[n] (10^32%656)) = true := by
  have h : Path (lin 4 5 1 4) 656 592 592 := segment (n:=3) (by decide +kernel)
  exact cycle h

private theorem l4_5_3 : ∀ n : ℕ, (lin 4 5 3 4) ((step 656)^[n] (10^32%656)) = true := by
  have h : Path (lin 4 5 3 4) 656 592 592 := segment (n:=3) (by decide +kernel)
  exact cycle h

private theorem l4_1_1 : ∀ n : ℕ, (lin 4 1 1 4) ((step 272)^[n] (10^32%272)) = true := by
  have h : Path (lin 4 1 1 4) 272 256 256 := segment (n:=0) (by decide +kernel)
  exact cycle h

private theorem l4_1_3 : ∀ n : ℕ, (lin 4 1 3 4) ((step 272)^[n] (10^32%272)) = true := by
  have h : Path (lin 4 1 3 4) 272 256 256 := segment (n:=0) (by decide +kernel)
  exact cycle h

private theorem l17_1_1 : ∀ n : ℕ, (lin 17 1 1 1) ((step 1160)^[n] (10^32%1160)) = true := by
  have h : Path (lin 17 1 1 1) 1160 720 720 := segment (n:=2) (by decide +kernel)
  exact cycle h

private theorem l17_1_3 : ∀ n : ℕ, (lin 17 1 3 1) ((step 1160)^[n] (10^32%1160)) = true := by
  have h : Path (lin 17 1 3 1) 1160 720 720 := segment (n:=2) (by decide +kernel)
  exact cycle h

private theorem l13_1_1 : ∀ n : ℕ, (lin 13 1 1 1) ((step 680)^[n] (10^32%680)) = true := by
  have h : Path (lin 13 1 1 1) 680 120 120 := segment (n:=0) (by decide +kernel)
  exact cycle h

private theorem l13_1_3 : ∀ n : ℕ, (lin 13 1 3 1) ((step 680)^[n] (10^32%680)) = true := by
  have h : Path (lin 13 1 3 1) 680 120 120 := segment (n:=0) (by decide +kernel)
  exact cycle h

private def avoid (ps : List ℕ) (a b : ℕ) : Bool :=
  ps.any fun p => hit (2*10^a+3*10^b+4) p

private theorem avoid_false {x a b L : ℕ} (e : x^2 = 2*10^a+3*10^b+4)
    {ps : List ℕ} (hs : ∀ p ∈ ps, p%2 = 1 ∧ 10^L%p = 1%p) :
    avoid ps (a%L) (b%L) = false := by
  by_contra h
  have h : avoid ps (a%L) (b%L) = true := by cases he : avoid ps (a%L) (b%L) <;> simp_all
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ho,hh⟩ := hs p hp
  have per (n : ℕ) : 10^n ≡ 10^(n%L) [MOD p] := by
    have H : 10^L ≡ 1 [MOD p] := hh
    have t := (H.pow (n/L)).mul_left (10^(n%L))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
  have t := (((per a).mul_left 2).add ((per b).mul_left 3)).add (Nat.ModEq.refl 4)
  rw [← e] at t
  have j := hit_ok ht ho
  have j' : J(↑(x^2 : ℕ) | p) = -1 := by
    rw [← j]; apply jacobiSym.mod_left'
    unfold Nat.ModEq at t
    rw [← Int.natCast_mod, ← Int.natCast_mod, t]
  rw [Nat.cast_pow, jacobiSym.pow_left] at j'
  nlinarith [sq_nonneg J(↑x | p)]


private def seeds (L a b : ℕ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 2) ∨
  (a = L/2 ∧ b = (if L=420 ∨ L=60 then 0 else 1)) ∨ (a = L/2 ∧ b = L/2)
private instance (L a b : ℕ) : Decidable (seeds L a b) := by unfold seeds; infer_instance

private def ps60 := [7,11,13,31,37,41,61,101,211,241,271,2161,3541,9091,9901]
private theorem baseTable : ∀ i j : Fin 60,
    avoid ps60 i.val j.val = false → seeds 60 i.val j.val := by decide +kernel

private theorem base {x a b : ℕ} (e : x^2 = 2*10^a+3*10^b+4) :
    seeds 60 (a%60) (b%60) :=
  baseTable ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
    (avoid_false e (by decide +kernel))
private def liftTest (m : ℕ) (ps : List ℕ) : Prop :=
  ∀ i j : Fin m, ∀ s ∈ ([(0,0),(0,1),(1,2),(3,2),(30,0),(30,30)] : List (ℕ × ℕ)),
    avoid ps (s.1 + 60*i.val) (s.2 + 60*j.val) = false →
    seeds (60*m) (s.1 + 60*i.val) (s.2 + 60*j.val)
private instance (m : ℕ) (ps : List ℕ) : Decidable (liftTest m ps) := by
  unfold liftTest; infer_instance

private theorem liftSeeds {x a b m : ℕ} {ps : List ℕ}
    (e : x^2 = 2*10^a+3*10^b+4) (h : seeds 60 (a%60) (b%60)) (hm : 0 < m)
    (hs : ∀ p ∈ ps, p%2=1 ∧ 10^(60*m)%p=1%p)
    (ht : liftTest m ps) : seeds (60*m) (a%(60*m)) (b%(60*m)) := by
  have dec (n : ℕ) : ∃ i : Fin m, n%(60*m) = n%60 + 60*i.val := by
    have hn := Nat.mod_lt n (show 0 < 60*m by omega)
    refine ⟨⟨n%(60*m)/60,by omega⟩,?_⟩
    have := Nat.mod_mod_of_dvd n (dvd_mul_right 60 m)
    simp only
    omega
  obtain ⟨i,hi⟩ := dec a
  obtain ⟨j,hj⟩ := dec b
  have mem : (a%60,b%60) ∈ ([(0,0),(0,1),(1,2),(3,2),(30,0),(30,30)] : List (ℕ × ℕ)) := by
    simpa [seeds, show 60/2=(30:ℕ) by decide] using h
  have t := ht i j _ mem
  simp only at t
  rw [← hi,← hj] at t
  exact t (avoid_false e hs)


private theorem sieved {x a b : ℕ} (e : x^2 = 2*10^a+3*10^b+4) :
    (3360 ∣ a ∧ 3360 ∣ b) ∨ (3360 ∣ a ∧ 3360 ∣ b-1 ∧ 1 ≤ b) ∨
    (3360 ∣ a-1 ∧ 3360 ∣ b-2 ∧ 1 ≤ a ∧ 2 ≤ b) ∨
    (3360 ∣ a-3 ∧ 3360 ∣ b-2 ∧ 3 ≤ a ∧ 2 ≤ b) := by
  have t := base e
  have h := liftSeeds (m:=7) (ps:=[29,43,71,127,239,281,421,2689]) e t
    (by decide) (by decide +kernel) (by decide +kernel)
  have g := liftSeeds (m:=16) (ps:=[17,73,97,137,193,353,449,641,769,1409,19841,69857]) e t
    (by decide) (by decide +kernel) (by decide +kernel)
  clear t e
  norm_num [seeds] at h g
  rcases h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;>
    rcases g with ⟨k,l⟩|⟨k,l⟩|⟨k,l⟩|⟨k,l⟩|⟨k,l⟩|⟨k,l⟩
  all_goals omega
private theorem extractAux (u v : ℕ) (hu : 105 ∣ u) (hv : 105 ∣ v) (hp : 0 < v) :
    ∃ k i j : ℕ, 105 ∣ i ∧ 105 ∣ j ∧ (i%2=1 ∨ j%2=1) ∧
      u = 2^k*i ∧ v = 2^k*j := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases h : u%2=1 ∨ v%2=1
    · exact ⟨0,u,v,hu,hv,h,by simp,by simp⟩
    have half (z : ℕ) (hz : 105 ∣ z) (he : z%2 ≠ 1) : 105 ∣ z/2 := by
      apply (by decide : Nat.Coprime 105 2).dvd_of_dvd_mul_left
      rwa [show 2*(z/2)=z by clear hz hu hv; omega]
    obtain ⟨k,i,j,hi,hj,hij,eu,ev⟩ := ih (v/2) (by clear hu hv; omega) (u/2)
      (half u hu (by tauto)) (half v hv (by tauto)) (by clear hu hv; omega)
    refine ⟨k+1,i,j,hi,hj,hij,?_,?_⟩
    · rw [pow_succ', mul_assoc, ← eu]; clear hu hv hi hj; omega
    · rw [pow_succ', mul_assoc, ← ev]; clear hu hv hi hj; omega

private theorem extract {a b A B : ℕ} (ha : A ≤ a) (hb : B < b)
    (hu : 3360 ∣ a-A) (hv : 3360 ∣ b-B) :
    ∃ k u v : ℕ, 5 ≤ k ∧ 105 ∣ u ∧ 105 ∣ v ∧ (u%2=1 ∨ v%2=1) ∧
      a = A+2^k*u ∧ b = B+2^k*v := by
  obtain ⟨k,i,j,hi,hj,hij,eu,ev⟩ := extractAux ((a-A)/32) ((b-B)/32)
    (by omega) (by omega) (by omega)
  refine ⟨5+k,i,j,by omega,hi,hj,hij,?_,?_⟩
  · rw [pow_add,mul_assoc,← eu]; omega
  · rw [pow_add,mul_assoc,← ev]; omega

private theorem diff {a b A B x : ℕ} (ha : A ≤ a) (hb : B ≤ b)
    (hu : 3360 ∣ a-A) (hv : 3360 ∣ b-B)
    (hx : 48 < x) (e : x^2 = 2*10^a + 3*10^b + 4)
    (small : 2*10^A+3*10^B+4 ≤ (48:ℕ)^2) :
    ∃ k u v : ℕ, 5 ≤ k ∧ 105 ∣ u ∧ 105 ∣ v ∧ (u%2=1 ∨ v%2=1) ∧
      a = A+2^k*u ∧ b = B+2^k*v := by
  rcases hb.eq_or_lt with rfl|lt
  · have h : A < a := by
      rcases ha.eq_or_lt with rfl|lt
      · nlinarith
      exact lt
    obtain ⟨k,v,u,hk,dv,du,o,he,hf⟩ := extract (le_refl _) h hv hu
    exact ⟨k,u,v,hk,du,dv,o.symm,hf,he⟩
  exact extract ha lt hu hv

set_option maxHeartbeats 1000000 in
private theorem case00 {k u v x : ℕ} (hk : 5 ≤ k)
    (du : 105 ∣ u) (dv : 105 ∣ v) (o : u%2=1 ∨ v%2=1)
    (e : x^2 = 2*10^(0 + 2^k*u) + 3*10^(0 + 2^k*v) + 4) : False := by
  rcases (by clear du dv; omega : (u%2=0 ∧ v%2=1) ∨ (u%2=1 ∧ v%2=0) ∨ (u%2=1 ∧ v%2=1)) with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact simpleReject hk du dv e (p:=3) s3 (by rw [i,j]; decide)
  · rcases (by clear du dv; omega : u%4=1 ∨ u%4=3) with h|h <;>
      rcases (by clear du dv; omega : v%4=0 ∨ v%4=2) with z|z
    · exact linReject hk du dv e (c:=7) (d:=2) (l:=1) (i:=1) (g:=1)
        (by decide) (by decide) l7_2_1 (by decide) (by rw [h,z]; decide)
    · rw [zero_add, zero_add] at e; exact quarticReject hk du dv i z e
    · exact linReject hk du dv e (c:=7) (d:=2) (l:=1) (i:=3) (g:=1)
        (by decide) (by decide) l7_2_3 (by decide) (by rw [h,z]; decide)
    · rw [zero_add, zero_add] at e; exact quarticReject hk du dv i z e
  · rcases (by clear du dv; omega : u%4=1 ∨ u%4=3) with h|h <;>
      rcases (by clear du dv; omega : v%4=1 ∨ v%4=3) with z|z
    · exact linReject hk du dv e (c:=4) (d:=5) (l:=4) (i:=1) (g:=1)
        (by decide) (by decide) l4_5_1 (by decide) (by rw [h,z]; decide)
    · exact linReject hk du dv e (c:=4) (d:=1) (l:=4) (i:=3) (g:=1)
        (by decide) (by decide) l4_1_3 (by decide) (by rw [h,z]; decide)
    · exact linReject hk du dv e (c:=4) (d:=1) (l:=4) (i:=1) (g:=1)
        (by decide) (by decide) l4_1_1 (by decide) (by rw [h,z]; decide)
    · exact linReject hk du dv e (c:=4) (d:=5) (l:=4) (i:=3) (g:=1)
        (by decide) (by decide) l4_5_3 (by decide) (by rw [h,z]; decide)

set_option maxHeartbeats 1000000 in
private theorem case01 {k u v x : ℕ} (hk : 5 ≤ k)
    (du : 105 ∣ u) (dv : 105 ∣ v) (o : u%2=1 ∨ v%2=1)
    (e : x^2 = 2*10^(0 + 2^k*u) + 3*10^(1 + 2^k*v) + 4) : False := by
  rcases (by clear du dv; omega : (u%2=0 ∧ v%2=1) ∨ (u%2=1 ∧ v%2=0) ∨ (u%2=1 ∧ v%2=1)) with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact simpleReject hk du dv e (p:=24) s24 (by rw [i,j]; decide)
  · rcases (by clear du dv; omega : u%4=1 ∨ u%4=3) with h|h <;>
      rcases (by clear du dv; omega : v%4=0 ∨ v%4=2) with z|z
    · exact linReject hk du dv e (c:=17) (d:=1) (l:=1) (i:=1) (g:=2)
        (by decide) (by decide) l17_1_1 (by decide) (by rw [h,z]; decide)
    · exact linReject hk du dv e (c:=13) (d:=1) (l:=1) (i:=3) (g:=-2)
        (by decide) (by decide) l13_1_3 (by decide) (by rw [h,z]; decide)
    · exact linReject hk du dv e (c:=17) (d:=1) (l:=1) (i:=3) (g:=2)
        (by decide) (by decide) l17_1_3 (by decide) (by rw [h,z]; decide)
    · exact linReject hk du dv e (c:=13) (d:=1) (l:=1) (i:=1) (g:=-2)
        (by decide) (by decide) l13_1_1 (by decide) (by rw [h,z]; decide)
  · exact simpleReject hk du dv e (p:=28) s28 (by rw [i,j]; decide)

set_option maxHeartbeats 1000000 in
private theorem case12 {k u v x : ℕ} (hk : 5 ≤ k)
    (du : 105 ∣ u) (dv : 105 ∣ v) (o : u%2=1 ∨ v%2=1)
    (e : x^2 = 2*10^(1 + 2^k*u) + 3*10^(2 + 2^k*v) + 4) : False := by
  rcases (by clear du dv; omega : (u%2=0 ∧ v%2=1) ∨ (u%2=1 ∧ v%2=0) ∨ (u%2=1 ∧ v%2=1)) with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact simpleReject hk du dv e (p:=276) s276 (by rw [i,j]; decide)
  · exact simpleReject hk du dv e (p:=284) s284 (by rw [i,j]; decide)
  · exact simpleReject hk du dv e (p:=316) s316 (by rw [i,j]; decide)

set_option maxHeartbeats 1000000 in
private theorem case32 {k u v x : ℕ} (hk : 5 ≤ k)
    (du : 105 ∣ u) (dv : 105 ∣ v) (o : u%2=1 ∨ v%2=1)
    (e : x^2 = 2*10^(3 + 2^k*u) + 3*10^(2 + 2^k*v) + 4) : False := by
  rcases (by clear du dv; omega : (u%2=0 ∧ v%2=1) ∨ (u%2=1 ∧ v%2=0) ∨ (u%2=1 ∧ v%2=1)) with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact simpleReject hk du dv e (p:=1704) s1704 (by rw [i,j]; decide)
  · exact simpleReject hk du dv e (p:=1696) s1696 (by rw [i,j]; decide)
  · exact simpleReject hk du dv e (p:=2296) s2296 (by rw [i,j]; decide)

private theorem twoThree {x a b : ℕ} (hx : 48 < x)
    (e : x^2 = 2*10^a+3*10^b+4) : False := by
  rcases sieved e with ⟨i,j⟩|⟨i,j,hb⟩|⟨i,j,ha,hb⟩|⟨i,j,ha,hb⟩
  · obtain ⟨k,u,v,hk,du,dv,o,rfl,rfl⟩ := diff (A:=0) (B:=0) (a:=a) (b:=b)
      (Nat.zero_le _) (Nat.zero_le _) (by simpa using i) (by simpa using j) hx e (by decide)
    exact case00 hk du dv o e
  · obtain ⟨k,u,v,hk,du,dv,o,rfl,rfl⟩ := diff (A:=0) (B:=1) (a:=a) (b:=b)
      (Nat.zero_le _) hb (by simpa using i) (by simpa using j) hx e (by decide)
    exact case01 hk du dv o e
  · obtain ⟨k,u,v,hk,du,dv,o,rfl,rfl⟩ := diff (A:=1) (B:=2) (a:=a) (b:=b)
      ha hb (by simpa using i) (by simpa using j) hx e (by decide)
    exact case12 hk du dv o e
  · obtain ⟨k,u,v,hk,du,dv,o,rfl,rfl⟩ := diff (A:=3) (B:=2) (a:=a) (b:=b)
      ha hb (by simpa using i) (by simpa using j) hx e (by decide)
    exact case32 hk du dv o e
private theorem emptyValue (l : List ℕ) (h : (l.filter (· != 0)).length = 0) :
    l.sum = 0 ∧ Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => simp
  | cons n l ih =>
    by_cases hn : n=0
    · subst n
      simp at h
      have t := ih (by simpa using h)
      simp [Nat.ofDigits_cons, t]
    · simp [hn] at h

private theorem oneValue (l : List ℕ) (h : (l.filter (· != 0)).length ≤ 1) :
    ∃ a : ℕ, Nat.ofDigits 10 l = l.sum*10^a := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons n l ih =>
    by_cases hn : n=0
    · subst n
      simp at h
      obtain ⟨a,t⟩ := ih h
      refine ⟨a+1,?_⟩
      rw [Nat.ofDigits_cons,List.sum_cons,t,pow_succ]; ring
    · have h0 : (l.filter (· != 0)).length = 0 := by
        simp only [List.filter_cons, bne_iff_ne, if_pos hn,List.length_cons] at h
        omega
      obtain ⟨a,b⟩ := emptyValue l h0
      exact ⟨0,by simp [Nat.ofDigits_cons,a,b]⟩

private theorem twoValues (l : List ℕ) (h : (l.filter (· != 0)).length ≤ 2) (hs : l.sum = 5) :
    ∃ a b : ℕ, Nat.ofDigits 10 l = 10^a+4*10^b ∨ Nat.ofDigits 10 l = 2*10^a+3*10^b := by
  induction l with
  | nil => simp at hs
  | cons n l ih =>
    rw [List.sum_cons] at hs
    rw [Nat.ofDigits_cons]
    by_cases hn : n=0
    · subst n
      simp at h hs
      obtain ⟨a,b,t⟩ := ih h hs
      refine ⟨a+1,b+1,?_⟩
      rw [pow_succ,pow_succ]
      rcases t with t|t
      · left; rw [t]; ring
      · right; rw [t]; ring
    have h1 : (l.filter (· != 0)).length ≤ 1 := by
      simp only [List.filter_cons,bne_iff_ne,if_pos hn,List.length_cons] at h
      omega
    obtain ⟨a,t⟩ := oneValue l h1
    rw [t]
    have upper : n ≤ 5 := by omega
    interval_cases n
    · contradiction
    · exact ⟨0,a+1,.inl (by rw [show l.sum=4 by omega,pow_succ]; ring)⟩
    · exact ⟨0,a+1,.inr (by rw [show l.sum=3 by omega,pow_succ]; ring)⟩
    · exact ⟨a+1,0,.inr (by rw [show l.sum=2 by omega,pow_succ]; ring)⟩
    · exact ⟨a+1,0,.inl (by rw [show l.sum=1 by omega,pow_succ]; ring)⟩
    · exact ⟨0,0,.inl (by rw [show l.sum=0 by omega]; norm_num)⟩

namespace DecimalGap

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]
private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]
private def avoid (ps : List ℕ) (a b : ℕ) : Bool :=
  ps.any fun p => hit (10^a+4*10^b+4) p

private theorem avoid_false {x a b L : ℕ} (e : x^2 = 10^a+4*10^b+4)
    {ps : List ℕ} (hs : ∀ p ∈ ps, p%2 = 1 ∧ 10^L%p = 1%p) :
    avoid ps (a%L) (b%L) = false := by
  by_contra h
  have h : avoid ps (a%L) (b%L) = true := by cases he : avoid ps (a%L) (b%L) <;> simp_all
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ho,hh⟩ := hs p hp
  have per (n : ℕ) : 10^n ≡ 10^(n%L) [MOD p] := by
    have H : 10^L ≡ 1 [MOD p] := hh
    have t := (H.pow (n/L)).mul_left (10^(n%L))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
  have t := ((per a).add ((per b).mul_left 4)).add (Nat.ModEq.refl 4)
  rw [← e] at t
  have j := hit_ok ht ho
  have j' : J(↑(x^2 : ℕ) | p) = -1 := by
    rw [← j]; apply jacobiSym.mod_left'
    unfold Nat.ModEq at t
    rw [← Int.natCast_mod, ← Int.natCast_mod, t]
  rw [Nat.cast_pow, jacobiSym.pow_left] at j'
  nlinarith [sq_nonneg J(↑x | p)]

private def ps := [11,17,73,101,137,353,449,1409]

private theorem table : ∀ i j : Fin 32, avoid ps i.val j.val = false →
    i.val%2=0 ∧ (j.val%2=1 → i.val%8=2*j.val%8) := by decide +kernel

private theorem residue {x a b : ℕ} (e : x^2 = 10^a+4*10^b+4) :
    a%2=0 ∧ (b%2=1 → a%8=2*b%8) := by
  have t := table ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
    (avoid_false e (by decide +kernel))
  simp only at t
  omega
private theorem factor5 {x a b n : ℕ} (hx : 375501 < x) (h5 : 5 ∣ x-2)
    (e : x^2 = 10^a+4*10^b+4) (ha : n ≤ a) (hb : n ≤ b) : 5^n ∣ x-2 := by
  have hn : ¬5 ∣ x+2 := by omega
  apply ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn).pow_left n |>.dvd_of_dvd_mul_left
  rw [show (x+2)*(x-2) = 10^a + 4*10^b by
    zify [show 2 ≤ x by omega] at e ⊢
    linear_combination e]
  have h := pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) n
  exact dvd_add (h.trans (pow_dvd_pow _ ha))
    (dvd_mul_of_dvd_right (h.trans (pow_dvd_pow _ hb)) _)

private lemma fast (m : ℕ) (hm : 5 ≤ m) : 2*4^m+6 ≤ 5^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ,pow_succ]; omega

private theorem leading {x m n L D : ℕ} (hx : 375501 < x)
    (hn : n ≤ m*2) (hL : 10^m ≤ L) (hL' : L ≤ 2*10^m)
    (hD' : D ≤ 4) (e : x^2 = L^2 + D*10^n + 4)
    (hd : 5^n ∣ x-2) (h2 : 2 ∣ x-2) (h5 : 5^m ∣ L) : x = L+2 ∧ 5 ≤ m := by
  have hm2 := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  rw [pow_mul] at hm2
  have he : x^2 ≤ 8*(10^m)^2+4 := by
    have := Nat.pow_le_pow_left hL' 2
    nlinarith [Nat.mul_le_mul_right (10^n) hD']
  have hm : 5 ≤ m := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ 4 by omega)
    nlinarith [Nat.pow_le_pow_left hsmall 2]
  have ht := Nat.pow_le_pow_right (by decide : 0 < 10) hm
  have hl : L < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have big : m ≤ n := by
    by_contra! h
    have hgap := Nat.pow_le_pow_right (by decide : 0 < 10) (show n+1 ≤ m by omega)
    rw [pow_succ] at hgap
    nlinarith [Nat.mul_le_mul_right (10^n) hD',Nat.pow_le_pow_left (show L+1 ≤ x by omega) 2]
  have hx2 : x+2 ≤ 4*10^m := by nlinarith
  have h5n : 5^n ≤ 2*10^m := by
    have h := ((by decide : Nat.Coprime 2 5).pow_right n).mul_dvd_of_dvd_of_dvd h2 hd
    have := Nat.le_of_dvd (by omega : 0 < x-2) h
    omega
  have ht2 : n < m*2 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 5) h
    rw [pow_mul] at hpow
    have h10 : (10:ℕ)^m = 2^m*5^m := by rw [← mul_pow]; rfl
    have hcmp := Nat.pow_le_pow_left (by decide : 2 ≤ 4) m
    have hx5 := Nat.mul_lt_mul_of_pos_right (show 2*2^m < 5^m by have := fast m hm; omega) (by positivity : 0 < (5:ℕ)^m)
    linarith only [hx5,h5n,hpow,h10]
  have h4n := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ m*2 by omega)
  rw [pow_succ,pow_mul'] at h4n
  have bound : 10^n ≤ 4^m*10^m := by
    have h := Nat.mul_le_mul h4n h5n
    rw [show (10:ℕ)^n = 2^n*5^n by rw [← mul_pow]; rfl]
    change 2^n*2*5^n ≤ 4^m*(2*10^m) at h
    nlinarith
  refine ⟨?_,hm⟩
  have ht2x : L+2 ≤ x := by
    by_contra! h
    have heq : x=L+1 := by omega
    have hL5 := (show 5 ∣ L from (dvd_pow (by rfl : 5 ∣ (5:ℕ)) (by omega : m ≠ 0)).trans h5)
    have hx5 := (show 5 ∣ x-2 from (dvd_pow (by rfl : 5 ∣ (5:ℕ)) (by omega : n ≠ 0)).trans hd)
    omega
  by_contra hne
  have sep : 5^m ≤ x-2-L := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub ((pow_dvd_pow 5 big).trans hd) h5)
  have lower : L+2*4^m+4 ≤ x := by have := fast m hm; omega
  nlinarith [Nat.pow_le_pow_left lower 2,Nat.mul_le_mul_right (10^n) hD',
    Nat.mul_le_mul_right (4^m) hL]

end DecimalGap

/-- Only the odd leading exponent with the indicated relative phase remains. -/
def H1 : Prop := ∀ x m b : ℕ, 375501 < x → 3 ≤ m → m%2=1 →
    m*2 < b → 4 ∣ b-m → 5^(m*2) ∣ x-2 →
    x^2 ≠ 10^(m*2)+4*10^b+4

/-- The other partitions of five have at least three nonzero digits. -/
def H2 : Prop := ∀ k : ℕ, 375501 < 50*k+2 →
    3 ≤ ((Nat.digits 10 (k*(25*k+2))).filter (· != 0)).length →
    (Nat.digits 10 (k*(25*k+2))).sum ≠ 5

theorem regular (h1 : H1) {k a b : ℕ} (hx : 375501 < 50*k+2)
    (e : (50*k+2)^2 = 10^a+4*10^b+4) : ∃ t : ℕ, k=2*10^t := by
  have h5 : 5 ∣ 50*k+2-2 := by omega
  have h2 : 2 ∣ 50*k+2-2 := by omega
  obtain ⟨ha,hb⟩ := DecimalGap.residue e
  obtain ⟨m,rfl⟩ := (show ∃ m, a=m*2 from ⟨a/2, by omega⟩)
  have dv (n : ℕ) : 5^n ∣ 10^n := pow_dvd_pow_of_dvd (by decide) _
  by_cases h : b ≤ m*2
  · obtain ⟨eq,hm⟩ := DecimalGap.leading hx h le_rfl (by omega) (by decide : 4 ≤ 4)
      (by rw [pow_mul] at e; exact e) (DecimalGap.factor5 hx h5 e h le_rfl) h2 (dv m)
    refine ⟨m-2,?_⟩
    rw [show (10:ℕ)^m = 10^(m-2)*100 by
      rw [show (100:ℕ)=10^2 by decide, ←pow_add,show m-2+2=m by omega]] at eq
    omega
  by_cases he : b%2=0
  · obtain ⟨n,rfl⟩ := (show ∃ n, b=n*2 from ⟨b/2,by omega⟩)
    have hsq : (50*k+2)^2 = (2*10^n)^2+1*10^(m*2)+4 := by
      rw [pow_mul 10 n] at e
      nlinarith only [e]
    obtain ⟨eq,_⟩ := DecimalGap.leading hx (by omega : m*2 ≤ n*2)
      (by omega : 10^n ≤ 2*10^n) le_rfl (by decide : 1 ≤ 4) hsq
      (DecimalGap.factor5 hx h5 e le_rfl (by omega)) h2 (dvd_mul_of_dvd_right (dv n) 2)
    rw [eq] at hsq
    have hu : 10^(m*2) = 8*10^n := by nlinarith only [hsq]
    by_cases hn : m*2 ≤ n
    · have := Nat.pow_le_pow_right (by decide : 0 < 10) hn
      have hp : 0 < (10:ℕ)^n := by positivity
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show n+1 ≤ m*2 by omega)
    rw [pow_succ] at this
    have hp : 0 < (10:ℕ)^n := by positivity
    omega
  specialize hb (by omega)
  exfalso
  by_cases hm : 3 ≤ m
  · exact h1 _ m b hx hm (by omega) (by omega) (by omega)
      (DecimalGap.factor5 hx h5 e le_rfl (by omega)) e
  have hm1 : m=1 := by omega
  subst m
  have hc : 16 ∣ 4*10^b := dvd_trans (by decide : 16 ∣ (4:ℕ)*10^3)
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow 10 (by omega)))
  have ht := congrArg (· % 16) e
  rw [Nat.pow_mod (50*k+2)] at ht
  have t : (50*k+2)%16 < 16 := Nat.mod_lt _ (by decide)
  generalize (50*k+2)%16 = u at ht t
  interval_cases u <;> norm_num at ht <;> omega

theorem main : H1 → H2 → OMA.R_mo_461569_R1_H3_R1.H1 := by
  intro h1 h2 k hk hs
  by_cases h : 3 ≤ ((Nat.digits 10 (k*(25*k+2))).filter (· != 0)).length
  · exact (h2 k hk h hs).elim
  obtain ⟨a,b,e⟩ := twoValues _ (by omega) hs
  rw [Nat.ofDigits_digits] at e
  have he : (50*k+2)^2 = 100*(k*(25*k+2))+4 := by ring
  rcases e with e|e
  · apply regular h1 (a:=a+2) (b:=b+2) hk
    rw [he,e,pow_add,pow_add]; ring
  exfalso
  apply twoThree (a:=a+2) (b:=b+2) (x:=50*k+2) (by omega)
  rw [he,e,pow_add,pow_add]; ring

end OMA.R_mo_461569_R1_H3_R1_H1_R1
