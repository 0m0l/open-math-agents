import OMAReductions.R_mo_461569_R1_H3_R1
import Mathlib

/-!
## Two powers in the square suffix 24

The initial sieve puts (a,b) in the classes of (3,0) or (5,2)
modulo 55440. Both small pairs really give squares, so continuing
to test fixed periods alone cannot exclude arbitrarily large lifts.

Remove a common 2^k from the exponent differences, leaving u,v
divisible by 3465 and not both even. For each odd r dividing 3465
try t = 10^(r * 2^k). Modulo t+1 the right side reduces to a fixed
integer according to the parities. Except for 25, each integer is
excluded by a negative Jacobi symbol for a suitable r.

For 25 use t^2+1 instead. Up to a square factor we get c ± d*t,
where (c,d) is (41,40) or (1023,1000). Reciprocity transfers the
test to the fixed numerator c^2+d^2 and denominator d*t ± c.

In each case only 10^(2^k) modulo four times the fixed numerator
matters. The certificates below verify whole squaring cycles from
k = 4 onwards. No upper bound on the exponents is used.
-/
open scoped NumberTheorySymbols
namespace DecimalGap

/- The fuel limit can only produce an inconclusive zero. -/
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

private def rs := [1,3,5,15,7,21,35,105,9,45,63,315,11,33]

private def pm (z r m : ℕ) := z^r % m

private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]

private def simple (p z : ℕ) := rs.any fun r => hit p ((pm z r (4*p) + 1) % (4*p))

private def lin (c d i z : ℕ) := rs.any fun r =>
  let p := c*c+d*d
  let m := 4*p
  hit p ((d*pm z r m + (if i*r%4=1 then c else m-c)) % m)

private def step (m z : ℕ) := z*z%m
private def scan (f : ℕ → Bool) (m w : ℕ) : ℕ → ℕ → Bool
  | 0, z => f z && step m z == w
  | n+1,z => f z && scan f m w n (step m z)

/- A path either proves the test or transfers it to a smaller index at the endpoint. -/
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
    (h : ∀ n : ℕ, f ((step m)^[n] (10^16%m)) = true)
    (k : ℕ) (hk : 4 ≤ k) : f (10^(2^k)%m) = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices (step m)^[n] (10^16%m) = 10^(2^(4+n))%m by rw [← this]; exact h n
  clear h hk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, pow_succ (2:ℕ), pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm
private theorem divisor {r : ℕ} (hr : r ∈ rs) : r ∣ 3465 := by
  have h : ∀ i ∈ rs, i ∣ 3465 := by decide
  exact h _ hr

private theorem hit_full {p b : ℕ} (h : hit p (b%(4*p)) = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  rw [jacobiSym.mod_right' p (Nat.odd_iff.mpr hb)]
  apply hit_ok h
  rwa [Nat.mod_mod_of_dvd _ (show 2 ∣ 4*p from dvd_mul_of_dvd_left (by decide) _)]

private theorem simple_ok {p k : ℕ} (hk : 4 ≤ k)
    (cert : ∀ n : ℕ, (simple p) ((step (4*p))^[n] (10^16%(4*p))) = true) :
    ∃ r : ℕ, r ∣ 3465 ∧ J(p | 10^(2^k*r)+1) = -1 := by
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
private theorem times {k r : ℕ} (hk : 4 ≤ k) (hr : r ∣ 3465) :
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

private theorem linearQR {c d t D : ℕ} (ht : 4 ∣ t) (ho : D%2=1)
    (hd : D = d*t+c ∨ D+c = d*t) (h : J(↑(c*c+d*d) | D) = -1) :
    J(D | t^2+1) = -1 := by
  have he : d^2*(t^2+1) ≡ c*c+d*d [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have hz : (D : ZMod D) = 0 := ZMod.natCast_self _
    rcases hd with hd|hd
    · have hcast := congrArg (fun x : ℕ => (x : ZMod D)) hd
      rw [← hcast.symm] at hz
      push_cast at hz
      linear_combination ((d : ZMod D)*(t : ZMod D)-(c : ZMod D))*hz
    · have h' := congrArg (fun x : ℕ => (x : ZMod D)) hd
      push_cast at h'
      rw [hz] at h'
      linear_combination -((d : ZMod D)*(t : ZMod D)+(c : ZMod D))*h'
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

private theorem linear_ok {c d i k : ℕ} (hk : 4 ≤ k)
    (hc : c%2=1) (hl : c < d*100)
    (cert : ∀ n : ℕ, lin c d i ((step (4*(c*c+d*d)))^[n] (10^16%(4*(c*c+d*d)))) = true) :
    ∃ r : ℕ, r ∣ 3465 ∧
      let t := (10:ℕ)^(2^k*r)
      J((if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t) | t^2+1) = -1 := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (states cert k hk)
  refine ⟨r, divisor hr, ?_⟩
  let t := (10:ℕ)^(2^k*r)
  let m := 4*(c*c+d*d)
  have ht := times hk (divisor hr)
  have hd : c < d*t := lt_of_lt_of_le hl (Nat.mul_le_mul_left d ht.2.2)
  have hdiv : 4 ∣ d*t := dvd_mul_of_dvd_right ht.1 _
  have cm : c ≤ m := by unfold m; nlinarith
  have hm : t ≡ pm (10^(2^k)%m) r m [MOD m] := by
    unfold Nat.ModEq pm t
    rw [pow_mul, Nat.mod_mod, Nat.pow_mod]
  let D := if i*r%4=1 then d*t+c else d*t-c
  have ho : D%2=1 := by unfold D; split <;> omega
  have e : D ≡ d*pm (10^(2^k)%m) r m + (if i*r%4=1 then c else m-c) [MOD m] := by
    apply Nat.ModEq.trans _ ((hm.mul_left d).add (Nat.ModEq.refl _))
    unfold D
    split
    · exact Nat.ModEq.refl _
    · rw [show d*t+(m-c)=d*t-c+m by omega]
      unfold Nat.ModEq; rw [Nat.add_mod_right]
  have q : J(↑(c*c+d*d) | D) = -1 := by
    apply hit_full _ ho
    change hit _ (D%m) = true
    rw [show _ % m = _ % m from e]
    exact h
  have u := linearQR (t:=t) ht.1 ho (by unfold D; split <;> omega) q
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

private lemma oddr {r : ℕ} (hr : r ∣ 3465) : r%2 = 1 := by
  by_contra h
  have hd : 2 ∣ r := by omega
  exact (by decide : ¬2 ∣ (3465:ℕ)) (hd.trans hr)

private lemma power {M k r u : ℕ} (hr : r ∣ 3465) (hu : 3465 ∣ u)
    (w : ZMod M) (h : (10:ZMod M)^(2^k*r) = w) :
    (10:ZMod M)^(2^k*u) = w^(u/r) := by
  obtain ⟨y,rfl⟩ := hr.trans hu
  rw [← mul_assoc, pow_mul, h, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hr (by decide))]

private lemma signPow {M k r u : ℕ} (hr : r ∣ 3465) (hu : 3465 ∣ u)
    (h : (10:ZMod M)^(2^k*r) = -1) :
    (10:ZMod M)^(2^k*u) = (-1)^(u%2) := by
  have hq : u%2 = (u/r)%2 := by
    conv_lhs => rw [← Nat.mul_div_cancel' (hr.trans hu), Nat.mul_mod, oddr hr, one_mul, Nat.mod_mod]
  rw [power hr hu _ h, hq]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem simpleReject {k u v x A B p : ℕ} (hk : 4 ≤ k)
    (hu : 3465 ∣ u) (hv : 3465 ∣ v)
    (e : x^2 = 10^(A + 2^k*u) + 10^(B + 2^k*v) + 1024)
    (cert : ∀ n : ℕ, (simple p) ((step (4*p))^[n] (10^16%(4*p))) = true)
    (eq : (10:ℤ)^A * (-1)^(u%2) + 10^B * (-1)^(v%2) + 1024 = p ∨
          (10:ℤ)^A * (-1)^(u%2) + 10^B * (-1)^(v%2) + 1024 = -(p:ℤ)) : False := by
  obtain ⟨r,hr,h⟩ := simple_ok hk cert
  let M := (10:ℕ)^(2^k*r)+1
  have m4 : M%4=1 := by have := (times hk hr).1; unfold M; omega
  have hh : (10:ZMod M)^(2^k*r) = -1 := by
    have hz : (M : ZMod M) = 0 := ZMod.natCast_self _
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast hz
  let y := (10:ℤ)^A * (-1)^(u%2) + 10^B * (-1)^(v%2) + 1024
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

private theorem fourth {M k r u : ℕ} (hr : r ∣ 3465) (hu : 3465 ∣ u)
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

private theorem linearReject {k u v x c d : ℕ} (hk : 4 ≤ k)
    (hu : 3465 ∣ u) (hv : 3465 ∣ v) (uo : u%2=1)
    (e : x^2 = 10^(3 + 2^k*u) + 10^(0 + 2^k*v) + 1024)
    (par : (v%4=0 ∧ c=41 ∧ d=40) ∨ (v%4=2 ∧ c=1023 ∧ d=1000))
    (cert : ∀ n : ℕ, lin c d (u%4) ((step (4*(c*c+d*d)))^[n] (10^16%(4*(c*c+d*d)))) = true) :
    False := by
  obtain ⟨r,hr,h⟩ := linear_ok (c:=c) (d:=d) hk (by omega) (by omega) cert
  let t := (10:ℕ)^(2^k*r)
  let M := t^2+1
  let y : ℤ := if (u%4)*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t
  change J(y | M) = -1 at h
  have hh : (10:ZMod M)^(2^k*r) = t := by unfold t; push_cast; rfl
  have h2 : (t:ZMod M)^2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self M)
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) e
  push_cast at hx
  rw [pow_add, zero_add, fourth hr hu hh h2, fourth hr hv hh h2] at hx
  have hm : ((u%4)*r)%2=1 := by rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),uo,oddr hr]
  have hs : (u%4)*r%4=1 ∨ (u%4)*r%4=3 := by omega
  have h3 : (t:ZMod M)^3 = -(t:ZMod M) := by rw [pow_succ,h2,neg_one_mul]
  rcases par with ⟨q,rfl,rfl⟩|⟨q,rfl,rfl⟩
  · have h5 : (5:ℤ).gcd M = 1 := by
      have hd : 5 ∣ t^2 := dvd_pow (times hk hr).2.1 (by decide)
      change Nat.Coprime 5 (t^2+1)
      exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
    have h25 : J((5:ℤ)^2*y | M) = -1 := by rw [jacobiSym.mul_left,jacobiSym.sq_one' h5,h,one_mul]
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h25
    refine ⟨x, ?_⟩
    rw [q,zero_mul,Nat.zero_mod,pow_zero] at hx
    unfold y
    rcases hs with hs|hs <;> rw [hs] at hx ⊢ <;> norm_num [h3] at hx ⊢ <;> linear_combination -hx
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
    refine ⟨x, ?_⟩
    have he : 2*r%4=2 := by have := oddr hr; omega
    rw [q,he,h2] at hx
    unfold y
    rcases hs with hs|hs <;> rw [hs] at hx ⊢ <;> norm_num [h3] at hx ⊢ <;> linear_combination -hx
/- Fixed periods to establish the common odd divisors of the exponent differences. -/
private def avoid (ps : List ℕ) (a b : ℕ) : Bool :=
  ps.any fun p => hit (10^a+10^b+1024) p

private theorem avoid_false {x a b L : ℕ} (e : x^2 = 10^a+10^b+1024)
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
  have t := ((per a).add (per b)).add (Nat.ModEq.refl 1024)
  rw [← e] at t
  have j := hit_ok ht ho
  have j' : J(↑(x^2 : ℕ) | p) = -1 := by
    rw [← j]; apply jacobiSym.mod_left'
    unfold Nat.ModEq at t
    rw [← Int.natCast_mod, ← Int.natCast_mod, t]
  rw [Nat.cast_pow, jacobiSym.pow_left] at j'
  nlinarith [sq_nonneg J(↑x | p)]

private def seeds (L a b : ℕ) : Prop :=
  (a = 3 ∧ b = 0) ∨ (a = 3 + L/2 ∧ b = 0) ∨ (a = 5 ∧ b = 2)
private instance (L a b : ℕ) : Decidable (seeds L a b) := by unfold seeds; infer_instance

private def ps120 := [7,13,31,37,41,61,73,101,137,211,271,9901,27961]

set_option maxHeartbeats 2000000 in
private theorem baseTable : ∀ i j : Fin 60,
    avoid ps120 (2*i.val+1) (2*j.val) = false → seeds 120 (2*i.val+1) (2*j.val) := by
  decide +kernel

private theorem base {x a b : ℕ} (e : x^2 = 10^a+10^b+1024) (ha : a%2=1) (hb : b%2=0) :
    seeds 120 (a%120) (b%120) := by
  have t := baseTable ⟨a%120/2, by omega⟩ ⟨b%120/2, by omega⟩
  simp only at t
  rw [show 2*(a%120/2)+1=a%120 by omega, show 2*(b%120/2)=b%120 by omega] at t
  exact t (avoid_false e (by decide +kernel))

private def liftTest (m : ℕ) (ps : List ℕ) : Prop :=
  ∀ i j : Fin m, ∀ s ∈ ([(3,0),(63,0),(5,2)] : List (ℕ × ℕ)),
    avoid ps (s.1 + 120*i.val) (s.2 + 120*j.val) = false →
    seeds (120*m) (s.1 + 120*i.val) (s.2 + 120*j.val)
private instance (m : ℕ) (ps : List ℕ) : Decidable (liftTest m ps) := by
  unfold liftTest; infer_instance

private theorem liftSeeds {x a b m : ℕ} {ps : List ℕ}
    (e : x^2 = 10^a+10^b+1024) (h : seeds 120 (a%120) (b%120)) (hm : 0 < m)
    (hs : ∀ p ∈ ps, p%2=1 ∧ 10^(120*m)%p=1%p)
    (ht : liftTest m ps) : seeds (120*m) (a%(120*m)) (b%(120*m)) := by
  have dec (n : ℕ) : ∃ i : Fin m, n%(120*m) = n%120 + 120*i.val := by
    have hn := Nat.mod_lt n (show 0 < 120*m by omega)
    refine ⟨⟨n%(120*m)/120,by omega⟩,?_⟩
    have := Nat.mod_mod_of_dvd n (dvd_mul_right 120 m)
    simp only
    omega
  obtain ⟨i,hi⟩ := dec a
  obtain ⟨j,hj⟩ := dec b
  have mem : (a%120,b%120) ∈ ([(3,0),(63,0),(5,2)] : List (ℕ × ℕ)) := by
    simpa [seeds] using h
  have t := ht i j _ mem
  simp only at t
  rw [← hi,← hj] at t
  exact t (avoid_false e hs)

private lemma combine {z : ℕ} (a : 180 ∣ z) (b : 240 ∣ z) (c : 420 ∣ z) (d : 660 ∣ z) :
    55440 ∣ z := by
  have t := Nat.lcm_dvd (Nat.lcm_dvd a b) (Nat.lcm_dvd c d)
  exact t

set_option maxHeartbeats 2000000 in
private theorem sieved {x a b : ℕ} (e : x^2 = 10^a+10^b+1024)
    (ha : a%2=1) (hb : b%2=0) (h4 : 4 ≤ b) (hba : b ≤ a) :
    (55440 ∣ a-3 ∧ 55440 ∣ b) ∨ (55440 ∣ a-5 ∧ 55440 ∣ b-2) := by
  have t := base e ha hb
  have u := liftSeeds (m:=3) (ps:=[19,181,3169,29611,52579,98641]) e t
    (by decide) (by decide +kernel) (by decide +kernel)
  have v := liftSeeds (m:=4) (ps:=[17,97,353,449,641,1409]) e t
    (by decide) (by decide +kernel) (by decide +kernel)
  have w := liftSeeds (m:=7) (ps:=[29,43,71,127,239,281,421]) e t
    (by decide) (by decide +kernel) (by decide +kernel)
  have z := liftSeeds (m:=11) (ps:=[23,67,89,331,617,661,881,1321,2377]) e t
    (by decide) (by decide +kernel) (by decide +kernel)
  clear t e
  unfold seeds at u v w z
  by_cases h : b%3=0
  · left
    constructor <;> apply combine
    all_goals first | (clear v w z; omega) | (clear u w z; omega) | (clear u v z; omega) | (clear u v w; omega)
  · right
    constructor <;> apply combine
    all_goals first | (clear v w z; omega) | (clear u w z; omega) | (clear u v z; omega) | (clear u v w; omega)
/- Split the two 6288-step cycles into twelve checked segments each. -/
private theorem cert8092_2023 : ∀ n : ℕ, (simple 2023) ((step 8092)^[n] (10^16%8092)) = true := by
  have h0 : Path (simple 2023) 8092 2160 2160 := segment (n:=7) (by decide +kernel)
  exact cycle h0

private theorem cert92_23 : ∀ n : ℕ, (simple 23) ((step 92)^[n] (10^16%92)) = true := by
  have h0 : Path (simple 23) 92 4 4 := segment (n:=9) (by decide +kernel)
  exact cycle h0

private theorem cert403696_100924 : ∀ n : ℕ, (simple 100924) ((step 403696)^[n] (10^16%403696)) = true := by
  have h0 : Path (simple 100924) 403696 136992 136992 := segment (n:=339) (by decide +kernel)
  exact cycle h0

private theorem cert395504_98876 : ∀ n : ℕ, (simple 98876) ((step 395504)^[n] (10^16%395504)) = true := by
  have h0 : Path (simple 98876) 395504 170624 170624 := segment (n:=59) (by decide +kernel)
  exact cycle h0

private theorem cert396304_99076 : ∀ n : ℕ, (simple 99076) ((step 396304)^[n] (10^16%396304)) = true := by
  have h0 : Path (simple 99076) 396304 62816 62816 := segment (n:=43) (by decide +kernel)
  exact cycle h0

private theorem cert13124_1 : ∀ n : ℕ, (lin 41 40 1) ((step 13124)^[n] (10^16%13124)) = true := by
  intro n
  rcases n with _|_|n
  · decide +kernel
  · decide +kernel
  simp only [Function.iterate_succ_apply]
  have h0 : Path (lin 41 40 1) 13124 7056 7056 := segment (n:=1) (by decide +kernel)
  exact cycle h0 n

set_option maxHeartbeats 4000000 in
private theorem cert8186116_1 : ∀ n : ℕ, (lin 1023 1000 1) ((step 8186116)^[n] (10^16%8186116)) = true := by
  have h0 : Path (lin 1023 1000 1) 8186116 4403476 1183744 := segment (n:=523) (by decide +kernel)
  have h1 : Path (lin 1023 1000 1) 8186116 1183744 5960732 := segment (n:=523) (by decide +kernel)
  have h2 : Path (lin 1023 1000 1) 8186116 5960732 5118972 := segment (n:=523) (by decide +kernel)
  have h3 : Path (lin 1023 1000 1) 8186116 5118972 6171172 := segment (n:=523) (by decide +kernel)
  have h4 : Path (lin 1023 1000 1) 8186116 6171172 2698912 := segment (n:=523) (by decide +kernel)
  have h5 : Path (lin 1023 1000 1) 8186116 2698912 2951440 := segment (n:=523) (by decide +kernel)
  have h6 : Path (lin 1023 1000 1) 8186116 2951440 4950620 := segment (n:=523) (by decide +kernel)
  have h7 : Path (lin 1023 1000 1) 8186116 4950620 4256168 := segment (n:=523) (by decide +kernel)
  have h8 : Path (lin 1023 1000 1) 8186116 4256168 7181284 := segment (n:=523) (by decide +kernel)
  have h9 : Path (lin 1023 1000 1) 8186116 7181284 5434632 := segment (n:=523) (by decide +kernel)
  have h10 : Path (lin 1023 1000 1) 8186116 5434632 7644252 := segment (n:=523) (by decide +kernel)
  have h11 : Path (lin 1023 1000 1) 8186116 7644252 4403476 := segment (n:=523) (by decide +kernel)
  exact cycle (((((((((((h0.join h1).join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11)

private theorem cert13124_3 : ∀ n : ℕ, (lin 41 40 3) ((step 13124)^[n] (10^16%13124)) = true := by
  intro n
  rcases n with _|_|n
  · decide +kernel
  · decide +kernel
  simp only [Function.iterate_succ_apply]
  have h0 : Path (lin 41 40 3) 13124 7056 7056 := segment (n:=1) (by decide +kernel)
  exact cycle h0 n

set_option maxHeartbeats 4000000 in
private theorem cert8186116_3 : ∀ n : ℕ, (lin 1023 1000 3) ((step 8186116)^[n] (10^16%8186116)) = true := by
  have h0 : Path (lin 1023 1000 3) 8186116 4403476 1183744 := segment (n:=523) (by decide +kernel)
  have h1 : Path (lin 1023 1000 3) 8186116 1183744 5960732 := segment (n:=523) (by decide +kernel)
  have h2 : Path (lin 1023 1000 3) 8186116 5960732 5118972 := segment (n:=523) (by decide +kernel)
  have h3 : Path (lin 1023 1000 3) 8186116 5118972 6171172 := segment (n:=523) (by decide +kernel)
  have h4 : Path (lin 1023 1000 3) 8186116 6171172 2698912 := segment (n:=523) (by decide +kernel)
  have h5 : Path (lin 1023 1000 3) 8186116 2698912 2951440 := segment (n:=523) (by decide +kernel)
  have h6 : Path (lin 1023 1000 3) 8186116 2951440 4950620 := segment (n:=523) (by decide +kernel)
  have h7 : Path (lin 1023 1000 3) 8186116 4950620 4256168 := segment (n:=523) (by decide +kernel)
  have h8 : Path (lin 1023 1000 3) 8186116 4256168 7181284 := segment (n:=523) (by decide +kernel)
  have h9 : Path (lin 1023 1000 3) 8186116 7181284 5434632 := segment (n:=523) (by decide +kernel)
  have h10 : Path (lin 1023 1000 3) 8186116 5434632 7644252 := segment (n:=523) (by decide +kernel)
  have h11 : Path (lin 1023 1000 3) 8186116 7644252 4403476 := segment (n:=523) (by decide +kernel)
  exact cycle (((((((((((h0.join h1).join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11)

private theorem extractAux (u v : ℕ) (hu : 3465 ∣ u) (hv : 3465 ∣ v) (hp : 0 < v) :
    ∃ k i j : ℕ, 3465 ∣ i ∧ 3465 ∣ j ∧ (i%2=1 ∨ j%2=1) ∧
      u = 2^k*i ∧ v = 2^k*j := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases h : u%2=1 ∨ v%2=1
    · exact ⟨0,u,v,hu,hv,h,by simp,by simp⟩
    have half (z : ℕ) (hz : 3465 ∣ z) (he : z%2 ≠ 1) : 3465 ∣ z/2 := by
      apply (by decide : Nat.Coprime 3465 2).dvd_of_dvd_mul_left
      rwa [show 2*(z/2)=z by clear hz hu hv; omega]
    obtain ⟨k,i,j,hi,hj,hij,eu,ev⟩ := ih (v/2) (by clear hu hv; omega) (u/2)
      (half u hu (by tauto)) (half v hv (by tauto)) (by clear hu hv; omega)
    refine ⟨k+1,i,j,hi,hj,hij,?_,?_⟩
    · rw [pow_succ', mul_assoc, ← eu]; clear hu hv hi hj; omega
    · rw [pow_succ', mul_assoc, ← ev]; clear hu hv hi hj; omega

private theorem extract {a b A B : ℕ} (ha : A ≤ a) (hb : B < b)
    (hu : 55440 ∣ a-A) (hv : 55440 ∣ b-B) :
    ∃ k u v : ℕ, 4 ≤ k ∧ 3465 ∣ u ∧ 3465 ∣ v ∧ (u%2=1 ∨ v%2=1) ∧
      a = A+2^k*u ∧ b = B+2^k*v := by
  obtain ⟨k,i,j,hi,hj,hij,eu,ev⟩ := extractAux ((a-A)/16) ((b-B)/16)
    (by omega) (by omega) (by omega)
  refine ⟨4+k,i,j,by omega,hi,hj,hij,?_,?_⟩
  · rw [pow_add,mul_assoc,← eu]; omega
  · rw [pow_add,mul_assoc,← ev]; omega

set_option maxHeartbeats 1500000 in
private theorem finish {x a b : ℕ} (ha : a%2=1) (hb : b%2=0) (h4 : 4 ≤ b) (hba : b ≤ a)
    (e : x^2 = 10^a + 10^b + 1024) : False := by
  rcases sieved e ha hb h4 hba with ⟨hu,hv⟩|⟨hu,hv⟩
  · obtain ⟨k,u,v,hk,du,dv,o,rfl,rfl⟩ := extract (A:=3) (B:=0) (a:=a) (b:=b)
      (by clear hu hv; omega) (by clear hu hv; omega) hu (by simpa using hv)
    clear ha hb h4 hba hu hv
    by_cases q : u%2 = 0
    · exact simpleReject hk du dv e (p:=2023) cert8092_2023
        (by rw [q,show v%2=1 by clear du dv; omega]; decide)
    by_cases l : v%2=1
    · exact simpleReject hk du dv e (p:=23) cert92_23
        (by rw [l,show u%2=1 by clear du dv; omega]; decide)
    rcases (by clear du dv; omega : u%4=1 ∨ u%4=3) with i|i <;>
      rcases (by clear du dv; omega : v%4=0 ∨ v%4=2) with j|j
    · exact linearReject hk du dv (by clear du dv; omega) e (c:=41) (d:=40) (.inl ⟨j,rfl,rfl⟩) (by rw [i]; exact cert13124_1)
    · exact linearReject hk du dv (by clear du dv; omega) e (c:=1023) (d:=1000) (.inr ⟨j,rfl,rfl⟩) (by rw [i]; exact cert8186116_1)
    · exact linearReject hk du dv (by clear du dv; omega) e (c:=41) (d:=40) (.inl ⟨j,rfl,rfl⟩) (by rw [i]; exact cert13124_3)
    · exact linearReject hk du dv (by clear du dv; omega) e (c:=1023) (d:=1000) (.inr ⟨j,rfl,rfl⟩) (by rw [i]; exact cert8186116_3)
  · obtain ⟨k,u,v,hk,du,dv,o,rfl,rfl⟩ := extract (A:=5) (B:=2) (a:=a) (b:=b)
      (by clear hu hv; omega) (by clear hu hv; omega) hu hv
    clear ha hb h4 hba hu hv
    by_cases q : u%2=0
    · exact simpleReject hk du dv e (p:=100924) cert403696_100924
        (by rw [q,show v%2=1 by clear du dv; omega]; decide)
    by_cases l : v%2=0
    · exact simpleReject hk du dv e (p:=98876) cert395504_98876
        (by rw [l,show u%2=1 by clear du dv; omega]; decide)
    exact simpleReject hk du dv e (p:=99076) cert396304_99076
      (by rw [show v%2=1 by clear du dv; omega,show u%2=1 by clear du dv; omega]; decide)

end DecimalGap

theorem OMA.solution : OMA.R_mo_461569_R1_H3_R1.H4 := by
  intro x a b _ h4 hba ha hb e
  exact DecimalGap.finish ha hb h4 hba e
