import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Adapted from the 73,107 branch by @para1lel. Here the least
-- possible next prime is smaller, so the coverage interval has been
-- enlarged. To exclude a tiny excess, we eliminate the larger or
-- smaller prime of the tail, whichever occurs to exponent one, and
-- check polynomial congruences with moduli below 20.
-- We use the divisor-sum excess criterion for pseudoperfection. A short list
-- of divisors of the fixed squarefree kernel covers an interval by subset
-- sums. Two disjoint scaled copies then suffice for all possible tails.
namespace Prefix109
open Finset

private abbrev M : ℕ := 21019728405
private abbrev Good (a : ℕ) := a ∣ M ∧ a < M
private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (1100000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 30 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Good d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers Good 1100000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 1100000000 ≤ b := by simpa [extend] using ok
    intro t ht hu
    obtain ⟨s,hs,he⟩ := h t ht (hu.trans endpt)
    exact ⟨s,fun d hd => (hs d hd).1,he⟩
  | cons x l ih =>
    rw [extend, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨gt,dv,lt,gap⟩,tail⟩ := ok
    apply ih x (b+x) _ tail
    intro t ht hu
    by_cases small : t ≤ b
    · obtain ⟨s,hs,he⟩ := h t ht small
      exact ⟨s,fun d hd => ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := h (t-x) (by omega) (by omega)
    have fresh : x ∉ s := fun hx => (not_le.mpr gt) (hs x hx).2
    refine ⟨insert x s, ?_, by rw [sum_insert fresh,he]; omega⟩
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨⟨dv,lt⟩,le_rfl⟩
    · exact ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩

private def small : Finset ℕ := {1, 3, 5, 13, 15, 19, 23, 31}

set_option maxHeartbeats 1000000 in
private lemma initial : Covers Good 1100000000 := by
  have box : ∀ i : Fin 49, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 31 := by decide
  apply extend_sound [39, 73, 155, 299, 589, 1095, 2263, 4485, 8835, 17043,
    33945, 67735, 134615, 270465, 528333, 1010321, 2073565, 3700005, 7383115,
    15154815, 29480685, 57588297, 107793479, 221260299, 368767165, 678055755]
    31 79 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 31, is still in the old interval.
private lemma add_copy {P : ℕ → Prop} {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 31 + r*31 ≤ b) (dis : ∀ d, Good d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, Good a ∧ d = r*a) (b+r*1100000000) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-31)/r) 1100000000
  have kl : 31 ≤ k := by
    apply le_min _ (by decide)
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ 1100000000 := min_le_right _ _
  have upper : r*k ≤ t-31 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-31)/r) 1100000000 with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-31) hr
      rw [mul_add, mul_one] at h
      omega
    · rw [min_eq_right hm]; omega
  obtain ⟨s,hs,hse⟩ := hc (t-r*k) (by omega) lower
  obtain ⟨u,hu,hue⟩ := initial k kl ku
  have hd : Disjoint s (u.image (r * ·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hdu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hdu
    exact dis a (hu a ha) (hs _ hd)
  refine ⟨s ∪ u.image (r * ·), ?_, ?_⟩
  · intro d h
    rcases mem_union.mp h with hh|hh
    · exact .inl (hs d hh)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact .inr ⟨a,hu a ha,rfl⟩
  · rw [sum_union hd, hse, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h),
      ← Finset.mul_sum, hue]
    omega

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ M) (qm : ¬q ∣ M) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 1437 ≤ p) (bound : M*R < 10^21) (weird : (M*R).Weird)
    (lb : 2*(M*R)+31 ≤ ArithmeticFunction.sigma 1 (M*R))
    (ub : ArithmeticFunction.sigma 1 (M*R) ≤ 2*(M*R)+R*1100000000) : False := by
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have d1 : ∀ d, Good d → ¬ Good (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy initial hp.pos (by unfold M at bound; omega) d1
  have d2 : ∀ d, Good d → ¬(Good (R*d) ∨ ∃ a, Good a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy first rn (by unfold M at bound; omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ (M*R).divisors, d) - 2*(M*R)) (by omega) (by omega)
  have subset : s ⊆ (M*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Good a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by positivity, (M*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M*R)
  omega

open ArithmeticFunction

private def ps (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => ps p e + p^(e+1)

private lemma ps_sigma {p : ℕ} (h : Nat.Prime p) (e : ℕ) : sigma 1 (p^e) = ps p e := by
  rw [sigma_one_apply_prime_pow h]
  induction e with
  | zero => simp [ps]
  | succ e ih => rw [sum_range_succ, ih, ps]

private lemma ps_bound {p k : ℕ} (h : k+1 ≤ p) (e : ℕ) : k * ps p e ≤ (k+1)*p^e := by
  induction e with
  | zero => simp [ps]
  | succ e ih =>
    rw [ps,pow_succ]
    have hi := Nat.mul_le_mul_right (p^e) h
    linarith only [ih,hi]

private def A (c d e f g h : ℕ) :=
  3^1 * 5^1 * 13^(c+1) * 19^(d+1) * 23^(e+1) * 31^(f+1) * 73^(g+1) * 109^(h+1)

private def S (c d e f g h : ℕ) :=
  4 * 6 * ps 13 (c+1) * ps 19 (d+1) * ps 23 (e+1) * ps 31 (f+1) * ps 73 (g+1) * ps 109 (h+1)

private lemma factored (c d e f g h : ℕ) :
    A c d e f g h = M * (13^c * 19^d * 23^e * 31^f * 73^g * 109^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 500000 in
private lemma sigA (c d e f g h : ℕ) : sigma 1 (A c d e f g h) = S c d e f g h := by
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  rw [rule,rule,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _), pow_one]; decide)

private lemma tail_coprime {p : ℕ} (hp : Nat.Prime p) (h : 109 < p)
    (c d e f g i : ℕ) : p.Coprime (A c d e f g i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ 109) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _), pow_one]
  repeat' first | constructor | exact step _ (by decide) (by decide)

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- If the excess is positive and below 31, divisibility forces 30.
private lemma tiny {U V Z Y : ℕ} (du : 30 ∣ 2*U) (dv : 30 ∣ V)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+31) : V*Y = 2*(U*Z)+30 := by
  have d := Nat.dvd_sub (dvd_mul_of_dvd_left dv Y) (dvd_mul_of_dvd_left du Z)
  rw [mul_assoc 2] at d
  obtain ⟨i,hi'⟩ := d
  omega

-- Multiplying by k leaves the residue 30. This converts an excess of
-- 30 to V ∣ 30*(Z+k), sharply restricting the possible tail product Z.
private lemma residue {U V Z Y : ℕ} (k : ℕ) (hk : k*(2*U) ≡ 30 [MOD V])
    (he : V*Y = 2*(U*Z)+30) : V ∣ 30*(Z+k) := by
  have h : k*(V*Y) ≡ 30*(Z+k) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add 30,← mul_assoc k,mul_comm 30 k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

-- With an extra factor of 73 or 109, either 390 divides both
-- coefficients or the inverse k forces Z above its size bound.
private lemma excludes {U V Z Y : ℕ} (k : ℕ) (pos : 0 < U)
    (hc : (390 ∣ 2*U ∧ 390 ∣ V) ∨
      (k*(2*U) ≡ 30 [MOD V] ∧ 0 < k ∧ 30*(10^21/U+k) < V))
    (he : V*Y = 2*(U*Z)+30) (bound : U*Z < 10^21) : False := by
  rcases hc with ⟨hu,hv⟩|⟨hk,hl,hu⟩
  · have hv' : 390 ∣ 2*U*Z + 30 := by
      rw [mul_assoc 2,←he]; exact dvd_mul_of_dvd_left hv Y
    have : 390 ∣ 30 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hu Z)).mpr hv'
    exact (by decide : ¬390 ∣ 30) this
  · have h := Nat.le_of_dvd (by omega) (residue k hk he)
    have : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
    omega

-- If Z = x^e * y and Y = sigma(Z), the polynomial identity below
-- eliminates y. One modulus without a root excludes the pair (Z,Y).
private def blocked (Z Y e : ℕ) : Prop :=
  ∃ m : Fin 20, 0 < m.val ∧ ∀ i : Fin m.val,
    ¬ Y * i.val^e ≡ ps i.val e * (Z+i.val^e) [MOD m.val]

private instance (Z Y e : ℕ) : Decidable (blocked Z Y e) := by
  unfold blocked
  infer_instance

private lemma ps_mod {x y m : ℕ} (e : ℕ) (h : x ≡ y [MOD m]) :
    ps x e ≡ ps y e [MOD m] := by
  induction e with
  | zero => exact Nat.ModEq.refl _
  | succ n ih => exact ih.add (h.pow _)

private lemma blocked_impossible (x y e : ℕ)
    (h : blocked (x^e*y) (ps x e*ps y 1) e) : False := by
  obtain ⟨m,hm,h⟩ := h
  apply h ⟨x % m.val, Nat.mod_lt x hm⟩
  have hor := Nat.mod_modEq x m.val
  have hp := hor.pow e
  have eq : ps x e*ps y 1 * x^e = ps x e * (x^e*y+x^e) := by
    simp only [ps]; ring
  apply (hp.mul_left _).trans
  rw [eq]
  exact ((ps_mod e hor).mul (hp.add_left _)).symm

set_option maxHeartbeats 600000 in
private lemma small_moduli : ∀ t : Fin 34,
    let Z := 1156616557 + 1400340480*t.val
    let Y := 1157421653 + 1401315227*t.val
    blocked Z Y 1 ∧ blocked Z Y 2 := by decide +kernel

private lemma ill_shaped {p q e f : ℕ} (pl : 1437 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : p^e*q^f ≤ 47574353994)
    (bad : blocked (p^e*q^f) (ps p e*ps q f) 1 ∧ blocked (p^e*q^f) (ps p e*ps q f) 2) : False := by
  have ht : e+f < 4 := by
    by_contra! he
    have h := (Nat.pow_le_pow_right (by decide : 0 < 1437) he).trans
      (show 1437^(e+f) ≤ p^e*q^f by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left pl e) (Nat.pow_le_pow_left (pl.trans pq.le) f))
    omega
  rcases (show f=1 ∨ e=1 ∧ f=2 by omega) with rfl|⟨rfl,rfl⟩
  · rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · exact blocked_impossible p q 1 (by simpa only [pow_one] using bad.1)
    · exact blocked_impossible p q 2 (by simpa only [pow_one] using bad.2)
  · rw [pow_one,mul_comm p,mul_comm (ps p 1)] at bad
    exact blocked_impossible q p 2 bad.2

-- At the squarefree prefix, dividing 2*M*Z + 30 = sigma(M)*Y
-- by 30 gives 1401315227*Z + 1 = 1400340480*Y. The inverse of
-- the first coefficient modulo the second is 243723923. Thus Z
-- starts at 1156616557 and increases by 1400340480 at most 33 times.
private lemma single {p q e f : ℕ} (pl : 1437 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : M*(p^e*q^f) < 10^21)
    (he : 42010214400*(ps p e*ps q f) = 2*(M*(p^e*q^f))+30) : False := by
  obtain ⟨k,hk⟩ := residue 243723923 (by decide) he
  have t : ∃ t : ℕ, t < 34 ∧ p^e*q^f = 1156616557 + 1400340480*t := by
    refine ⟨k-1,?_⟩
    unfold M at bound; omega
  obtain ⟨t,ht,eq⟩ := t
  have se : ps p e*ps q f = 1157421653 + 1401315227*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 42010214400 by decide)
    rw [he,eq]
    unfold M
    ring
  have h := small_moduli ⟨t,ht⟩
  dsimp only at h
  rw [←eq,←se] at h
  exact ill_shaped pl pq pe qf (by unfold M at bound; omega) h

set_option maxHeartbeats 1500000 in
private lemma not_tiny {p q e f g h : ℕ} (pl : 1437 ≤ p) (pq : p < q) (pe : 0 < e) (qf : 0 < f)
    (gl : g ≤ 2) (hl : h ≤ 2)
    (bound : A 0 0 0 0 g h * (p^e*q^f) < 10^21)
    (lo : 2*(A 0 0 0 0 g h * (p^e*q^f)) < S 0 0 0 0 g h * (ps p e*ps q f)) :
    2*(A 0 0 0 0 g h * (p^e*q^f))+31 ≤ S 0 0 0 0 g h * (ps p e*ps q f) := by
  by_contra! high
  have du : 30 ∣ 2 * A 0 0 0 0 g h := by
    rw [factored, ← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  have dv : 30 ∣ S 0 0 0 0 g h := by
    unfold S
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have h30 := tiny du dv lo high
  -- For gcd 30, the certificates are the inverses of 2*U/30
  -- modulo V/30. Zero marks cases where 390 divides the gcd.
  interval_cases g <;> interval_cases h
  · exact single pl pq pe qf bound h30
  · exact excludes 39761627903 (by decide) (by decide) h30 bound
  · exact excludes 0 (by decide) (by decide) h30 bound
  · exact excludes 82684604411 (by decide) (by decide) h30 bound
  · exact excludes 435972563207 (by decide) (by decide) h30 bound
  all_goals exact excludes 0 (by decide) (by decide) h30 bound

-- Raising any one of 13, 19, 23 or 31 to a square already makes
-- a proper divisor abundant. The two larger fixed primes may repeat.
private lemma square_limits {c d e f g h : ℕ}
    (weakAll : ∀ x, x ∣ A c d e f g h → sigma 1 x < 2*x) :
    c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have no (r : ℕ) (big : 2*(M*r) < sigma 1 (M*r))
      (dv : r ∣ 13^c * 19^d * 23^e * 31^f * 73^g * 109^h) : False := by
    apply (not_lt.mpr big.le) (weakAll _ _)
    rw [factored]
    exact Nat.mul_dvd_mul_left _ dv
  refine ⟨?_,?_,?_,?_⟩
  · by_contra hc
    refine no 13 ?_ ?_
    · change 2*A 1 0 0 0 0 0 < sigma 1 (A 1 0 0 0 0 0)
      rw [sigA]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 13 hc) _) _) _) _) _
  · by_contra hd
    refine no 19 ?_ ?_
    · change 2*A 0 1 0 0 0 0 < sigma 1 (A 0 1 0 0 0 0)
      rw [sigA]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 19 hd) _) _) _) _) _
  · by_contra he
    refine no 23 ?_ ?_
    · change 2*A 0 0 1 0 0 0 < sigma 1 (A 0 0 1 0 0 0)
      rw [sigA]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 23 he) _) _) _) _
  · by_contra hf
    refine no 31 ?_ ?_
    · change 2*A 0 0 0 1 0 0 < sigma 1 (A 0 0 0 1 0 0)
      rw [sigA]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 31 hf) _) _) _

private lemma limits {p q i j : ℕ} (hp : p.Prime) (lp : 111 ≤ p) (pq : p < q)
    (pi : 0 < i) (qj : 0 < j) (W : ℕ) (hw : 0 < W)
    (bound : M*W*(p^i*q^j) < 10^21)
    (defic : ∀ d ∈ (M*W*(p^i*q^j)).properDivisors, d.Deficient) :
    1437 ≤ p ∧ W ≤ 23038 := by
  have pp := Nat.le_self_pow pi.ne' p
  have qq := Nat.le_self_pow qj.ne' q
  have pt : p < p^i*q^j := pp.trans_lt (lt_mul_of_one_lt_right (by omega) (by omega))
  have small : sigma 1 (M*p) < 2*(M*p) := by
    apply weak defic
    · exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _)
    · exact (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right M hw)).trans_lt
        (Nat.mul_lt_mul_of_pos_left pt (by positivity))
  have cop : p.Coprime M := tail_coprime hp (by omega) 0 0 0 0 0 0
  have sm : sigma 1 M = 42010214400 := sigA 0 0 0 0 0 0
  have sp : sigma 1 p = 1+p := by simpa [ps] using ps_sigma hp 1
  rw [prod_sigma cop.symm,sm,sp] at small
  unfold M at small bound
  have hl : 1437 ≤ p := by omega
  have big := Nat.mul_le_mul_left (21019728405*W)
    (Nat.mul_le_mul (hl.trans pp) (hl.trans (pq.le.trans qq)))
  exact ⟨hl,by omega⟩

private lemma extra_bounds {g h : ℕ} (w : 73^g*109^h ≤ 23038) : g ≤ 2 ∧ h ≤ 2 := by
  constructor
  · by_contra! high
    have t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 73) high)
      (Nat.one_le_pow h 109 (by decide))
    omega
  · by_contra! high
    have t := Nat.mul_le_mul (Nat.one_le_pow g 73 (by decide))
      (Nat.pow_le_pow_right (by decide : 0 < 109) high)
    omega

private lemma upper {a p q i j : ℕ} (pl : 1437 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/25 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 1436) pl i) (ps_bound (k := 1436) (p := q) (by omega) j))
  have h' : (1436*1436)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*1437*1437)*(a*(p^i*q^j)) := by linarith only [h]
  omega

set_option maxHeartbeats 750000 in
private lemma finish {c d e f g h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : 111 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A c d e f g h * (p^i*q^j) < 10^21)
    (weird : (A c d e f g h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A c d e f g h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have weakAll : ∀ x, x ∣ A c d e f g h → sigma 1 x < 2*x := by
    intro x hx
    have ha : 0 < A c d e f g h := by unfold A; positivity
    have hz : 1 < p^i*q^j := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      omega
    exact weak defic (dvd_mul_of_dvd_left hx _) ((Nat.le_of_dvd ha hx).trans_lt
      (lt_mul_of_one_lt_right ha hz))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := square_limits weakAll
  let a := A 0 0 0 0 g h
  let w := 73^g * 109^h
  let z := p^i*q^j
  have af : a = M*w := by simpa only [pow_zero, one_mul] using factored 0 0 0 0 g h
  have cp : p.Coprime a := tail_coprime hp (by omega) _ _ _ _ _ _
  have cq : q.Coprime a := tail_coprime hq (by omega) _ _ _ _ _ _
  have cut : 1437 ≤ p ∧ w ≤ 23038 := by
    apply limits hp lp pq pi qj w (by unfold w; positivity)
    · rw [←af]; exact bound
    · rw [←af]; exact defic
  obtain ⟨gl,hl⟩ := extra_bounds cut.2
  have low : 2*(a*z)+31 ≤ sigma 1 (a*z) := by
    have enough : 2*(a*z) < sigma 1 (a*z) := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp weird.1
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z at enough ⊢
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA] at enough ⊢
    exact not_tiny cut.1 pq pi qj gl hl bound enough
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/25 :=
    upper cut.1 pq (weakAll a (dvd_refl _)) cp cq hp hq
  have fac : A 0 0 0 0 g h * (p^i*q^j) = M*(w*z) := by rw [show A 0 0 0 0 g h = M*w from af, mul_assoc]
  change 2*(A 0 0 0 0 g h * (p^i*q^j))+31 ≤ sigma 1 (A 0 0 0 0 g h * (p^i*q^j)) at low
  change sigma 1 (A 0 0 0 0 g h * (p^i*q^j)) ≤
    2*(A 0 0 0 0 g h * (p^i*q^j)) + (A 0 0 0 0 g h * (p^i*q^j))/25 at high
  rw [fac] at bound weird low high
  have dv : M ∣ a := by rw [af]; exact dvd_mul_right M w
  refine no_gap hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ cut.1 bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · unfold M at high ⊢; omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show 1 = b from hx.2.2.2 rfl]⟩

private lemma flexible {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 1 ≤ b := hx.2.2.1
  exact ⟨b-1,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

end Prefix109

open Prefix109

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hsize
  obtain ⟨lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨c,_,h3,rfl⟩ := flexible h2
  obtain ⟨d,_,h4,rfl⟩ := flexible h3
  obtain ⟨e,_,h5,rfl⟩ := flexible h4
  obtain ⟨f,_,h6,rfl⟩ := flexible h5
  obtain ⟨g,_,h7,rfl⟩ := flexible h6
  obtain ⟨h,_,h8,rfl⟩ := flexible h7
  rw [List.forall₂_nil_left_iff.mp h8]
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret
