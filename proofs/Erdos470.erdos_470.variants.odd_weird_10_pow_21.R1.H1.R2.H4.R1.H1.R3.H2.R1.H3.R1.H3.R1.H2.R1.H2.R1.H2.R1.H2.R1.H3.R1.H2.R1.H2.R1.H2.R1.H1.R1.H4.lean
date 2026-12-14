import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- Bound the first three free primes by the mass of the five-prime tail.
-- Scaled divisor intervals and modular obstruction certificates then
-- exclude all positive excesses, including the ones below 19.
namespace VaryThree
open Finset

private abbrev Valid (T B : ℕ) := Nat.Prime B ∧ 61 ≤ B ∧ T < B
private abbrev Choice (T : ℕ) := Nat.Prime T ∧ 61 ≤ T
private abbrev First (W T : ℕ) := Nat.Prime W ∧ 47 ≤ W ∧ W < T
private abbrev M (W T B : ℕ) := 2560383 * W * T * B
variable {W T B : ℕ}

private abbrev Base (a : ℕ) := a ∣ 2560383 ∧ a < 2560383

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (327000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ 2560383 ∧ x < 2560383 ∧ x + 18 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 327000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 327000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1, 3, 7, 9, 21, 23, 27}

private lemma base_interval : Covers (Base) 327000 := by
  have box : ∀ i : Fin 46, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 19 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ 2560383 ∧ d < 2560383 ∧ d ≤ 27 := by decide
  let l := [31, 69, 133, 279, 513, 837, 1767, 3591, 6417, 13547, 19251, 44919, 82593, 134757, 284487, 365769]
  apply extend_sound l 27 64 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-19,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 19, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 19 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 19 + r*19 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-19)/r) L
  have kl : 19 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-19 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-19)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-19) hr
      rw [mul_add, mul_one] at h
      omega
    · rw [min_eq_right hm]; omega
  obtain ⟨s,hs,hse⟩ := hc (t-r*k) (by omega) lower
  obtain ⟨u,hu,hue⟩ := base k kl ku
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

private abbrev Div (m a : ℕ) := a ∣ m ∧ a < m

private lemma prime_copy {m r b c : ℕ} (base : Covers (Div m) b)
    (hr : 0 < r) (nr : ¬r ∣ m) (gap : 19 + r*19 ≤ b) (le : c ≤ b+r*b) :
    Covers (Div (m*r)) c := by
  have dis : ∀ d, Div m d → ¬Div m (r*d) := by
    intro d _ h
    exact nr (dvd_trans (dvd_mul_right _ _) h.1)
  have full := add_copy base (by omega) base hr gap dis
  intro t ht hu
  obtain ⟨s,hs,he⟩ := full t ht (hu.trans le)
  refine ⟨s,?_,he⟩
  intro d hd
  rcases hs d hd with h|⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left h.1 _,h.2.trans_le (Nat.le_mul_of_pos_right _ hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl r),Nat.mul_lt_mul_of_pos_right ha.2 hr⟩

private lemma initial (cw : First W T) (ch : Choice T) (hb : Valid T B) (lt : B < 5150) :
    Covers (Div (M W T B)) (327000*W*T*B) := by
  have wl := cw.2.1
  have wt := cw.2.2
  have tb := hb.2.2
  have base (p : ℕ) (hp : p.Prime) (pl : 47 ≤ p) : p.Coprime 2560383 := by
    have cop (r : ℕ) (hr : 0 < r) (le : r < p) : p.Coprime r :=
      hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    rw [show 2560383 = 3*3*3*7*19*23*31 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have one : Covers (Div (2560383*W)) (327000*W) :=
    prime_copy (m := 2560383) base_interval cw.1.pos
      (cw.1.coprime_iff_not_dvd.mp (base W cw.1 wl)) (by omega) (by rw [mul_comm W]; omega)
  have nt := (base T ch.1 (by have := ch.2;omega)).mul_right ((Nat.coprime_primes ch.1 cw.1).mpr wt.ne')
  have two : Covers (Div (2560383*W*T)) (327000*W*T) :=
    prime_copy one ch.1.pos (ch.1.coprime_iff_not_dvd.mp nt) (by omega) (by rw [mul_comm T]; omega)
  have nb := ((base B hb.1 (by have := hb.2;omega)).mul_right
    ((Nat.coprime_primes hb.1 cw.1).mpr (wt.trans tb).ne')).mul_right
      ((Nat.coprime_primes hb.1 ch.1).mpr tb.ne')
  have sz := Nat.mul_le_mul (Nat.mul_le_mul_left 327000 wl) ch.2
  exact prime_copy two hb.1.pos (hb.1.coprime_iff_not_dvd.mp nb) (by omega) (by rw [mul_comm B]; omega)

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap (cw : First W T) (ch : Choice T) (hb : Valid T B) (lt : B < 5150) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M W T B)) (qm : ¬q ∣ (M W T B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 61 ≤ p) (bound : (M W T B)*R < 10^21) (weird : ((M W T B)*R).Weird)
    (lb : 2*((M W T B)*R)+19 ≤ ArithmeticFunction.sigma 1 ((M W T B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M W T B)*R) ≤ 2*((M W T B)*R)+R*(327000*W*T*B)) : False := by
  have wp := cw.2.1
  have tp := ch.2
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 2233251000 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2560383 wp) tp) hb.2.1)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have wide := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 327000 wp) tp) hb.2.1
  have widep := Nat.mul_le_mul pl wide
  have d1 : ∀ d, Div (M W T B) d → ¬ Div (M W T B) (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial cw ch hb lt) (by omega) (initial cw ch hb lt) hp.pos (by omega) d1
  have d2 : ∀ d, Div (M W T B) d → ¬(Div (M W T B) (R*d) ∨ ∃ a, Div (M W T B) a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy (initial cw ch hb lt) (by omega) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M W T B)*R).divisors, d) - 2*((M W T B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M W T B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Div (M W T B) a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M W T B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M W T B)*R)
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

private def A (W T B r s u e f g v h : ℕ) :=
  3^(r+3) * 7^(s+1) * 19^(u+1)*23^(e+1) * 31^(f+1) * W^(g+1) * T^(v+1) * B^(h+1)

private def S (W T B r s u e f g v h : ℕ) :=
  ps 3 (r+3) * ps 7 (s+1) * ps 19 (u+1) * ps 23 (e+1) * ps 31 (f+1) * ps W (g+1) * ps T (v+1) * ps B (h+1)

private lemma factored (W T B r s u e f g v h : ℕ) :
    A W T B r s u e f g v h = M W T B * (3^r * 7^s * 19^u * 23^e * 31^f * W^g * T^v * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 1000000 in
private lemma sigA (cw : First W T) (ch : Choice T) (hb : Valid T B) (r s u e f g v h : ℕ) :
    sigma 1 (A W T B r s u e f g v h) = S W T B r s u e f g v h := by
  have wl := cw.2.1
  have wt := cw.2.2
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^(r+3)*7^(s+1)*19^(u+1)*23^(e+1)*31^(f+1)*W^(g+1)*T^(v+1)).Coprime B := by
    have tp := ch.2
    have tb := hb.2
    have cop (x : ℕ) (hr : 0 < x) (le : x < B) : x.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have tc : (3^(r+3)*7^(s+1)*19^(u+1)*23^(e+1)*31^(f+1)*W^(g+1)).Coprime T := by
    have tp := ch.2
    have step (r : ℕ) (hr : 0 < r) (le : r < T) : r.Coprime T :=
      (ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have wc : (3^(r+3)*7^(s+1)*19^(u+1)*23^(e+1)*31^(f+1)).Coprime W := by
    have step (x : ℕ) (hr : 0 < x) (le : x < W) : x.Coprime W :=
      (cw.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  rw [rule _ _ _ cop hb.1,rule _ _ _ tc ch.1,rule _ _ _ wc cw.1,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma tail_coprime (cw : First W T) (tp : 0 < T) (hB : Valid T B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (r s u e f g v i : ℕ) : p.Coprime (A W T B r s u e f g v i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
  have wl := cw.2.1
  have wt := cw.2.2
  have := hB.2
  repeat' first | constructor | exact step _ (by omega) (by omega)

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- The prefix gcd d divides the excess. Check every positive
-- multiplier up to 18/d, including repeated powers in the prefix.
private lemma tiny {U V Z Y : ℕ} (pos : 0 < U)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+19) :
    ∃ t, 0 < t ∧ t ≤ 18 / (2*U).gcd V ∧ V*Y = 2*(U*Z)+(2*U).gcd V*t := by
  have hv := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  have hu := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z
  rw [mul_assoc 2] at hu
  obtain ⟨t,et⟩ := Nat.dvd_sub hv hu
  have dp := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  refine ⟨t, Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at et; omega),
    (Nat.le_div_iff_mul_le dp).mpr ?_, by omega⟩
  rw [mul_comm]; omega

-- A modular inverse turns a small excess into a short arithmetic
-- progression containing the product Z of the three largest prime powers.
private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

-- In this branch the first seven powers already suffice for inversion.
private def K (W T r s u e f g v : ℕ) :=
  3^(r+3) * 7^(s+1) * 19^(u+1)*23^(e+1) * 31^(f+1) * W^(g+1) * T^(v+1)
private def J (W T r s u e f g v : ℕ) :=
  ps 3 (r+3) * ps 7 (s+1) * ps 19 (u+1) * ps 23 (e+1) * ps 31 (f+1) * ps W (g+1) * ps T (v+1)

private def strip (U Z Y r : ℕ) : Prop :=
  r.Prime → ¬r ∣ U → ∀ k : Fin 4, r^(k.val+1) ∣ Z → ps r (k.val+1) ∣ Y → r^(k.val+1)*Y < ps r (k.val+1)*Z

private instance (U Z Y r : ℕ) : Decidable (strip U Z Y r) := by unfold strip; infer_instance

private def sieve (U Z Y base : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let r := 2*(base+n)+1
    if Z % r == 0 then decide (strip U Z Y r) && sieve U Z Y base n
    else sieve U Z Y base n

private lemma sieve_sound {U Z Y base n k : ℕ} (checked : sieve U Z Y base n = true)
    (lo : base ≤ k) (hi : k < base+n) (div : 2*k+1 ∣ Z) : strip U Z Y (2*k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sieve] at checked
    by_cases eq : k = base+n
    · subst k
      rw [Nat.mod_eq_zero_of_dvd div] at checked
      have h : (decide (strip U Z Y (2*(base+n)+1)) && sieve U Z Y base n) = true := checked
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · apply ih _ (by omega)
      split at checked
      · simp only [Bool.and_eq_true] at checked
        exact checked.2
      · exact checked

private abbrev wheel : ℕ := 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59

private lemma away {p : ℕ} (pp : p.Prime) (pl : 61 ≤ p) : p.Coprime wheel := by
  have step (d : ℕ) (pos : 0 < d) (ds : d < 61) : p.Coprime d :=
    pp.coprime_iff_not_dvd.mpr (fun div => ds.not_ge ((Nat.le_of_dvd pos div).trans' pl))
  unfold wheel
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

private def checkPair (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  18 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (18/d),
       let a := k*(t.val+1)
       let bound := d*(10^21/U+a)
       ∀ i : Fin (bound/V), d*a < V*(i.val+1) → V*(i.val+1) ≤ bound →
         let Z := V*(i.val+1)/d-a
         let Y := (2*U*Z+d*(t.val+1))/V
         Z ≤ Y → Z.Coprime wheel → 1601^3*Z < 1600^3*Y ∧ sieve U Z Y 30 270 = true ∧
           (601^3*Z < 600^3*Y ∨ sieve U Z Y 300 500 = true))

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

private lemma cert_sound {B h U V Z Y : ℕ} (bp : B.Prime) (bl : 61 ≤ B) (largeB : ∀ k : ℕ, k+1 ≤ B → k^3*Y ≤ (k+1)^3*Z)
    (mn : Z ≤ Y) (cop : Z.Coprime wheel) (nr : ¬B ∣ U) (ratio : ps B (h+1)*Z ≤ B^(h+1)*Y) (hl : h < 4) (pos : 0 < U) (vp : 0 < V) (zp : 0 < Z) (dz : B^(h+1) ∣ Z)
    (dy : ps B (h+1) ∣ Y) (bound : U*Z < 10^21) (good : checkPair U V)
    (lo : 2*(U*Z) < V*Y) : 2*(U*Z)+19 ≤ V*Y := by
  by_contra! hi
  let d := (2*U).gcd V
  have dp : 0 < d := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  obtain ⟨t,tp,tl,he⟩ := tiny pos lo hi
  rcases good with large|ok
  · have ht := (Nat.le_div_iff_mul_le dp).mp tl
    have := Nat.le_mul_of_pos_left d tp
    omega
  let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
  let a := k*t
  have check := ok.2 ⟨t-1,by omega⟩
  dsimp only at check
  rw [Nat.sub_add_cancel tp] at check
  obtain ⟨s,hs⟩ := residue k ok.1 he
  change d*(Z+a) = V*s at hs
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have lower : d*a < V*s := hs ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left zp) dp
  have upper : V*s ≤ d*(10^21/U+a) := hs ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
  have lt : s ≤ d*(10^21/U+a)/V := (Nat.le_div_iff_mul_le vp).mpr (by rw [mul_comm s]; exact upper)
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at lower; omega)
  have hab := check ⟨s-1,by change s-1 < d*(10^21/U+a)/V; omega⟩
  dsimp only at hab
  rw [Nat.sub_add_cancel sp] at hab
  have bad := hab lower upper
  have hz : V*s/d-a = Z := by rw [←hs,Nat.mul_div_cancel_left _ dp,Nat.add_sub_cancel]
  have hy : (2*U*Z+d*t)/V = Y := by rw [mul_assoc 2, ←he, Nat.mul_div_cancel_left _ vp]
  rw [hz,hy] at bad
  specialize bad mn cop
  have bh : B < 1601 := by
    by_contra! big
    exact bad.1.not_ge (largeB 1600 big)
  obtain ⟨k,hk⟩ := bp.odd_of_ne_two (by omega)
  have div : B ∣ Z := (dvd_pow_self B (Nat.succ_ne_zero _)).trans dz
  have test : strip U Z Y (2*k+1) := by
    by_cases sm : B < 601
    · exact sieve_sound bad.2.1 (by omega) (by omega) (hk ▸ div)
    · exact sieve_sound (bad.2.2.resolve_left (not_lt.mpr (largeB 600 (by omega)))) (by omega) (by omega) (hk ▸ div)
  rw [←hk] at test
  exact (test bp nr ⟨h,hl⟩ dz dy).not_ge ratio

-- Every lower bound x for the next prime bounds all m remaining
-- abundancy factors by x/(x-1), and bounds their product below by x^m.
private def admissible (m U V x : ℕ) := U*x^m < 10^21 ∧ 2*U*(x-1)^m < V*x^m
private instance (m U V x : ℕ) : Decidable (admissible m U V x) := by unfold admissible; infer_instance
private def possible (m U V p : ℕ) := ∀ x, 2 ≤ x → x ≤ p → admissible m U V x

private lemma backward_step {m U V p e q : ℕ} (pq : p < q)
    (next : possible m (U*p^(e+1)) (V*ps p (e+1)) q) : possible (m+1) U V p := by
  intro x xl xp
  obtain ⟨mass,ratio⟩ := next x xl (xp.trans pq.le)
  have pe := xp.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)
  have h := ps_bound (k := x-1) (p := p) (by omega) (e+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h
  constructor
  · rw [pow_succ',←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pe)).trans_lt mass
  suffices (2*U*(x-1)^(m+1))*p^(e+1) < V*x^(m+1)*p^(e+1) from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = (2*(U*p^(e+1))*(x-1)^m)*(x-1) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right ratio (by omega : 0 < x-1)
    _ = V*x^m*((x-1)*ps p (e+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private lemma last_three {U V p q i j h : ℕ} (bp : B < p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : U*B^(h+1)*(p^i*q^j) < 10^21)
    (ab : 2*(U*B^(h+1)*(p^i*q^j)) < V*ps B (h+1)*(ps p i*ps q j)) : possible 3 U V B := by
  intro x xl xb
  constructor
  · rw [show x^3 = x*(x*x) by ring,←mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left U (xb.trans (Nat.le_self_pow (Nat.succ_ne_zero h) B)))
      (Nat.mul_le_mul ((show x ≤ p by omega).trans (Nat.le_self_pow pi.ne' p))
        ((show x ≤ q by omega).trans (Nat.le_self_pow qj.ne' q)))).trans_lt bound
  have hs := Nat.mul_le_mul (ps_bound (k := x-1) (p := B) (by omega) (h+1))
    (Nat.mul_le_mul (ps_bound (k := x-1) (p := p) (by omega) i)
      (ps_bound (k := x-1) (p := q) (by omega) j))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at hs
  have hlt := Nat.mul_lt_mul_of_pos_left ab (pow_pos (by omega : 0 < x-1) 3)
  have hle := Nat.mul_le_mul_left V hs
  suffices (2*U*(x-1)^3)*(B^(h+1)*(p^i*q^j)) < (V*x^3)*(B^(h+1)*(p^i*q^j)) from
    Nat.lt_of_mul_lt_mul_right this
  linarith only [hlt,hle]

-- The search stops on the first impossible lower bound. Even when
-- the fuel is exhausted, the end of the interval has to be impossible.
private def scan (m U V : ℕ) (visit : ℕ → Bool) : ℕ → ℕ → Bool
  | x, 0 => decide (¬ admissible m U V x)
  | x, n+1 => if admissible m U V x then visit x && scan m U V visit (x+2) n else true

private lemma scan_sound {m U V x p n : ℕ} {visit : ℕ → Bool}
    (checked : scan m U V visit x n = true) (xl : 2 ≤ x) (xp : x ≤ p) (xo : Odd x)
    (po : Odd p) (feas : possible m U V p) : visit p = true := by
  induction n generalizing x with
  | zero =>
    rw [scan,decide_eq_true_eq] at checked
    exact (checked (feas x xl xp)).elim
  | succ n ih =>
    rw [scan,if_pos (feas x xl xp),Bool.and_eq_true] at checked
    by_cases eq : x = p
    · exact eq ▸ checked.1
    obtain ⟨k,rfl⟩ := xo
    obtain ⟨j,rfl⟩ := po
    exact ih checked.2 (by omega) (by omega) ⟨k+1,by omega⟩

private def stage : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, U, V, _ => decide (checkPair U V)
  | n+1, U, V, x =>
    if 18 < (2*U).gcd V then true else
    scan (n+4) U V (fun p => decide (Nat.Prime p → ∀ e : Fin 4,
      U*p^(e.val+1)*p^(n+3) < 10^21 → stage n (U*p^(e.val+1)) (V*ps p (e.val+1)) (p+2) = true)) x 800

private lemma skip {n U V x : ℕ} (big : 18 < (2*U).gcd V) : stage n U V x = true := by
  cases n with
  | zero => rw [stage, decide_eq_true_eq]; exact Or.inl big
  | succ n => rw [stage, if_pos big]

private lemma take_step {n U V x p e q : ℕ} (checked : stage (n+1) U V x = true)
    (xl : 3 ≤ x) (xo : Odd x) (xp : x ≤ p) (pp : p.Prime) (pq : p < q)
    (up : 0 < U) (el : e < 4) (feas : possible (n+3) (U*p^(e+1)) (V*ps p (e+1)) q) :
    stage n (U*p^(e+1)) (V*ps p (e+1)) (p+2) = true := by
  have ppos := pp.pos
  by_cases big : 18 < (2*U).gcd V
  · have dv : (2*U).gcd V ∣ (2*(U*p^(e+1))).gcd (V*ps p (e+1)) := by
      rw [←mul_assoc 2]
      exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    exact skip (big.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) dv))
  rw [stage,if_neg big] at checked
  have cell := scan_sound checked (by omega) xp xo (pp.odd_of_ne_two (by omega)) (backward_step pq feas)
  rw [decide_eq_true_eq] at cell
  exact cell pp ⟨e,el⟩ (feas p (by omega) pq.le).1


-- When seven occurs only once, the sixth prime is known to be 47.
-- Otherwise the next two powers are tried in increasing order from 61.
private def cells (r s u e f : ℕ) : Prop :=
  let U := 3^(r+3)*7^(s+1)*19^(u+1)*23^(e+1)*31^(f+1)
  let V := ps 3 (r+3)*ps 7 (s+1)*ps 19 (u+1)*ps 23 (e+1)*ps 31 (f+1)
  if s = 0 then ∀ g : Fin 4, U*47^(g.val+1)*61^4 < 10^21 →
    stage 1 (U*47^(g.val+1)) (V*ps 47 (g.val+1)) 61 = true
  else U*61^5 < 10^21 → stage 2 U V 61 = true

private instance (r s u e f : ℕ) : Decidable (cells r s u e f) := by
  unfold cells
  infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 15000 in
private lemma checked : ∀ r : Fin 13, ∀ s : Fin 7, ∀ u : Fin 5, ∀ e : Fin (5-u.val),
    ∀ f : Fin (5-u.val-e.val), cells r.val s.val u.val e.val f.val := by decide +kernel

private def Branch (s W : ℕ) := (s = 0 ∧ W = 47) ∨ (0 < s ∧ 61 ≤ W)

set_option maxHeartbeats 1800000 in
private lemma selected (cw : First W T) (ch : Choice T) (hb : Valid T B) {r s u e f g v h : ℕ}
    (branch : Branch s W) (size : A W T B r s u e f g v h * (B*B) < 10^21)
    (f3 : possible 3 (K W T r s u e f g v) (J W T r s u e f g v) B) :
    B < 5150 ∧ h < 4 ∧ checkPair (K W T r s u e f g v) (J W T r s u e f g v) := by
  have w := cw.2.1
  have t := ch.2
  have b := hb.2.1
  have wt := cw.2.2
  have tb := hb.2.2
  let R := 3^r * 7^s * 19^u * 23^e * 31^f * W^g * T^v * B^h
  have rp : 0 < R := by unfold R; positivity
  rw [factored] at size
  change M W T B * R * (B*B) < 10^21 at size
  have sz : M W T B * (B*B) * R < 10^21 := by rw [mul_right_comm]; exact size
  have boundB : B < 5150 := by
    by_contra! big
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2560383 w) t) big)
      (Nat.mul_le_mul big big)
    exact (by decide : ¬2560383*47*61*5150*(5150*5150) < 10^21)
      ((lo.trans (Nat.le_mul_of_pos_right _ rp)).trans_lt sz)
  have lim : R ≤ 600174 := by
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2560383 w) t) b)
      (Nat.mul_le_mul b b)
    have := (Nat.mul_le_mul_right R lo).trans_lt sz
    omega
  have lt_exp (p e n : ℕ) (pos : 0 < p) (big : 600174 < p^n) (dv : p^e ∣ R) : e < n := by
    by_contra! high
    exact big.not_ge ((Nat.pow_le_pow_right pos high).trans ((Nat.le_of_dvd rp dv).trans lim))
  have rl := lt_exp 3 r 13 (by decide) (by decide)
    (by unfold R; repeat' first | exact dvd_rfl | apply dvd_mul_of_dvd_left)
  have sl := lt_exp 7 s 7 (by decide) (by decide)
    (by unfold R; repeat' first | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left)
  have lc : u+e+f < 5 := by
    by_contra! high
    have lo : 19^5 ≤ 19^u*23^e*31^f := by
      apply (Nat.pow_le_pow_right (by decide : 0 < 19) high).trans
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _))
        (Nat.pow_le_pow_left (by decide) _)
    have dv : 19^u*23^e*31^f ∣ R := by
      unfold R
      rw [mul_assoc (3^r * 7^s), mul_assoc (3^r * 7^s)]
      repeat' first | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left
    have := lo.trans ((Nat.le_of_dvd rp dv).trans lim)
    omega
  have gl := lt_exp W g 4 (by omega) ((by decide : 600174 < 47^4).trans_le (Nat.pow_le_pow_left w _))
    (by unfold R; repeat' first | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left)
  have vl := lt_exp T v 4 (by omega) ((by decide : 600174 < 61^4).trans_le (Nat.pow_le_pow_left t _))
    (by unfold R; repeat' first | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left)
  have hl := lt_exp B h 4 (by omega) ((by decide : 600174 < 61^4).trans_le (Nat.pow_le_pow_left b _))
    (by unfold R; exact dvd_mul_left _ _)
  have f4 := backward_step (p := T) (e := v) (m := 3) (U := 3^(r+3)*7^(s+1)*19^(u+1)*23^(e+1)*31^(f+1)*W^(g+1))
    (V := ps 3 (r+3)*ps 7 (s+1)*ps 19 (u+1)*ps 23 (e+1)*ps 31 (f+1)*ps W (g+1)) tb f3
  have tab := checked ⟨r,rl⟩ ⟨s,sl⟩ ⟨u,by omega⟩ ⟨e,by dsimp;omega⟩ ⟨f,by dsimp;omega⟩
  unfold cells at tab
  dsimp only at tab
  refine ⟨boundB,hl,?_⟩
  rcases branch with ⟨zero,rfl⟩ | ⟨sp,wl⟩
  · rw [if_pos zero] at tab
    have a := tab ⟨g,gl⟩ (f4 61 (by decide) t).1
    have z := take_step (n := 0) a (by decide) (by decide) t ch.1 tb (by positivity) vl f3
    rw [stage,decide_eq_true_eq] at z
    exact z
  · rw [if_neg sp.ne'] at tab
    have f5 := backward_step (p := W) (e := g) (m := 4) (U := 3^(r+3)*7^(s+1)*19^(u+1)*23^(e+1)*31^(f+1))
      (V := ps 3 (r+3)*ps 7 (s+1)*ps 19 (u+1)*ps 23 (e+1)*ps 31 (f+1)) wt f4
    have a := tab (f5 61 (by decide) wl).1
    have z := take_step (n := 1) a (by decide) (by decide) wl cw.1 wt (by positivity) gl f4
    obtain ⟨i,hi⟩ := cw.1.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := ch.1.odd_of_ne_two (by omega)
    have last := take_step (n := 0) z (by omega) ⟨i+1,by omega⟩ (by omega : W+2 ≤ T) ch.1 tb (by positivity) vl f3
    rw [stage,decide_eq_true_eq] at last
    exact last

private lemma upper {a p q i j : ℕ} (pl : 61 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/12 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 60) pl i) (ps_bound (k := 60) (p := q) (by omega) j))
  have h' : (60*60)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*61*61)*(a*(p^i*q^j)) := by linarith only [h]
  omega

set_option maxHeartbeats 1300000 in
private lemma finish (cw : First W T) (ch : Choice T) (hb : Valid T B) {r s u e f g v h p q i j : ℕ} (branch : Branch s W) (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A W T B r s u e f g v h * (p^i*q^j) < 10^21)
    (weird : (A W T B r s u e f g v h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A W T B r s u e f g v h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have wp0 := cw.2.1
  have tp := ch.2
  have tpos : 0 < T := by omega
  have bp : 0 < B := hb.1.pos
  let a := A W T B r s u e f g v h
  let w := 3^r * 7^s * 19^u * 23^e * 31^f * W^g * T^v * B^h
  let z := p^i*q^j
  have af : a = M W T B*w := factored W T B r s u e f g v h
  have cp : p.Coprime a := tail_coprime cw tpos hb hp (by omega) r s u e f g v h
  have cq : q.Coprime a := tail_coprime cw tpos hb hq (by omega) r s u e f g v h
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S W T B r s u e f g v h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA cw ch hb]
  have ab : 2*(a*z) < S W T B r s u e f g v h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have wp : 0 < w := by unfold w; positivity
  have pl : 61 ≤ p := by have := hb.2; omega
  have size : A W T B r s u e f g v h * (B*B) < 10^21 := by
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((show B ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show B ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound
  have f3 := last_three (U := K W T r s u e f g v) (V := J W T r s u e f g v)
    (h := h) (show B < p by omega) pq pi qj bound ab
  obtain ⟨lt,hl,row⟩ := selected cw ch hb branch size f3
  have low : 2*(a*z)+19 ≤ sigma 1 (a*z) := by
    rw [sig]
    change 2*(K W T r s u e f g v * B^(h+1)*z)+19 ≤ J W T r s u e f g v * ps B (h+1) * (ps p i*ps q j)
    change 2*(K W T r s u e f g v * B^(h+1)*z) < J W T r s u e f g v * ps B (h+1) * (ps p i*ps q j) at ab
    change K W T r s u e f g v * B^(h+1)*z < 10^21 at bound
    rw [mul_assoc (K W T r s u e f g v),mul_assoc (J W T r s u e f g v)] at ab ⊢
    rw [mul_assoc (K W T r s u e f g v)] at bound
    have vp : 0 < J W T r s u e f g v := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at ab;omega)
    have large (k : ℕ) (high : k+1 ≤ B) : k^3*(ps B (h+1)*(ps p i*ps q j)) ≤ (k+1)^3*(B^(h+1)*z) := by
      have ratio := Nat.mul_le_mul (ps_bound high (h+1))
        (Nat.mul_le_mul (ps_bound (k := k) (p := p) (by omega) i)
          (ps_bound (k := k) (p := q) (by omega) j))
      unfold z
      linarith only [ratio]
    have awayZ : (B^(h+1)*z).Coprime wheel :=
      ((away hb.1 hb.2.1).pow_left _).mul_left
        (((away hp pl).pow_left _).mul_left ((away hq (pl.trans pq.le)).pow_left _))
    have mn (d e : ℕ) : d^e ≤ ps d e := by
      cases e with
      | zero => simp [ps]
      | succ n => rw [ps]; omega
    have tail : z ≤ ps p i*ps q j := Nat.mul_le_mul (mn p i) (mn q j)
    have ratio : ps B (h+1)*(B^(h+1)*z) ≤ B^(h+1)*(ps B (h+1)*(ps p i*ps q j)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tail)
    have nr : ¬ B ∣ K W T r s u e f g v := by
      apply hb.1.coprime_iff_not_dvd.mp
      have step (d : ℕ) (pos : 0 < d) (dl : d < B) : B.Coprime d :=
        hb.1.coprime_iff_not_dvd.mpr (fun div => dl.not_ge (Nat.le_of_dvd pos div))
      have wt := cw.2.2
      have tb := hb.2.2
      unfold K
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' first | constructor | exact step _ (by omega) (by omega)
    exact cert_sound hb.1 hb.2.1 large (Nat.mul_le_mul (mn B (h+1)) tail) awayZ nr ratio hl
      (by unfold K; positivity) vp
      (Nat.mul_pos (pow_pos bp _) (Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)))
      (dvd_mul_right _ _) (dvd_mul_right _ _) bound row ab
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/12 :=
    upper pl pq defA cp cq hp hq
  have fac : A W T B r s u e f g v h * (p^i*q^j) = M W T B*(w*z) := by rw [show A W T B r s u e f g v h = M W T B*w from af, mul_assoc]
  change 2*(A W T B r s u e f g v h * (p^i*q^j))+19 ≤ sigma 1 (A W T B r s u e f g v h * (p^i*q^j)) at low
  change sigma 1 (A W T B r s u e f g v h * (p^i*q^j)) ≤
    2*(A W T B r s u e f g v h * (p^i*q^j)) + (A W T B r s u e f g v h * (p^i*q^j))/12 at high
  rw [fac] at bound weird low high
  have dv : M W T B ∣ a := by rw [af]; exact dvd_mul_right (M W T B) w
  refine no_gap cw ch hb lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have boundM : M W T B ≤ 12 * (327000*W*T*B) := by
      unfold M
      linarith only [Nat.zero_le (W*T*B)]
    have comp := Nat.mul_le_mul_right (w*z) boundM
    rw [mul_assoc 12,mul_comm (327000*W*T*B)] at comp
    omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma flexible {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : m ≤ b := hx.2.2.1
  exact ⟨b-m,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma secondPower :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,3,false),(7,2,false),(19,1,false),(23,1,false),
        (31,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 61) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨W,l⟩,ys⟩ := ys
  · contradiction
  obtain _ | ⟨⟨T,t⟩,ys⟩ := ys
  · simp at hsize
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨wlo,_,hW,_,wm,tlo,_,hT,_,tm,lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨r,_,h1,rfl⟩ := flexible hx
  obtain ⟨s,_,h2,rfl⟩ := flexible h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  rw [List.forall₂_nil_left_iff.mp h5]
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero wm.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tm.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change 61 ≤ W at wlo
  change W+2 ≤ T at tlo
  change T+2 ≤ B at lb
  have cw : First W T := ⟨hW,by omega,by omega⟩
  have ch : Choice T := ⟨hT,by omega⟩
  have hb : Valid T B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish cw ch hb (r := r) (s := s+1) (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) (.inr ⟨by omega,wlo⟩) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

private lemma fixed {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show m = b from hx.2.2.2 rfl]⟩

private lemma singlePower :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,3,false),(7,1,true),(19,1,false),(23,1,false),
        (31,1,false),(47,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 61) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨T,t⟩,ys⟩ := ys
  · simp at hsize
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨tlo,_,hT,_,tm,lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨r,_,h1,rfl⟩ := flexible hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  obtain ⟨g,_,h6,rfl⟩ := flexible h5
  rw [List.forall₂_nil_left_iff.mp h6]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tm.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change 61 ≤ T at tlo
  change T+2 ≤ B at lb
  have cw : First 47 T := ⟨by decide,by decide,by omega⟩
  have ch : Choice T := ⟨hT,by omega⟩
  have hb : Valid T B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish cw ch hb (r := r) (s := 0) (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) (.inl ⟨rfl,rfl⟩) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

end VaryThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  exact ⟨VaryThree.secondPower,VaryThree.singlePower⟩
