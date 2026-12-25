import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @para1lel
-- Bound the first three free primes by the mass of the five-prime tail.
-- Scaled divisor intervals and modular obstruction certificates then
-- exclude all positive excesses, including the ones below 19.
namespace VaryThree
open Finset

private abbrev Valid (T B : ℕ) := Nat.Prime B ∧ 41 ≤ B ∧ T < B
private abbrev Choice (T : ℕ) := Nat.Prime T ∧ 41 ≤ T
private abbrev First (W T : ℕ) := Nat.Prime W ∧ 41 ≤ W ∧ W < T
private abbrev M (X W T B : ℕ) := 126063 * X * W * T * B
private abbrev Fixed (X W : ℕ) := Nat.Prime X ∧ 37 ≤ X ∧ X < W ∧ (X = 37)
variable {X W T B : ℕ}

private abbrev Base (a : ℕ) := a ∣ 126063 ∧ a < 126063

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (15000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ 126063 ∧ x < 126063 ∧ x + 18 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 15000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 15000 ≤ b := by simpa [extend] using ok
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

private lemma base_interval : Covers (Base) 15000 := by
  have box : ∀ i : Fin 46, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 19 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ 126063 ∧ d < 126063 ∧ d ≤ 27 := by decide
  let l := [29, 69, 87, 207, 261, 667, 783, 1827, 2001, 5481, 6003, 14007, 18009]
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

private lemma initial (cx : Fixed X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) (lt : B < 5034) :
    Covers (Div (M X W T B)) (15000*X*W*T*B) := by
  have xl := cx.2.1
  have xw := cx.2.2.1
  have wl := cw.2.1
  have wt := cw.2.2
  have tb := hb.2.2
  have base (p : ℕ) (hp : p.Prime) (pl : 37 ≤ p) : p.Coprime 126063 := by
    have cop (r : ℕ) (hr : 0 < r) (le : r < p) : p.Coprime r :=
      hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    rw [show 126063 = 3*3*3*7*23*29 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have next (p : ℕ) (hp : p.Prime) (pl : X < p) : p.Coprime (126063*X) :=
    (base p hp (by omega)).mul_right ((Nat.coprime_primes hp cx.1).mpr pl.ne')
  have one : Covers (Div (126063*X)) (15000*X) :=
    prime_copy (m := 126063) base_interval cx.1.pos
      (cx.1.coprime_iff_not_dvd.mp (base X cx.1 xl)) (by omega) (by rw [mul_comm X]; omega)
  have two : Covers (Div (126063*X*W)) (15000*X*W) :=
    prime_copy one cw.1.pos (cw.1.coprime_iff_not_dvd.mp (next W cw.1 xw)) (by omega) (by rw [mul_comm W]; omega)
  have nt := (next T ch.1 (by omega)).mul_right ((Nat.coprime_primes ch.1 cw.1).mpr wt.ne')
  have sz := Nat.mul_le_mul (Nat.mul_le_mul_left 15000 xl) wl
  have three : Covers (Div (126063*X*W*T)) (15000*X*W*T) :=
    prime_copy two ch.1.pos (ch.1.coprime_iff_not_dvd.mp nt) (by omega) (by rw [mul_comm T]; omega)
  have nb := ((next B hb.1 (by omega)).mul_right
    ((Nat.coprime_primes hb.1 cw.1).mpr (wt.trans tb).ne')).mul_right
      ((Nat.coprime_primes hb.1 ch.1).mpr tb.ne')
  have sz' := Nat.mul_le_mul sz ch.2
  exact prime_copy three hb.1.pos (hb.1.coprime_iff_not_dvd.mp nb) (by omega) (by rw [mul_comm B]; omega)

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap (cx : Fixed X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) (lt : B < 5034) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M X W T B)) (qm : ¬q ∣ (M X W T B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 43 ≤ p) (bound : (M X W T B)*R < 10^21) (weird : ((M X W T B)*R).Weird)
    (lb : 2*((M X W T B)*R)+19 ≤ ArithmeticFunction.sigma 1 ((M X W T B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M X W T B)*R) ≤ 2*((M X W T B)*R)+R*(15000*X*W*T*B)) : False := by
  have xp := cx.2.1
  have wp := cw.2.1
  have tp := ch.2
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 3110706722 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 126063 xp) wp) tp) hb.2.1)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have wide := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15000 xp) wp) tp) hb.2.1
  have widep := Nat.mul_le_mul pl wide
  have d1 : ∀ d, Div (M X W T B) d → ¬ Div (M X W T B) (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial cx cw ch hb lt) (by omega) (initial cx cw ch hb lt) hp.pos (by omega) d1
  have d2 : ∀ d, Div (M X W T B) d → ¬(Div (M X W T B) (R*d) ∨ ∃ a, Div (M X W T B) a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy (initial cx cw ch hb lt) (by omega) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M X W T B)*R).divisors, d) - 2*((M X W T B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M X W T B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Div (M X W T B) a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M X W T B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M X W T B)*R)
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

private def A (X W T B r s u e f g v h : ℕ) :=
  3^(r+3) * 7^(s+1) * 23^(u+1)*29^(e+1) * X^(f+1) * W^(g+1) * T^(v+1) * B^(h+1)

private def S (X W T B r s u e f g v h : ℕ) :=
  ps 3 (r+3) * ps 7 (s+1) * ps 23 (u+1) * ps 29 (e+1) * ps X (f+1) * ps W (g+1) * ps T (v+1) * ps B (h+1)

private lemma factored (X W T B r s u e f g v h : ℕ) :
    A X W T B r s u e f g v h = M X W T B * (3^r * 7^s * 23^u * 29^e * X^f * W^g * T^v * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 1000000 in
private lemma sigA (cx : Fixed X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) (r s u e f g v h : ℕ) :
    sigma 1 (A X W T B r s u e f g v h) = S X W T B r s u e f g v h := by
  have xl := cx.2.1
  have xw := cx.2.2.1
  have wl := cw.2.1
  have wt := cw.2.2
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^(r+3)*7^(s+1)*23^(u+1)*29^(e+1)*X^(f+1)*W^(g+1)*T^(v+1)).Coprime B := by
    have tp := ch.2
    have tb := hb.2
    have cop (x : ℕ) (hr : 0 < x) (le : x < B) : x.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have tc : (3^(r+3)*7^(s+1)*23^(u+1)*29^(e+1)*X^(f+1)*W^(g+1)).Coprime T := by
    have tp := ch.2
    have step (r : ℕ) (hr : 0 < r) (le : r < T) : r.Coprime T :=
      (ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have wc : (3^(r+3)*7^(s+1)*23^(u+1)*29^(e+1)*X^(f+1)).Coprime W := by
    have step (x : ℕ) (hr : 0 < x) (le : x < W) : x.Coprime W :=
      (cw.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have xc : (3^(r+3)*7^(s+1)*23^(u+1)*29^(e+1)).Coprime X := by
    have step (x : ℕ) (hr : 0 < x) (le : x < X) : x.Coprime X :=
      (cx.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  rw [rule _ _ _ cop hb.1,rule _ _ _ tc ch.1,rule _ _ _ wc cw.1,rule _ _ _ xc cx.1,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma tail_coprime (cx : Fixed X W) (cw : First W T) (tp : 0 < T) (hB : Valid T B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (r s u e f g v i : ℕ) : p.Coprime (A X W T B r s u e f g v i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
  have xl := cx.2.1
  have xw := cx.2.2.1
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

private def K (X W T r s u e f g v : ℕ) :=
  3^(r+3) * 7^(s+1) * 23^(u+1)*29^(e+1) * X^(f+1) * W^(g+1) * T^(v+1)
private def J (X W T r s u e f g v : ℕ) :=
  ps 3 (r+3) * ps 7 (s+1) * ps 23 (u+1) * ps 29 (e+1) * ps X (f+1) * ps W (g+1) * ps T (v+1)

private def strip (Z Y r : ℕ) : Prop :=
  r.Prime → ∀ k : Fin 4, r^(k.val+1) ∣ Z → ps r (k.val+1) ∣ Y → r^3*Z < (r-1)^3*Y

private instance (Z Y r : ℕ) : Decidable (strip Z Y r) := by unfold strip; infer_instance

private def sieve (Z Y base : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let r := 2*(base+n)+1
    if Z % r == 0 then decide (strip Z Y r) && sieve Z Y base n
    else sieve Z Y base n

private lemma sieve_sound {Z Y base n k : ℕ} (checked : sieve Z Y base n = true)
    (lo : base ≤ k) (hi : k < base+n) (div : 2*k+1 ∣ Z) : strip Z Y (2*k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sieve] at checked
    by_cases eq : k = base+n
    · subst k
      rw [Nat.mod_eq_zero_of_dvd div] at checked
      have h : (decide (strip Z Y (2*(base+n)+1)) && sieve Z Y base n) = true := checked
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · apply ih _ (by omega)
      split at checked
      · simp only [Bool.and_eq_true] at checked
        exact checked.2
      · exact checked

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
         261^3*Z < 260^3*Y ∧ sieve Z Y 20 110 = true)

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

private def coreN (X W r s u e f g : ℕ) :=
  3^(r+3) * 7^(s+1) * 23^(u+1)*29^(e+1) * X^(f+1) * W^(g+1)
private def prefixSum (X W r s u e f g : ℕ) :=
  ps 3 (r+3) * ps 7 (s+1) * ps 23 (u+1) * ps 29 (e+1) * ps X (f+1) * ps W (g+1)

private abbrev wheel : ℕ := 3*5*7*11*13*17*19*23*29*31*37

private lemma copWheel {p : ℕ} (hp : p.Prime) (pl : 41 ≤ p) : p.Coprime wheel := by
  have step (r : ℕ) (hr : 0 < r) (le : r ≤ 37) : p.Coprime r :=
    hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
  unfold wheel
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

private def cell (U V T : ℕ) : Prop :=
  T.Coprime wheel → ∀ v : Fin 4, U*T^(v.val+1)*(T*T*T) < 10^21 →
    checkPair (U*T^(v.val+1)) (V*ps T (v.val+1))

private instance (U V T : ℕ) : Decidable (cell U V T) := by unfold cell; infer_instance

-- Every proposed lower bound on the seventh prime must permit abundance
-- even after replacing all four unknown abundancy ratios by x / (x - 1).
private def feasible (U V T : ℕ) : Prop :=
  ∀ x, 2 ≤ x → x ≤ T → 2*U*(x-1)^4 < V*x^4

private lemma feasible_of_abundant {U V p q i j v h : ℕ} (lp : T ≤ B) (pq : B ≤ p) (qr : p ≤ q)
    (ab : 2*(U*T^(v+1)*B^(h+1)*(p^i*q^j)) < V*ps T (v+1)*ps B (h+1)*(ps p i*ps q j)) :
    feasible U V T := by
  intro x xl xt
  have bound := Nat.mul_le_mul (Nat.mul_le_mul
    (ps_bound (k := x-1) (p := T) (by omega) (v+1))
    (ps_bound (k := x-1) (p := B) (by omega) (h+1)))
    (Nat.mul_le_mul (ps_bound (k := x-1) (p := p) (by omega) i)
      (ps_bound (k := x-1) (p := q) (by omega) j))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at bound
  have hlt := Nat.mul_lt_mul_of_pos_left ab (pow_pos (by omega : 0 < x-1) 4)
  have hle := Nat.mul_le_mul_left V bound
  suffices (2*U*(x-1)^4)*(T^(v+1)*B^(h+1)*(p^i*q^j)) <
      (V*x^4)*(T^(v+1)*B^(h+1)*(p^i*q^j)) from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = (x-1)^4*(2*(U*T^(v+1)*B^(h+1)*(p^i*q^j))) := by ring
    _ < _ := hlt
    _ = V*((((x-1)*ps T (v+1))*((x-1)*ps B (h+1)))*(((x-1)*ps p i)*((x-1)*ps q j))) := by ring
    _ ≤ _ := hle
    _ = _ := by ring

-- The third free prime never needs to be tried past the fourth root
-- of the remaining budget. Stop the scan there for each prefix.
private def scan (U V : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n+1 => if U*x^4 < 10^21 ∧ 2*U*(x-1)^4 < V*x^4 then decide (cell U V x) && scan U V (x+2) n else true

private lemma scan_sound {U V x n : ℕ} (checked : scan U V x n = true)
    {k : ℕ} (hk : k < n) (fit : U*(x+2*k)^4 < 10^21)
    (xl : 2 ≤ x) (ratio : feasible U V (x+2*k)) : cell U V (x+2*k) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    have less : U*x^4 < 10^21 := by
      apply lt_of_le_of_lt _ fit
      gcongr
      omega
    rw [scan, if_pos (And.intro less (ratio x xl (by omega))), Bool.and_eq_true, decide_eq_true_eq] at checked
    cases k with
    | zero => simpa using checked.1
    | succ k =>
      rw [show x+2*(k+1) = x+2+2*k by omega] at fit ratio ⊢
      exact ih checked.2 (by omega) fit (by omega) ratio

private def rowOK (U V W : ℕ) : Prop :=
  18 < (2*U).gcd V ∨ scan U V (W+2) 735 = true

private instance (U V W : ℕ) : Decidable (rowOK U V W) := by unfold rowOK; infer_instance

private lemma row_sound {U V v : ℕ} (cw : First W T) (ch : Choice T) (small : T < 1513)
    (pos : 0 < U) (full : U*T^(v+1)*(T*T*T) < 10^21) (vl : v < 4) (ratio : feasible U V T) (row : rowOK U V W) :
    checkPair (U*T^(v+1)) (V*ps T (v+1)) := by
  have tp := ch.2
  rcases row with big|all
  · left
    have dv : (2*U).gcd V ∣ (2*(U*T^(v+1))).gcd (V*ps T (v+1)) := by
      rw [←mul_assoc 2]
      exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    exact big.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) dv)
  have wt := cw.2.2
  obtain ⟨i,hi⟩ := cw.1.odd_of_ne_two (by have := cw.2.1; omega)
  obtain ⟨j,hj⟩ := ch.1.odd_of_ne_two (by omega)
  have eq : W+2+2*(j-i-1) = T := by omega
  have fit : U*T^4 < 10^21 := by
    rw [show U*T^4 = U*T*(T*T*T) by ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero v) _))).trans_lt full
  have checked := scan_sound all (k := j-i-1) (by omega) (eq.symm ▸ fit) (by omega) (eq.symm ▸ ratio)
  rw [eq] at checked
  exact checked (copWheel ch.1 ch.2) ⟨v,vl⟩ full

private def casesAt (X : ℕ) : Prop :=
  ∀ i : Fin 347,
    let W := 41+2*i.val
    X < W → 126063*X*W^5 < 10^21 → W.Coprime wheel → ∀ u : Fin 5, ∀ e : Fin (5-u.val),
    ∀ f : Fin (5-u.val-e.val), ∀ g : Fin (5-u.val-e.val-f.val),
      coreN X W 0 0 u.val e.val f.val g.val * W^4 < 10^21 →
      ∀ s : Fin 8, coreN X W 0 s.val u.val e.val f.val g.val * W^4 < 10^21 →
      ∀ r : Fin 14,
        let U := coreN X W r.val s.val u.val e.val f.val g.val
        let V := prefixSum X W r.val s.val u.val e.val f.val g.val
        U*W^4 < 10^21 → rowOK U V W

private instance (X : ℕ) : Decidable (casesAt X) := by unfold casesAt; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma checked37 : casesAt 37 := by decide +kernel

set_option maxHeartbeats 1300000 in
private lemma selected (cx : Fixed X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) {r s u e f g v h : ℕ}
    (size : A X W T B r s u e f g v h * (B*B) < 10^21)
    (ratio : feasible (coreN X W r s u e f g) (prefixSum X W r s u e f g) T) :
    B < 5034 ∧ h < 4 ∧ checkPair (K X W T r s u e f g v) (J X W T r s u e f g v) := by
  have x := cx.2.1
  have xw := cx.2.2.1
  have w := cw.2.1
  have wt := cw.2.2.le
  have t := ch.2
  have b := hb.2.1
  have tb := hb.2.2.le
  have mass : 126063*X*W*T*B*(B*B)* (23^u*29^e*X^f*W^g)*(3^r*7^s*(T^v*B^h)) < 10^21 := by
    rw [factored] at size
    unfold M at size
    convert size using 1
    ring
  have mn : 126063*X*W*T*B*(B*B) ≤ 126063*X*W*T*B*(B*B)*(23^u*29^e*X^f*W^g) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have mm := (Nat.le_mul_of_pos_right _ (show 0 < 3^r*7^s*(T^v*B^h) by positivity)).trans_lt mass
  have sz := mn.trans_lt mm
  have boundW : 126063*X*W^5 < 10^21 := by
    have wb := wt.trans tb
    rw [show 126063*X*W^5 = 126063*X*W*W*W*(W*W) by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ wt) wb) (Nat.mul_le_mul wb wb)).trans_lt sz
  have first : W < 735 := by
    by_contra! big
    have lb := (big.trans wt).trans tb
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 126063 x) big) (big.trans wt)) lb) (Nat.mul_le_mul lb lb)).trans_lt sz
    omega
  have small : T < 1513 := by
    by_contra! big
    have lb := big.trans tb
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 126063 x) w) big) lb) (Nat.mul_le_mul lb lb)).trans_lt sz
    omega
  have lt : B < 5034 := by
    by_contra! big
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 126063 x) w) t) big) (Nat.mul_le_mul big big)).trans_lt sz
    omega
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 126063 x) w) t) b) (Nat.mul_le_mul b b)
  have lim : 3^r*7^s*(T^v*B^h) ≤ 1850509 := by
    have := (Nat.mul_le_mul_right _ (low.trans mn)).trans_lt mass
    omega
  have rs : 3^r*7^s ≤ 1850509 := (Nat.le_mul_of_pos_right _ (by positivity)).trans lim
  have rl : r < 14 := by
    by_contra! high
    have := (Nat.pow_le_pow_right (by decide : 0 < 3) high).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans rs)
    omega
  have sl : s < 8 := by
    by_contra! high
    have := (Nat.pow_le_pow_right (by decide : 0 < 7) high).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans rs)
    omega
  have vl : v < 4 := by
    by_contra! high
    have mid : T^v*B^h ≤ 1850509 := (Nat.le_mul_of_pos_left _ (by positivity)).trans lim
    have := (Nat.pow_le_pow_left t 4).trans ((Nat.pow_le_pow_right (by omega : 0 < T) high).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans mid))
    omega
  have hl : h < 4 := by
    by_contra! high
    have mid : T^v*B^h ≤ 1850509 := (Nat.le_mul_of_pos_left _ (by positivity)).trans lim
    have := (Nat.pow_le_pow_left b 4).trans ((Nat.pow_le_pow_right (by omega : 0 < B) high).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans mid))
    omega
  have exp : u+e+f+g < 5 := by
    by_contra! high
    have wb : 23^5 ≤ 23^u*29^e*X^f*W^g := by
      apply (Nat.pow_le_pow_right (by decide : 0 < 23) high).trans
      rw [pow_add,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)
    have := (Nat.mul_le_mul low wb).trans_lt mm
    omega
  have row : casesAt X := cx.2.2.2.symm ▸ checked37
  obtain ⟨i,hi⟩ := cw.1.odd_of_ne_two (by omega)
  have eq : 41+2*(i-20) = W := by omega
  have tab := row ⟨i-20,by omega⟩
  simp only [eq] at tab
  have full : K X W T r s u e f g v*(T*T*T) < 10^21 := by
    have hh := Nat.mul_le_mul (tb.trans (Nat.le_self_pow (Nat.succ_ne_zero h) B)) (Nat.mul_le_mul tb tb)
    rw [←mul_assoc T] at hh
    have hh' := Nat.mul_le_mul_left (K X W T r s u e f g v) hh
    rw [←mul_assoc (K X W T r s u e f g v) (B^(h+1))] at hh'
    exact hh'.trans_lt size
  have fit : coreN X W r s u e f g*W^4 < 10^21 := by
    rw [show W^4 = W*(W*W*W) by ring, ←mul_assoc]
    have vv := wt.trans (Nat.le_self_pow (Nat.succ_ne_zero v) T)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ vv)
      (Nat.mul_le_mul (Nat.mul_le_mul wt wt) wt)).trans_lt full
  have fitR : coreN X W 0 s u e f g*W^4 < 10^21 := by
    apply lt_of_le_of_lt _ fit
    unfold coreN
    gcongr <;> omega
  have fitS : coreN X W 0 0 u e f g*W^4 < 10^21 := by
    apply lt_of_le_of_lt _ fitR
    unfold coreN
    gcongr <;> omega
  have q := tab xw boundW (copWheel cw.1 w) ⟨u,by omega⟩ ⟨e,by dsimp;omega⟩
    ⟨f,by dsimp;omega⟩ ⟨g,by dsimp;omega⟩ fitS ⟨s,sl⟩ fitR ⟨r,rl⟩ fit
  exact ⟨lt,hl,row_sound cw ch small (by positivity) full vl ratio q⟩

private lemma cert_sound {B h U V Z Y : ℕ} (bp : B.Prime) (bl : 41 ≤ B) (largeB : 261 ≤ B → 260^3*Y ≤ 261^3*Z)
    (ratio : (B-1)^3*Y ≤ B^3*Z) (hl : h < 4) (pos : 0 < U) (vp : 0 < V) (zp : 0 < Z) (dz : B^(h+1) ∣ Z)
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
  change 261^3*(V*s/d-a) < 260^3*((2*U*(V*s/d-a)+d*t)/V) ∧
    sieve (V*s/d-a) ((2*U*(V*s/d-a)+d*t)/V) 20 110 = true at bad
  rw [hz,hy] at bad
  have bh : B < 261 := by
    by_contra! big
    exact bad.1.not_ge (largeB big)
  obtain ⟨k,hk⟩ := bp.odd_of_ne_two (by omega)
  have div : B ∣ Z := (dvd_pow_self B (Nat.succ_ne_zero _)).trans dz
  have test := sieve_sound (k := k) bad.2 (by omega) (by omega) (hk ▸ div)
  rw [←hk] at test
  exact (test bp ⟨h,hl⟩ dz dy).not_ge ratio

private lemma upper {a p q i j : ℕ} (pl : 43 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/10 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 42) pl i) (ps_bound (k := 42) (p := q) (by omega) j))
  have h' : (42*42)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*43*43)*(a*(p^i*q^j)) := by linarith only [h]
  omega

set_option maxHeartbeats 1300000 in
private lemma finish (cx : Fixed X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) {r s u e f g v h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A X W T B r s u e f g v h * (p^i*q^j) < 10^21)
    (weird : (A X W T B r s u e f g v h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A X W T B r s u e f g v h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have xp0 := cx.2.1
  have wp0 := cw.2.1
  have tp := ch.2
  have tpos : 0 < T := by omega
  have bp : 0 < B := hb.1.pos
  let a := A X W T B r s u e f g v h
  let w := 3^r * 7^s * 23^u * 29^e * X^f * W^g * T^v * B^h
  let z := p^i*q^j
  have af : a = M X W T B*w := factored X W T B r s u e f g v h
  have cp : p.Coprime a := tail_coprime cx cw tpos hb hp (by omega) r s u e f g v h
  have cq : q.Coprime a := tail_coprime cx cw tpos hb hq (by omega) r s u e f g v h
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S X W T B r s u e f g v h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA cx cw ch hb]
  have ab : 2*(a*z) < S X W T B r s u e f g v h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have wp : 0 < w := by unfold w; positivity
  have pl : 43 ≤ p := by have := hb.2; omega
  have size : A X W T B r s u e f g v h * (B*B) < 10^21 := by
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((show B ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show B ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound
  have ratio : feasible (coreN X W r s u e f g) (prefixSum X W r s u e f g) T :=
    feasible_of_abundant (i := i) (j := j) (v := v) (h := h) hb.2.2.le (by omega : B ≤ p) pq.le ab
  obtain ⟨lt,hl,row⟩ := selected cx cw ch hb size ratio
  have low : 2*(a*z)+19 ≤ sigma 1 (a*z) := by
    rw [sig]
    change 2*(K X W T r s u e f g v * B^(h+1)*z)+19 ≤ J X W T r s u e f g v * ps B (h+1) * (ps p i*ps q j)
    change 2*(K X W T r s u e f g v * B^(h+1)*z) < J X W T r s u e f g v * ps B (h+1) * (ps p i*ps q j) at ab
    change K X W T r s u e f g v * B^(h+1)*z < 10^21 at bound
    rw [mul_assoc (K X W T r s u e f g v),mul_assoc (J X W T r s u e f g v)] at ab ⊢
    rw [mul_assoc (K X W T r s u e f g v)] at bound
    have vp : 0 < J X W T r s u e f g v := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at ab;omega)
    have large : 261 ≤ B → 260^3*(ps B (h+1)*(ps p i*ps q j)) ≤ 261^3*(B^(h+1)*z) := by
      intro high
      have ratio := Nat.mul_le_mul (ps_bound (k := 260) high (h+1))
        (Nat.mul_le_mul (ps_bound (k := 260) (p := p) (by omega) i)
          (ps_bound (k := 260) (p := q) (by omega) j))
      unfold z
      linarith only [ratio]
    have residual : (B-1)^3*(ps B (h+1)*(ps p i*ps q j)) ≤ B^3*(B^(h+1)*z) := by
      have hs := Nat.mul_le_mul (ps_bound (k := B-1) (p := B) (by omega) (h+1))
        (Nat.mul_le_mul (ps_bound (k := B-1) (p := p) (by omega) i)
          (ps_bound (k := B-1) (p := q) (by omega) j))
      rw [Nat.sub_add_cancel bp] at hs
      unfold z
      linarith only [hs]
    exact cert_sound hb.1 hb.2.1 large residual hl (by unfold K; positivity) vp
      (Nat.mul_pos (pow_pos bp _) (Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)))
      (dvd_mul_right _ _) (dvd_mul_right _ _) bound row ab
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/10 :=
    upper pl pq defA cp cq hp hq
  have fac : A X W T B r s u e f g v h * (p^i*q^j) = M X W T B*(w*z) := by rw [show A X W T B r s u e f g v h = M X W T B*w from af, mul_assoc]
  change 2*(A X W T B r s u e f g v h * (p^i*q^j))+19 ≤ sigma 1 (A X W T B r s u e f g v h * (p^i*q^j)) at low
  change sigma 1 (A X W T B r s u e f g v h * (p^i*q^j)) ≤
    2*(A X W T B r s u e f g v h * (p^i*q^j)) + (A X W T B r s u e f g v h * (p^i*q^j))/10 at high
  rw [fac] at bound weird low high
  have dv : M X W T B ∣ a := by rw [af]; exact dvd_mul_right (M X W T B) w
  refine no_gap cx cw ch hb lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have boundM : M X W T B ≤ 10 * (15000*X*W*T*B) := by
      unfold M
      linarith only [Nat.zero_le (X*W*T*B)]
    have comp := Nat.mul_le_mul_right (w*z) boundM
    rw [mul_assoc 10,mul_comm (15000*X*W*T*B)] at comp
    omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma flexible {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : m ≤ b := hx.2.2.1
  exact ⟨b-m,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma at37 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,3,false),(7,1,false),(23,1,false),(29,1,false),(37,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 39) ∧ ys.length = 5 →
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
  change 39 ≤ W at wlo
  have w41 : 41 ≤ W := by
    by_contra! sm
    interval_cases W <;> norm_num at hW
  change W+2 ≤ T at tlo
  change T+2 ≤ B at lb
  have cx : Fixed 37 W := ⟨by decide,by decide,by omega,rfl⟩
  have cw : First W T := ⟨hW,by omega,by omega⟩
  have ch : Choice T := ⟨hT,by omega⟩
  have hb : Valid T B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish cx cw ch hb (r := r) (s := s) (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

private def Closes (slots : List (ℕ × ℕ × Bool)) (next count : ℕ) : Prop :=
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = count →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private lemma extendSlots {slots xs p k} (fit : List.Forall₂ Fit slots xs)
    (hp : Nat.Prime p) (hk : 0 < k) :
    List.Forall₂ Fit (slots ++ [(p,1,false)]) (xs ++ [(p,k)]) := by
  induction fit with
  | nil => exact .cons ⟨hp,rfl,hk,by simp⟩ .nil
  | cons h _ ih => exact .cons h ih

private def slots : List (ℕ × ℕ × Bool) := [(3,3,false),(7,1,false),(23,1,false),(29,1,false)]

private lemma tail (low : Closes (slots ++ [(31,1,false)]) 33 5) (high : Closes slots 39 6) :
    Closes slots 31 6 := by
  intro xs ys input ord
  obtain ⟨hx,hy,sz⟩ := input
  obtain _ | ⟨⟨X,k⟩,ys⟩ := ys
  · contradiction
  obtain ⟨xl,xt,xp,xo,xk,rest⟩ := hy
  change 31 ≤ X at xl
  change Nat.Prime X at xp
  by_cases big : 39 ≤ X
  · exact high xs ((X,k)::ys) ⟨hx,⟨big,xt,xp,xo,xk,rest⟩,sz⟩ ord
  have fit := extendSlots hx xp xk
  have len : ys.length = 5 := by simpa using sz
  have ord' : ((∀ x ∈ (xs ++ [(X,k)]) ++ ys, x.1.Prime) ∧
      ((xs ++ [(X,k)]) ++ ys).Pairwise (fun x y => x.1 < y.1)) := by
    simpa only [List.append_assoc,List.singleton_append] using ord
  have split : X = 31 ∨ X = 37 := by
    interval_cases X <;> first | decide | norm_num at xp
  rcases split with rfl|rfl
  · have step := low (xs ++ [(31,k)]) ys ⟨fit,rest,len⟩ ord'
    simpa only [List.append_assoc,List.singleton_append] using step
  · have step := at37 (xs ++ [(37,k)]) ys ⟨fit,rest,len⟩ ord'
    simpa only [List.append_assoc,List.singleton_append] using step

end VaryThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro cases
  exact VaryThree.tail cases.1 cases.2.1
