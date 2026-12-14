import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- The first of seven larger primes is below 67 by the abundancy ratio.
-- On each of the five possible kernels, extend one interval of divisor sums.
-- All smaller admissible sums use only proper divisors of 1305.
namespace VaryThree
open Finset

private abbrev Valid (T B : ℕ) := Nat.Prime B ∧ 43 ≤ B ∧ T < B
private abbrev Choice (T : ℕ) := Nat.Prime T ∧ 43 ≤ T
private abbrev First (W T : ℕ) := Nat.Prime W ∧ 43 ≤ W ∧ W < T
private abbrev M (Y X W T B : ℕ) := (1305*Y) * X * W * T * B
variable {Y X W T B : ℕ}

private abbrev Div (m a : ℕ) := a ∣ m ∧ a < m
private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 124 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend (Y : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (24000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ (1305*Y) ∧ x < (1305*Y) ∧ x + 123 ≤ b) && extend Y x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Div (1305*Y) d ∧ d ≤ lo) b) (ok : extend Y lo b l = true) :
    Covers (Div (1305*Y)) 24000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 24000 ≤ b := by simpa [extend] using ok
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


-- Check the nine fixed divisors once. Only the two possible additions
-- Y and 3Y have to be reconsidered for each value of the first prime.
private def common : Finset ℕ := {1,3,5,9,15,29,45,87,145}
private def bonus (y : ℕ) : Finset ℕ := {y,3*y}
private def gaps : List ℕ := [2, 7, 11, 22, 26, 31, 36, 40, 67, 71, 76, 81, 85, 109, 113, 118, 123, 127, 212, 216, 221, 226, 230, 254, 258, 263, 268, 272, 299, 303, 308, 313, 317, 328, 332, 337]
private def extras (y : ℕ) := [261,435,15*y,1305,45*y,87*y,145*y,261*y]
private def ready (y : ℕ) : Prop :=
  (∀ i : Fin 261, ∃ s ∈ (bonus y).powerset,
    (∑ d ∈ s, d) ≤ i.val+124 ∧ (i.val+124 - ∑ d ∈ s, d) < 340 ∧
    (i.val+124 - ∑ d ∈ s, d) ∉ gaps) ∧
  (∀ d ∈ common ∪ bonus y, d ∣ 1305*y ∧ d < 1305*y ∧ d ≤ 183) ∧
  (∀ d ∈ bonus y, d ∉ common) ∧ extend y 183 384 (extras y) = true
private instance (y : ℕ) : Decidable (ready y) := by unfold ready; infer_instance

set_option maxHeartbeats 5000000 in
private lemma sums : ∀ n : Fin 340, n.val ∉ gaps →
    ∃ s ∈ common.powerset, ∑ d ∈ s, d = n.val := by decide +kernel

set_option maxHeartbeats 3000000 in
private lemma prepare : ∀ i : Fin 24, Nat.Prime (43+i.val) → ready (43+i.val) := by decide +kernel

private lemma base_interval (cy : First Y X) (yl : Y < 67) : Covers (Div (1305*Y)) 24000 := by
  have ly := cy.2.1
  have eq : 43 + (Y-43) = Y := by omega
  have cert := prepare ⟨Y-43,by omega⟩
  dsimp only at cert
  rw [eq] at cert
  obtain ⟨box,good,sep,ex⟩ := cert cy.1
  apply extend_sound (extras Y) 183 384 _ ex
  intro t hl hu
  obtain ⟨s,hs,lo,hi,ok⟩ := box ⟨t-124,by omega⟩
  dsimp only at lo hi ok
  rw [Nat.sub_add_cancel hl] at lo hi ok
  obtain ⟨a,ha,he⟩ := sums ⟨t - ∑ d ∈ s, d,hi⟩ ok
  have dis : Disjoint a s := disjoint_left.mpr fun d hd hd' =>
    sep d (mem_powerset.mp hs hd') (mem_powerset.mp ha hd)
  refine ⟨a ∪ s, ?_, ?_⟩
  · intro d hd
    apply and_assoc.mpr
    apply good
    exact union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hs) hd
  · rw [sum_union dis,he]
    exact Nat.sub_add_cancel lo

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 124, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 124 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 124 + r*124 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-124)/r) L
  have kl : 124 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-124 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-124)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-124) hr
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

private lemma prime_copy {m r b c : ℕ} (base : Covers (Div m) b)
    (hr : 0 < r) (nr : ¬r ∣ m) (gap : 124 + r*124 ≤ b) (le : c ≤ b+r*b) :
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

private lemma initial (cy : First Y X) (cx : First X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) (yl : Y < 67) (xs : X < 81) (lt : B < 7168) :
    Covers (Div (M Y X W T B)) (24000*X*W*T*B) := by
  have yl0 := cy.2.1
  have yx := cy.2.2
  have xl := cx.2.1
  have xw := cx.2.2
  have wl := cw.2.1
  have wt := cw.2.2
  have tb := hb.2.2
  have base (p : ℕ) (hp : p.Prime) (pl : Y < p) : p.Coprime (1305*Y) := by
    have cop (r : ℕ) (hr : 0 < r) (le : r < p) : p.Coprime r :=
      hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    rw [show 1305 = 3*3*5*29 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have next (p : ℕ) (hp : p.Prime) (pl : X < p) : p.Coprime ((1305*Y)*X) :=
    (base p hp (by omega)).mul_right ((Nat.coprime_primes hp cx.1).mpr pl.ne')
  have one : Covers (Div ((1305*Y)*X)) (24000*X) :=
    prime_copy (m := (1305*Y)) (base_interval cy yl) cx.1.pos
      (cx.1.coprime_iff_not_dvd.mp (base X cx.1 yx)) (by omega) (by rw [mul_comm X]; omega)
  have two : Covers (Div ((1305*Y)*X*W)) (24000*X*W) :=
    prime_copy one cw.1.pos (cw.1.coprime_iff_not_dvd.mp (next W cw.1 xw)) (by omega) (by rw [mul_comm W]; omega)
  have nt := (next T ch.1 (by omega)).mul_right ((Nat.coprime_primes ch.1 cw.1).mpr wt.ne')
  have sz := Nat.mul_le_mul (Nat.mul_le_mul_left 24000 xl) wl
  have three : Covers (Div ((1305*Y)*X*W*T)) (24000*X*W*T) :=
    prime_copy two ch.1.pos (ch.1.coprime_iff_not_dvd.mp nt) (by omega) (by rw [mul_comm T]; omega)
  have nb := ((next B hb.1 (by omega)).mul_right
    ((Nat.coprime_primes hb.1 cw.1).mpr (wt.trans tb).ne')).mul_right
      ((Nat.coprime_primes hb.1 ch.1).mpr tb.ne')
  have sz' := Nat.mul_le_mul sz ch.2
  exact prime_copy three hb.1.pos (hb.1.coprime_iff_not_dvd.mp nb) (by omega) (by rw [mul_comm B]; omega)

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma small (n : ℕ) (odd : Odd n) (dv : 1305 ∣ n)
    (twelve : 12 ∣ ArithmeticFunction.sigma 1 n) (weird : n.Weird)
    (small : ArithmeticFunction.sigma 1 n < 2*n+124) : False := by
  let seed : Finset ℕ := {1,3,5,9,15,29,45,87}
  have box : ∀ i : Fin 10, ∃ s ∈ seed.powerset, ∑ d ∈ s, d = i.val*12 + 6 := by
    unfold seed; decide +kernel
  have good : ∀ d ∈ seed, d ∣ 1305 ∧ d < 1305 := by unfold seed; decide
  have tri : 3 ∣ n := (show 3 ∣ 1305 by decide).trans dv
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [ArithmeticFunction.sigma_one_apply] at twelve small
  obtain ⟨k,hk⟩ := odd
  have np : 0 < n := by omega
  have mn := Nat.le_of_dvd np dv
  let t := (∑ d ∈ n.divisors, d) - 2*n
  obtain ⟨s,hs,he⟩ := box ⟨t/12,by unfold t; omega⟩
  have subset : s ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := good d (mem_powerset.mp hs hd)
    exact Nat.mem_properDivisors.mpr ⟨a.trans dv,b.trans_le mn⟩
  refine weird.2 ⟨np,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change ∑ d ∈ s, d = t/12*12+6 at he
  unfold t at he
  omega

private lemma no_gap (cy : First Y X) (cx : First X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) (yl : Y < 67) (xs : X < 81) (lt : B < 7168) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M Y X W T B)) (qm : ¬q ∣ (M Y X W T B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 43 ≤ p) (bound : (M Y X W T B)*R < 10^21) (weird : ((M Y X W T B)*R).Weird)
    (modulus : Odd ((M Y X W T B)*R) ∧ 12 ∣ ArithmeticFunction.sigma 1 ((M Y X W T B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M Y X W T B)*R) ≤ 2*((M Y X W T B)*R)+R*(24000*X*W*T*B)) : False := by
  have lb : 2*((M Y X W T B)*R)+124 ≤ ArithmeticFunction.sigma 1 ((M Y X W T B)*R) := by
    by_contra! h
    exact small _ modulus.1 (by unfold M; simp only [mul_assoc]; exact dvd_mul_right _ _) modulus.2 weird h
  have yp := cy.2.1
  have xp := cx.2.1
  have wp := cw.2.1
  have tp := ch.2
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 9952289352 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1305 yp) xp) wp) tp) hb.2.1)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have wide := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24000 xp) wp) tp) hb.2.1
  have widep := Nat.mul_le_mul pl wide
  have d1 : ∀ d, Div (M Y X W T B) d → ¬ Div (M Y X W T B) (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial cy cx cw ch hb yl xs lt) (by omega) (initial cy cx cw ch hb yl xs lt) hp.pos (by omega) d1
  have d2 : ∀ d, Div (M Y X W T B) d → ¬(Div (M Y X W T B) (R*d) ∨ ∃ a, Div (M Y X W T B) a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy (initial cy cx cw ch hb yl xs lt) (by omega) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M Y X W T B)*R).divisors, d) - 2*((M Y X W T B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M Y X W T B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Div (M Y X W T B) a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M Y X W T B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M Y X W T B)*R)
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

private def A (Y X W T B u e f g v h : ℕ) :=
  3^2 * 5^1 * 29^(u+1)*Y^(e+1) * X^(f+1) * W^(g+1) * T^(v+1) * B^(h+1)

private def S (Y X W T B u e f g v h : ℕ) :=
  ps 3 2 * ps 5 1 * ps 29 (u+1) * ps Y (e+1) * ps X (f+1) * ps W (g+1) * ps T (v+1) * ps B (h+1)

private lemma factored (Y X W T B u e f g v h : ℕ) :
    A Y X W T B u e f g v h = M Y X W T B * (29^u * Y^e * X^f * W^g * T^v * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 1000000 in
private lemma sigA (cy : First Y X) (cx : First X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) (u e f g v h : ℕ) :
    sigma 1 (A Y X W T B u e f g v h) = S Y X W T B u e f g v h := by
  have yl0 := cy.2.1
  have yx := cy.2.2
  have xl := cx.2.1
  have xw := cx.2.2
  have wl := cw.2.1
  have wt := cw.2.2
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^2*5^1*29^(u+1)*Y^(e+1)*X^(f+1)*W^(g+1)*T^(v+1)).Coprime B := by
    have tp := ch.2
    have tb := hb.2
    have cop (x : ℕ) (hr : 0 < x) (le : x < B) : x.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have tc : (3^2*5^1*29^(u+1)*Y^(e+1)*X^(f+1)*W^(g+1)).Coprime T := by
    have tp := ch.2
    have step (r : ℕ) (hr : 0 < r) (le : r < T) : r.Coprime T :=
      (ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have wc : (3^2*5^1*29^(u+1)*Y^(e+1)*X^(f+1)).Coprime W := by
    have step (x : ℕ) (hr : 0 < x) (le : x < W) : x.Coprime W :=
      (cw.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have xc : (3^2*5^1*29^(u+1)*Y^(e+1)).Coprime X := by
    have step (x : ℕ) (hr : 0 < x) (le : x < X) : x.Coprime X :=
      (cx.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have yc : (3^2*5^1*29^(u+1)).Coprime Y := by
    have yb := cy.2.1
    have step (x : ℕ) (hr : 0 < x) (le : x < Y) : x.Coprime Y :=
      (cy.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  rw [rule _ _ _ cop hb.1,rule _ _ _ tc ch.1,rule _ _ _ wc cw.1,rule _ _ _ xc cx.1,rule _ _ _ yc cy.1,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel

private lemma tail_coprime (cy : First Y X) (cx : First X W) (cw : First W T) (tp : 0 < T) (hB : Valid T B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (u e f g v i : ℕ) : p.Coprime (A Y X W T B u e f g v i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
  have yl0 := cy.2.1
  have yx := cy.2.2
  have xl := cx.2.1
  have xw := cx.2.2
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

private lemma upper {a p q i j : ℕ} (pl : 43 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/8 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 36) (show 37 ≤ p by omega) i) (ps_bound (k := 36) (p := q) (by omega) j))
  have h' : (36*36)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*37*37)*(a*(p^i*q^j)) := by linarith only [h]
  omega

set_option maxHeartbeats 3200000 in
private lemma finish (cy : First Y X) (cx : First X W) (cw : First W T) (ch : Choice T) (hb : Valid T B) {u e f g v h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A Y X W T B u e f g v h * (p^i*q^j) < 10^21)
    (weird : (A Y X W T B u e f g v h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A Y X W T B u e f g v h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have yp0 := cy.2.1
  have xp0 := cx.2.1
  have wp0 := cw.2.1
  have tp := ch.2
  have tpos : 0 < T := by omega
  have bp : 0 < B := hb.1.pos
  let a := A Y X W T B u e f g v h
  let w := 29^u * Y^e * X^f * W^g * T^v * B^h
  let z := p^i*q^j
  have af : a = M Y X W T B*w := factored Y X W T B u e f g v h
  have cp : p.Coprime a := tail_coprime cy cx cw tpos hb hp (by omega) u e f g v h
  have cq : q.Coprime a := tail_coprime cy cx cw tpos hb hq (by omega) u e f g v h
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S Y X W T B u e f g v h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA cy cx cw ch hb]
  have ab : 2*(a*z) < S Y X W T B u e f g v h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have wp : 0 < w := by unfold w; positivity
  have pl : 43 ≤ p := by have := hb.2; omega
  have yx := cy.2.2
  have xw := cx.2.2
  have wt := cw.2.2
  have tb := hb.2.2
  have bounded (r t : ℕ) (rp : 0 < r) (tp : 0 < t) (ry : r+1 ≤ Y) (tx : t+1 ≤ X) :
      2*(45*28*r*t^6) < 78*29*(r+1)*(t+1)^6 := by
    have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (ps_bound (p := 29) (k := 28) le_rfl (u+1))
        (ps_bound ry (e+1))) (ps_bound tx (f+1))) (ps_bound (p := W) (k := t) (by omega) (g+1)))
        (ps_bound (p := T) (k := t) (by omega) (v+1))) (ps_bound (p := B) (k := t) (by omega) (h+1)))
        (Nat.mul_le_mul (ps_bound (p := p) (k := t) (by omega) i)
          (ps_bound (p := q) (k := t) (by omega) j))
    have pos : 0 < a*z := by unfold a z A; have := hp.pos; have := hq.pos; positivity
    apply lt_of_mul_lt_mul_right _ pos.le
    have scaled := Nat.mul_lt_mul_of_pos_left ab (show 0 < 45*28*r*t^6 by
      positivity)
    unfold S at scaled
    unfold a A z at scaled ⊢
    rw [show ps 3 2 = 13 by decide,show ps 5 1 = 6 by decide] at scaled
    linarith only [scaled,ratio]
  have yl : Y < 67 := by
    by_contra! h
    have := bounded 66 66 (by omega) (by omega) (by omega) (by omega)
    norm_num at this
  have xs : X < 81 := by
    by_contra! h
    have := bounded 42 80 (by omega) (by omega) (by omega) (by omega)
    norm_num at this
  have baseM : 1305*43*43*43*43*B ≤ M Y X W T B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1305 yp0) xp0) wp0) tp)
  have lower := (Nat.mul_le_mul (baseM.trans (show M Y X W T B ≤ a by
    rw [af]; exact Nat.le_mul_of_pos_right _ wp)) (Nat.mul_le_mul (Nat.le_self_pow pi.ne' p)
      (Nat.le_self_pow qj.ne' q))).trans_lt bound
  have lt : B < 7168 := by
    by_contra! h
    have low := Nat.mul_le_mul (Nat.mul_le_mul_left (1305*43*43*43*43) h)
      (Nat.mul_le_mul (show 7168 ≤ p by omega) (show 7168 ≤ q by omega))
    exact (by decide : ¬1305*43*43*43*43*7168*(7168*7168) < 10^21) (low.trans_lt lower)
  have simple : e = 0 ∨ f = 0 ∨ g = 0 ∨ v = 0 ∨ h = 0 := by
    by_contra! big
    have mul (x d : ℕ) (xd : 43 ≤ x) (hd : d ≠ 0) : 43 ≤ x^d := xd.trans (Nat.le_self_pow hd x)
    have nw : 43*43*43*43*43 ≤ w := by
      unfold w
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        ((mul Y e yp0 big.1).trans (Nat.le_mul_of_pos_left _ (by positivity)))
        (mul X f xp0 big.2.1)) (mul W g wp0 big.2.2.1)) (mul T v tp big.2.2.2.1))
        (mul B h hb.2.1 big.2.2.2.2)
    have low := Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.mul_le_mul_left (1305*43*43*43*43) hb.2.1).trans baseM) nw)
      (Nat.mul_le_mul (pl.trans (Nat.le_self_pow pi.ne' p))
        ((pl.trans pq.le).trans (Nat.le_self_pow qj.ne' q)))
    rw [←af] at low
    exact (by decide : ¬1305*43*43*43*43*43*(43*43*43*43*43)*(43*43) < 10^21) (low.trans_lt bound)
  have odd : Odd (a*z) := by
    have odd_prime (x : ℕ) (hx : x.Prime) (lx : 43 ≤ x) := hx.odd_of_ne_two (by omega)
    have oy := odd_prime _ cy.1 yp0
    have ox := odd_prime _ cx.1 xp0
    have ow := odd_prime _ cw.1 wp0
    have ot := odd_prime _ ch.1 tp
    have ob := odd_prime _ hb.1 hb.2.1
    have op := odd_prime _ hp pl
    have oq := odd_prime _ hq (pl.trans pq.le)
    unfold a A z
    repeat' first | apply Odd.mul | apply Odd.pow | assumption | decide
  have dv12 : 12 ∣ sigma 1 (a*z) := by
    rw [sig]
    apply dvd_mul_of_dvd_left
    unfold S
    have even (x : ℕ) (hx : x.Prime) (lx : 43 ≤ x) : 2 ∣ ps x (0+1) := by
      obtain ⟨k,hk⟩ := hx.odd_of_ne_two (by omega)
      change 2 ∣ 1+x^1
      rw [pow_one]; omega
    rw [show 12 = 6*2 by decide, mul_assoc (ps 3 2 * ps 5 1), mul_assoc (ps 3 2 * ps 5 1),
      mul_assoc (ps 3 2 * ps 5 1),mul_assoc (ps 3 2 * ps 5 1),mul_assoc (ps 3 2 * ps 5 1)]
    apply Nat.mul_dvd_mul (by decide : 6 ∣ ps 3 2 * ps 5 1)
    rcases simple with rfl | rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even _ cy.1 yp0) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even _ cx.1 xp0) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even _ cw.1 wp0) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even _ ch.1 tp) _) _
    · exact dvd_mul_of_dvd_right (even _ hb.1 hb.2.1) _
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/8 :=
    upper pl pq defA cp cq hp hq
  have fac : A Y X W T B u e f g v h * (p^i*q^j) = M Y X W T B*(w*z) := by rw [show A Y X W T B u e f g v h = M Y X W T B*w from af, mul_assoc]
  have low : Odd (A Y X W T B u e f g v h * (p^i*q^j)) ∧
      12 ∣ sigma 1 (A Y X W T B u e f g v h * (p^i*q^j)) := ⟨odd,dv12⟩
  change sigma 1 (A Y X W T B u e f g v h * (p^i*q^j)) ≤
    2*(A Y X W T B u e f g v h * (p^i*q^j)) + (A Y X W T B u e f g v h * (p^i*q^j))/8 at high
  rw [fac] at bound weird low high
  have dv : M Y X W T B ∣ a := by rw [af]; exact dvd_mul_right (M Y X W T B) w
  refine no_gap cy cx cw ch hb yl xs lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have boundM : M Y X W T B ≤ 8 * (24000*X*W*T*B) := by
      unfold M
      rw [←mul_assoc 8,←mul_assoc 8,←mul_assoc 8,←mul_assoc 8]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
    have comp := Nat.mul_le_mul_right (w*z) boundM
    rw [mul_assoc 8,mul_comm (24000*X*W*T*B)] at comp
    omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma flexible {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : m ≤ b := hx.2.2.1
  exact ⟨b-m,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma tail :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,2,true),(5,1,true),(29,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 43) ∧ ys.length = 7 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨Y,d⟩,ys⟩ := ys
  · contradiction
  obtain _ | ⟨⟨X,o⟩,ys⟩ := ys
  · simp at hsize
  obtain _ | ⟨⟨W,l⟩,ys⟩ := ys
  · simp at hsize
  obtain _ | ⟨⟨T,t⟩,ys⟩ := ys
  · simp at hsize
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨ylo,_,hY,_,ym,xlo,_,hX,_,xm,wlo,_,hW,_,wm,tlo,_,hT,_,tm,lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨⟨a,c⟩,xs,fit,h1,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  have ha : 3 = a := fit.2.1
  have hc : 2 = c := fit.2.2.2 rfl
  subst a c
  obtain ⟨⟨b,d0⟩,xs,fit5,h2,rfl⟩ := List.forall₂_cons_left_iff.mp h1
  have h5 : 5 = b := fit5.2.1
  have hd : 1 = d0 := fit5.2.2.2 rfl
  subst b d0
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  rw [List.forall₂_nil_left_iff.mp h3]
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ym.ne'
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero xm.ne'
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero wm.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tm.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change 43 ≤ Y at ylo
  change Y+2 ≤ X at xlo
  have yl : 43 ≤ Y := ylo
  have cy : First Y X := ⟨hY,yl,by omega⟩
  change X+2 ≤ W at wlo
  change W+2 ≤ T at tlo
  change T+2 ≤ B at lb
  have cx : First X W := ⟨hX,by omega,by omega⟩
  have cw : First W T := ⟨hW,by omega,by omega⟩
  have ch : Choice T := ⟨hT,by omega⟩
  have hb : Valid T B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish cy cx cw ch hb (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret


end VaryThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact VaryThree.tail
