import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.R1
-- Credit: @para1lel
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (7, 1, true), (19, 1, false), (29, 1, false), (31, 1, false), (47, 1, false), (53, 1, false)] 55 3 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (31, 1, false), (43, 1, false)] 49 4 (10 ^ 21)

-- Bound the least two free primes by the geometric-series estimate.
-- Lift proper-divisor intervals from the common first five primes.
-- Small excesses are excluded using the last two prime powers modulo 2 or 3.
namespace SquareThree
open Finset

private abbrev Pick (X T : ℕ) := X = 43 ∨ (X = 47 ∧ T = 53)
private lemma pick_prop {X T : ℕ} (hx : Pick X T) : X.Prime ∧ 43 ≤ X ∧ X ≤ 47 := by
  rcases hx with rfl|⟨rfl,_⟩ <;> decide
private abbrev Valid (T B : ℕ) := Nat.Prime B ∧ 53 ≤ B ∧ T < B
private abbrev Choice (T : ℕ) := Nat.Prime T ∧ 53 ≤ T
private abbrev M (X T B : ℕ) := 1076103 * X * T * B
variable {X T B : ℕ}

private abbrev Base (a : ℕ) := a ∣ 1076103 ∧ a < 1076103

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (700000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ 1076103 ∧ x < 1076103 ∧ x + 18 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 700000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 700000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1, 3, 7, 9, 19, 21, 29}

private lemma base_interval : Covers (Base) 700000 := by
  have box : ∀ i : Fin 52, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 19 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ 1076103 ∧ d < 1076103 ∧ d ≤ 29 := by decide
  let l := [31,63,133,261,399,899,1827,2697,6293,12369,18879,37107,56637,119567,153729,358701]
  apply extend_sound l 29 70 _ (by decide +kernel)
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

private lemma initial (hx : Pick X T) (ch : Choice T) (hb : Valid T B) (lt : B < 447) :
    Covers (Div (M X T B)) (700000*X*T*B) := by
  obtain ⟨xp,xlo,xhi⟩ := pick_prop hx
  have bp := hb.2
  have tp := ch.2
  have nx : X.Coprime 1076103 := by
    rcases hx with rfl|⟨rfl,_⟩ <;> decide
  have pre : Covers (Div (1076103*X)) (700000*X) :=
    prime_copy (m := 1076103) base_interval xp.pos
      (xp.coprime_iff_not_dvd.mp nx) (by omega) (by rw [mul_comm X]; omega)
  have nt : T.Coprime (1076103*X) := by
    have cop (r : ℕ) (hr : 0 < r) (le : r < T) : T.Coprime r :=
      ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    rw [show 1076103 = 3*3*7*19*29*31 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have small : Covers (Div (1076103*X*T)) (700000*X*T) :=
    prime_copy pre ch.1.pos
      (ch.1.coprime_iff_not_dvd.mp nt) (by omega) (by rw [mul_comm T]; omega)
  have cop (r : ℕ) (hr : 0 < r) (le : r < B) : B.Coprime r :=
    hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
  have no : B.Coprime (1076103*X*T) := by
    rw [show 1076103 = 3*3*7*19*29*31 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have wide := Nat.mul_le_mul (Nat.mul_le_mul_left 700000 xlo) tp
  exact prime_copy small hb.1.pos (hb.1.coprime_iff_not_dvd.mp no) (by omega)
    (by rw [mul_comm B]; omega)

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap (hx : Pick X T) (ch : Choice T) (hb : Valid T B) (lt : B < 447) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M X T B)) (qm : ¬q ∣ (M X T B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 53 ≤ p) (bound : (M X T B)*R < 10^21) (weird : ((M X T B)*R).Weird)
    (lb : 2*((M X T B)*R)+19 ≤ ArithmeticFunction.sigma 1 ((M X T B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M X T B)*R) ≤ 2*((M X T B)*R)+R*(700000*X*T*B)) : False := by
  obtain ⟨xp,xlo,xhi⟩ := pick_prop hx
  have tp := ch.2
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 7700000000 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1076103 xlo) tp) hb.2.1)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have wide := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 700000 xlo) tp) hb.2.1
  have widep := Nat.mul_le_mul pl wide
  have d1 : ∀ d, Div (M X T B) d → ¬ Div (M X T B) (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial hx ch hb lt) (by omega) (initial hx ch hb lt) hp.pos (by omega) d1
  have d2 : ∀ d, Div (M X T B) d → ¬(Div (M X T B) (R*d) ∨ ∃ a, Div (M X T B) a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy (initial hx ch hb lt) (by omega) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M X T B)*R).divisors, d) - 2*((M X T B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M X T B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Div (M X T B) a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M X T B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M X T B)*R)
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

private def A (X T B r u e f g v h : ℕ) :=
  3^2 * 7^(r+1) * 19^(u+1)*29^(e+1) * 31^(f+1) * X^(g+1) * T^(v+1) * B^(h+1)

private def S (X T B r u e f g v h : ℕ) :=
  13 * ps 7 (r+1) * ps 19 (u+1) * ps 29 (e+1) * ps 31 (f+1) * ps X (g+1) * ps T (v+1) * ps B (h+1)

private lemma factored (X T B r u e f g v h : ℕ) :
    A X T B r u e f g v h = M X T B * (7^r * 19^u * 29^e * 31^f * X^g * T^v * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 1000000 in
private lemma sigA (hx : Pick X T) (ch : Choice T) (hb : Valid T B) (r u e f g v h : ℕ) :
    sigma 1 (A X T B r u e f g v h) = S X T B r u e f g v h := by
  obtain ⟨xp,xlo,xhi⟩ := pick_prop hx
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^2*7^(r+1)*19^(u+1)*29^(e+1)*31^(f+1)*X^(g+1)*T^(v+1)).Coprime B := by
    have tp := ch.2
    have tb := hb.2
    have cop (x : ℕ) (hr : 0 < x) (le : x < B) : x.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have tc : (3^2*7^(r+1)*19^(u+1)*29^(e+1)*31^(f+1)*X^(g+1)).Coprime T := by
    have tp := ch.2
    have step (r : ℕ) (hr : 0 < r) (le : r < T) : r.Coprime T :=
      (ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  have xc : (3^2*7^(r+1)*19^(u+1)*29^(e+1)*31^(f+1)).Coprime X := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    rcases hx with rfl|⟨rfl,_⟩ <;> decide
  rw [rule _ _ _ cop hb.1,rule _ _ _ tc ch.1,rule _ _ _ xc xp,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma tail_coprime (hx : Pick X T) (tp : 0 < T) (hB : Valid T B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (r u e f g v i : ℕ) : p.Coprime (A X T B r u e f g v i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
  have := hB.2
  have := (pick_prop hx).2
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
-- progression containing the product Z of the two largest prime powers.
private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

-- For each permitted pair of exponents a modulus at most three
-- already separates the product and its proposed divisor sum.
private def excluded (Z Y : ℕ) : Prop :=
  ∀ a : Fin 4, ∀ b : Fin (4-a.val), ∃ m : Fin 4, 0 < m.val ∧ ∀ x y : Fin m.val,
    ¬(x.val^(a.val+1)*y.val^(b.val+1) ≡ Z [MOD m.val] ∧
      ps x.val (a.val+1)*ps y.val (b.val+1) ≡ Y [MOD m.val])

private instance (Z Y : ℕ) : Decidable (excluded Z Y) := by
  unfold excluded
  infer_instance

private lemma ps_mod {x y m : ℕ} (e : ℕ) (h : x ≡ y [MOD m]) :
    ps x e ≡ ps y e [MOD m] := by
  induction e with
  | zero => exact Nat.ModEq.refl _
  | succ n ih => exact ih.add (h.pow _)

private lemma ill_shaped {p q e f : ℕ} (pl : 53 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : p^e*q^f ≤ 7700000000)
    (bad : excluded (p^e*q^f) (ps p e*ps q f)) : False := by
  have ht : e+f < 6 := by
    by_contra! he
    have h := (Nat.pow_le_pow_right (by decide : 0 < 53) he).trans
      (show 53^(e+f) ≤ p^e*q^f by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left pl e) (Nat.pow_le_pow_left (pl.trans pq.le) f))
    omega
  obtain ⟨m,mp,bad⟩ := bad ⟨e-1,by omega⟩ ⟨f-1,by dsimp;omega⟩
  have block := bad ⟨p % m.val, Nat.mod_lt p mp⟩ ⟨q % m.val, Nat.mod_lt q mp⟩
  dsimp only at block
  rw [Nat.sub_add_cancel pe, Nat.sub_add_cancel qf] at block
  have xp := Nat.mod_modEq p m.val
  have xq := Nat.mod_modEq q m.val
  exact block ⟨(xp.pow e).mul (xq.pow f), (ps_mod e xp).mul (ps_mod f xq)⟩

private def checkPair (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  18 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (18/d),
       let a := k*(t.val+1)
       let bound := d*(10^21/U+a)
       bound < V*9 ∧ ∀ i : Fin 8, d*a < V*(i.val+1) → V*(i.val+1) ≤ bound →
         let Z := V*(i.val+1)/d-a
         let Y := (2*U*Z+d*(t.val+1))/V
         excluded Z Y)

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

-- Every extra power costs a factor at least 19. The size restriction
-- leaves at most five of them in the prefix.
private abbrev wheel : ℕ := 3*5*7*11*13*17*19*23*29
private def budget (n : ℕ) :=
  if 10^21 ≤ n then 0 else if 10^21 ≤ n*19 then 1 else if 10^21 ≤ n*19^2 then 2
  else if 10^21 ≤ n*19^3 then 3 else if 10^21 ≤ n*19^4 then 4
  else if 10^21 ≤ n*19^5 then 5 else 6

private lemma budget_sound {n k : ℕ} (lt : k < 6) (size : n*19^k < 10^21) : k < budget n := by
  unfold budget
  split_ifs <;> interval_cases k <;> norm_num at size ⊢ <;> omega

private def Fits (t b : ℕ) : Prop :=
  68584320 * (t-1) * (b-1)^3 < 66837953 * t * b^3

private instance (t b : ℕ) : Decidable (Fits t b) := by
  unfold Fits
  infer_instance

private def casesAt (X T b : ℕ) : Prop := T < b → b.Coprime wheel → Fits T b →
  ∀ v : Fin 4, ∀ h : Fin (4-v.val),
    let m := M X T b*T^v.val*b^h.val*(b*b)
    m < 10^21 → ∀ r : Fin 8,
    (r.val = 0 → 80015040 * (T-1) * (b-1)^3 < 76386232 * T * b^3) →
    let n := m*7^r.val
    ∀ u : Fin (budget n), ∀ e : Fin (budget n-u.val), ∀ f : Fin (budget n-u.val-e.val),
      ∀ g : Fin (budget n-u.val-e.val-f.val),
        let U := A X T b r.val u.val e.val f.val g.val v.val h.val
        let V := S X T b r.val u.val e.val f.val g.val v.val h.val
        U*(b*b) < 10^21 → 2*U*(b-1)^2 < V*b^2 → checkPair U V

private instance (X T b : ℕ) : Decidable (casesAt X T b) := by
  unfold casesAt
  infer_instance

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
private lemma checked43 : ∀ i : Fin 52, (53+2*i.val).Coprime wheel →
    ∀ j : Fin 197, casesAt 43 (53+2*i.val) (53+2*j.val) := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma checked47 : ∀ j : Fin 197, casesAt 47 53 (53+2*j.val) := by decide +kernel

private lemma cert_sound {p q e f U V : ℕ} (pl : 53 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (pos : 0 < U) (vp : 0 < V)
    (bound : U*(p^e*q^f) < 10^21) (small : p^e*q^f ≤ 7700000000)
    (good : checkPair U V) (lo : 2*(U*(p^e*q^f)) < V*(ps p e * ps q f)) :
    2*(U*(p^e*q^f))+19 ≤ V*(ps p e * ps q f) := by
  by_contra! hi
  let Z := p^e*q^f
  let Y := ps p e*ps q f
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
  have lim : d*(10^21/U+a) < V*9 := check.1
  obtain ⟨s,hs⟩ := residue k ok.1 he
  change d*(Z+a) = V*s at hs
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have zp : 0 < Z := by
    have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    unfold Z; positivity
  have lower : d*a < V*s := hs ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left zp) dp
  have upper : V*s ≤ d*(10^21/U+a) := hs ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
  have lt : s < 9 := by
    by_contra! too
    have := Nat.mul_le_mul_left V too
    omega
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at lower; omega)
  have hab := check.2 ⟨s-1,by omega⟩
  dsimp only at hab
  rw [Nat.sub_add_cancel sp] at hab
  have bad := hab lower upper
  have hz : V*s/d-a = Z := by rw [←hs,Nat.mul_div_cancel_left _ dp,Nat.add_sub_cancel]
  have hy : (2*U*Z+d*t)/V = Y := by rw [mul_assoc 2, ←he, Nat.mul_div_cancel_left _ vp]
  change excluded (V*s/d-a) ((2*U*(V*s/d-a)+d*t)/V) at bad
  rw [hz,hy] at bad
  exact ill_shaped pl pq pe qf small bad

private lemma limits (hx : Pick X T) (ch : Choice T) (hb : Valid T B) {p q r u e f g v h i j : ℕ}
    (lp : B+2 ≤ p) (pq : p < q)
    (ab : 2*(A X T B r u e f g v h * (p^i*q^j)) < S X T B r u e f g v h * (ps p i * ps q j)) :
    T < 157 ∧ B < 447 ∧ Fits T B ∧
      (r = 0 → 80015040 * (T-1) * (B-1)^3 < 76386232 * T * B^3) := by
  have tp := ch.2
  have bp := hb.2
  have needed (x y : ℕ) (xp : 1 < x) (yp : 1 < y) (tx : x ≤ T) (byl : y ≤ B) : Fits x y := by
    have step (r z k : ℕ) (h : 0 < z) (hr : z ≤ r) : (z-1)*ps r k ≤ z*r^k := by
      have w := ps_bound (k := z-1) (p := r) (by omega) k
      rwa [Nat.sub_add_cancel h] at w
    have h7 := ps_bound (p := 7) (k := 6) le_rfl (r+1)
    have h19 := ps_bound (p := 19) (k := 18) le_rfl (u+1)
    have h29 := ps_bound (p := 29) (k := 28) le_rfl (e+1)
    have h31 := ps_bound (p := 31) (k := 30) le_rfl (f+1)
    have h43 := ps_bound (p := X) (k := 42) (pick_prop hx).2.1 (g+1)
    have rest := Nat.mul_le_mul (step T x (v+1) (by omega) tx)
      (Nat.mul_le_mul (step B y (h+1) (by omega) byl)
        (Nat.mul_le_mul (step p y i (by omega) (by omega)) (step q y j (by omega) (by omega))))
    have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h7 h19) h29) h31) h43) rest
    unfold Fits
    by_contra! bad
    have lo := Nat.mul_le_mul_right
      (7^(r+1)*19^(u+1)*29^(e+1)*31^(f+1)*X^(g+1)*T^(v+1)*B^(h+1)*(p^i*q^j)) bad
    unfold A S at ab
    have wt : 0 < (x-1)*(y-1)^3 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hi := Nat.mul_lt_mul_of_pos_right ab wt
    linarith only [ratio,lo,hi]
  have simple (hr : r = 0) : 80015040 * (T-1) * (B-1)^3 < 76386232 * T * B^3 := by
    subst r
    have h19 := ps_bound (p := 19) (k := 18) le_rfl (u+1)
    have h29 := ps_bound (p := 29) (k := 28) le_rfl (e+1)
    have h31 := ps_bound (p := 31) (k := 30) le_rfl (f+1)
    have h43 := ps_bound (p := X) (k := 42) (pick_prop hx).2.1 (g+1)
    have step (s y k : ℕ) (h : 0 < y) (hr : y ≤ s) : (y-1)*ps s k ≤ y*s^k := by
      have w := ps_bound (k := y-1) (p := s) (by omega) k
      rwa [Nat.sub_add_cancel h] at w
    have rest := Nat.mul_le_mul (step T T (v+1) (by omega) le_rfl)
      (Nat.mul_le_mul (step B B (h+1) (by omega) le_rfl)
        (Nat.mul_le_mul (step p B i (by omega) (by omega)) (step q B j (by omega) (by omega))))
    have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h19 h29) h31) h43) rest
    by_contra! bad
    have lo := Nat.mul_le_mul_right
      (19^(u+1)*29^(e+1)*31^(f+1)*X^(g+1)*T^(v+1)*B^(h+1)*(p^i*q^j)) bad
    unfold A S at ab
    rw [show ps 7 (0+1) = 8 by decide, show 7^(0+1) = 7 by decide] at ab
    have wt : 0 < (T-1)*(B-1)^3 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hi := Nat.mul_lt_mul_of_pos_right ab wt
    linarith only [ratio,lo,hi]
  refine ⟨?_,?_,needed T B (by omega) (by omega) le_rfl le_rfl,simple⟩
  · by_contra! big
    exact (by decide : ¬Fits 157 157) (needed 157 157 (by decide) (by decide) big (by omega))
  · by_contra! big
    exact (by decide : ¬Fits 53 447) (needed 53 447 (by decide) (by decide) tp big)

private lemma upper {a p q i j : ℕ} (pl : 53 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/12 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 52) pl i) (ps_bound (k := 52) (p := q) (by omega) j))
  have h' : (52*52)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*53*53)*(a*(p^i*q^j)) := by linarith only [h]
  omega

set_option maxHeartbeats 1200000 in
private lemma selected (hx : Pick X T) (ch : Choice T) (hb : Valid T B) (small : T < 157) (lt : B < 447)
    (fits : Fits T B) {r u e f g v h : ℕ}
    (simple : r = 0 → 80015040 * (T-1) * (B-1)^3 < 76386232 * T * B^3)
    (size : A X T B r u e f g v h * (B*B) < 10^21)
    (dense : 2*(A X T B r u e f g v h)*(B-1)^2 < S X T B r u e f g v h * B^2) :
    checkPair (A X T B r u e f g v h) (S X T B r u e f g v h) := by
  obtain ⟨xp,xlo,xhi⟩ := pick_prop hx
  have b := hb.2.1
  have t := ch.2
  have cop (x : ℕ) (hp : Nat.Prime x) (low : 53 ≤ x) : x.Coprime wheel := by
    have step (r : ℕ) (hr : 0 < r) (le : r ≤ 29) : x.Coprime r :=
      hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    unfold wheel
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact step _ (by decide) (by decide)
  obtain ⟨j,hj⟩ := ch.1.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hb.1.odd_of_ne_two (by omega)
  have row : casesAt X T B := by
    have idx : k - 26 < 197 := by omega
    have be : 53+2*(k-26) = B := by omega
    rw [←be]
    rcases hx with rfl|⟨rfl,rfl⟩
    · have cert := checked43 ⟨j-26,by omega⟩
      change (53+2*(j-26)).Coprime wheel → ∀ i : Fin 197, casesAt 43 (53+2*(j-26)) (53+2*i.val) at cert
      rw [show 53+2*(j-26) = T by omega] at cert
      exact cert (cop T ch.1 t) ⟨k-26,idx⟩
    · exact checked47 ⟨k-26,idx⟩
  let n := M X T B*T^v*B^h*(B*B)
  have mass : n*7^r*(19^u*29^e*31^f*X^g) < 10^21 := by
    rw [factored] at size
    unfold n
    convert size using 1
    ring
  have nbase : 1076103*43*53*53 ≤ M X T B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1076103 xlo) t) b
  have nb : 1076103*43*53*53*(53*53) ≤ n := by
    have grow := Nat.le_mul_of_pos_right (M X T B) (by positivity : 0 < T^v)
    have grow' := Nat.le_mul_of_pos_right (M X T B*T^v) (by positivity : 0 < B^h)
    exact Nat.mul_le_mul (nbase.trans (grow.trans grow')) (Nat.mul_le_mul b b)
  have sb := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 19^u*29^e*31^f*X^g)).trans_lt mass
  have sm := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7^r)).trans_lt sb
  have rs : r < 8 := by
    by_contra! high
    have := (Nat.mul_le_mul nb (Nat.pow_le_pow_right (by decide : 0 < 7) high)).trans_lt sb
    omega
  have vt : v+h < 4 := by
    by_contra! high
    have vh : 53^4 ≤ T^v * B^h := by
      apply (Nat.pow_le_pow_right (by decide : 0 < 53) high).trans
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left t _) (Nat.pow_le_pow_left b _)
    unfold n at sm
    rw [mul_assoc (M X T B)] at sm
    have := (Nat.mul_le_mul (Nat.mul_le_mul nbase vh) (Nat.mul_le_mul b b)).trans_lt sm
    omega
  have lim : u+e+f+g < budget (n*7^r) := by
    have wb : 19^(u+e+f+g) ≤ 19^u*29^e*31^f*X^g := by
      rw [pow_add,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _))
          (Nat.pow_le_pow_left (by omega) _)
    have low := (Nat.mul_le_mul_left _ wb).trans_lt mass
    apply budget_sound _ low
    by_contra! many
    have := (Nat.mul_le_mul (nb.trans (Nat.le_mul_of_pos_right n (by positivity : 0 < 7^r)))
      (Nat.pow_le_pow_right (by decide : 0 < 19) many)).trans_lt low
    omega
  exact row hb.2.2 (cop B hb.1 b) fits ⟨v,by omega⟩ ⟨h,by dsimp;omega⟩ sm ⟨r,rs⟩ simple
    ⟨u,by dsimp [n] at lim ⊢;omega⟩ ⟨e,by dsimp [n] at lim ⊢;omega⟩ ⟨f,by dsimp [n] at lim ⊢;omega⟩
    ⟨g,by dsimp [n] at lim ⊢;omega⟩ size dense

set_option maxHeartbeats 1100000 in
private lemma finish (hx : Pick X T) (ch : Choice T) (hb : Valid T B) {r u e f g v h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A X T B r u e f g v h * (p^i*q^j) < 10^21)
    (weird : (A X T B r u e f g v h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A X T B r u e f g v h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  obtain ⟨xp,xlo,xhi⟩ := pick_prop hx
  have tp := ch.2
  have tpos : 0 < T := by omega
  have bp : 0 < B := hb.1.pos
  let a := A X T B r u e f g v h
  let w := 7^r * 19^u * 29^e * 31^f * X^g * T^v * B^h
  let z := p^i*q^j
  have af : a = M X T B*w := factored X T B r u e f g v h
  have cp : p.Coprime a := tail_coprime hx tpos hb hp (by omega) _ _ _ _ _ _ _
  have cq : q.Coprime a := tail_coprime hx tpos hb hq (by omega) _ _ _ _ _ _ _
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S X T B r u e f g v h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA hx ch hb]
  have ab : 2*(a*z) < S X T B r u e f g v h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  obtain ⟨small,lt,fits,simple⟩ := limits hx ch hb lp pq ab
  have wp : 0 < w := by unfold w; positivity
  have pl : 53 ≤ p := by have := hb.2; omega
  have sm : p^i*q^j ≤ 7700000000 := by
    have h := Nat.mul_le_mul_right (p^i*q^j)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1076103 xlo) tp) hb.2.1).trans (Nat.le_mul_of_pos_right (M X T B) wp))
    have := h.trans_lt (show M X T B*w*(p^i*q^j) < 10^21 by rw [←af]; exact bound)
    omega
  have size : A X T B r u e f g v h * (B*B) < 10^21 := by
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((show B ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show B ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound
  have low : 2*(a*z)+19 ≤ sigma 1 (a*z) := by
    rw [sig]
    have sp : 0 < S X T B r u e f g v h := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at ab; omega)
    have dense : 2*(A X T B r u e f g v h)*(B-1)^2 < S X T B r u e f g v h * B^2 := by
      have bt := hb.2.1
      have hp' := ps_bound (p := p) (k := B-1) (by omega) i
      have hq' := ps_bound (p := q) (k := B-1) (by omega) j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ B)] at hp' hq'
      by_contra! bad
      have left := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega : 0 < B-1) 2)
      have right := Nat.mul_le_mul_left (S X T B r u e f g v h) (Nat.mul_le_mul hp' hq')
      have bound' := Nat.mul_le_mul_right (p^i*q^j) bad
      unfold a z at left
      linarith only [left,right,bound']
    exact cert_sound pl pq pi qj (by unfold a A; positivity) sp bound sm
      (selected hx ch hb small lt fits simple size dense) ab
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/12 :=
    upper pl pq defA cp cq hp hq
  have fac : A X T B r u e f g v h * (p^i*q^j) = M X T B*(w*z) := by rw [show A X T B r u e f g v h = M X T B*w from af, mul_assoc]
  change 2*(A X T B r u e f g v h * (p^i*q^j))+19 ≤ sigma 1 (A X T B r u e f g v h * (p^i*q^j)) at low
  change sigma 1 (A X T B r u e f g v h * (p^i*q^j)) ≤
    2*(A X T B r u e f g v h * (p^i*q^j)) + (A X T B r u e f g v h * (p^i*q^j))/12 at high
  rw [fac] at bound weird low high
  have dv : M X T B ∣ a := by rw [af]; exact dvd_mul_right (M X T B) w
  refine no_gap hx ch hb lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have boundM : M X T B ≤ 12 * (700000*X*T*B) := by
      unfold M
      linarith only [Nat.zero_le (X*T*B)]
    have comp := Nat.mul_le_mul_right (w*z) boundM
    rw [mul_assoc 12,mul_comm (700000*X*T*B)] at comp
    omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show m = b from hx.2.2.2 rfl]⟩

private lemma flexible {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 1 ≤ b := hx.2.2.1
  exact ⟨b-1,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma tail47 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,2,true),(7,1,true),(19,1,false),(29,1,false),
        (31,1,false),(47,1,false),(53,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 55) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  obtain ⟨g,_,h6,rfl⟩ := flexible h5
  obtain ⟨v,_,h7,rfl⟩ := flexible h6
  rw [List.forall₂_nil_left_iff.mp h7]
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change 55 ≤ B at lb
  have ch : Choice 53 := by decide
  have hb : Valid 53 B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish (X := 47) (Or.inr ⟨rfl,rfl⟩) ch hb (r := 0) (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

private lemma tail43 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,2,true),(7,1,false),(19,1,false),(29,1,false),
        (31,1,false),(43,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 49) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨T,t⟩,ys⟩ := ys
  · contradiction
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨tlo,_,hT,_,tm,lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨r,_,h2,rfl⟩ := flexible h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  obtain ⟨g,_,h6,rfl⟩ := flexible h5
  rw [List.forall₂_nil_left_iff.mp h6]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tm.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change 49 ≤ T at tlo
  have bound : 53 ≤ T := by
    by_contra! bad
    interval_cases T <;> norm_num at hT
  change T+2 ≤ B at lb
  have ch : Choice T := ⟨hT,bound⟩
  have hb : Valid T B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish (X := 43) (Or.inl rfl) ch hb (r := r) (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

end SquareThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  exact ⟨SquareThree.tail47, SquareThree.tail43⟩

