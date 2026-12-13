import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (53, 1, false)] 169 3 (10 ^ 21)

-- The proof works uniformly for every first remaining prime B ≥ 169.
-- Three scalings of the same divisor interval cover all excesses ≥ 31.
-- For the smaller ones, abundance bounds B and a modular test eliminates
-- all candidates without enumerating the two larger primes.
namespace Tail4353
open Finset

private abbrev Valid (B : ℕ) := Nat.Prime B ∧ 169 ≤ B
private abbrev M (B : ℕ) := 194204985 * B
variable {B : ℕ}

private abbrev Base (a : ℕ) := a ∣ 194204985 ∧ a < 194204985
private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (37000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ 194204985 ∧ x < 194204985 ∧ x + 30 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 37000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 37000000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1, 3, 5, 13, 15, 19, 23, 39, 43}

set_option maxHeartbeats 1000000 in
private lemma base_interval : Covers (Base) 37000000 := by
  have box : ∀ i : Fin 100, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ 194204985 ∧ d < 194204985 ∧ d ≤ 43 := by decide
  let l := [95, 195, 345, 689, 1311, 2451, 5035, 8385, 18285, 34185,
      69483, 129903, 262085, 444405, 903279, 1688739, 3407105, 4979615, 10221315, 14938845]
  apply extend_sound l 43 130 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 31, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 31 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 31 + r*31 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-31)/r) L
  have kl : 31 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-31 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-31)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-31) hr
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

private abbrev Good (B a : ℕ) := a ∣ M B ∧ a < M B

private lemma initial (hb : Valid B) (lt : B < 1001) : Covers (Good B) 6000000000 := by
  have bp := hb.2
  have dis : ∀ d, Base d → ¬Base (B*d) := by
    intro d _ h
    have dv := dvd_trans (dvd_mul_right _ _) h.1
    have no : B.Coprime 194204985 := by
      have cop (r : ℕ) (hr : 0 < r) (le : r ≤ 53) : B.Coprime r :=
        hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
      rw [show 194204985 = 3*5*13*19*23*43*53 by decide]
      simp only [Nat.coprime_mul_iff_right]
      repeat' first | constructor | exact cop _ (by decide) (by decide)
    exact hb.1.coprime_iff_not_dvd.mp no dv
  have full := add_copy base_interval (by decide) base_interval hb.1.pos (by omega) dis
  intro t ht hu
  obtain ⟨s,hs,he⟩ := full t ht (by omega)
  refine ⟨s,?_,he⟩
  intro d hd
  unfold Good M
  rcases hs d hd with h|⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left h.1 _,h.2.trans_le (Nat.le_mul_of_pos_right _ hb.1.pos)⟩
  · rw [mul_comm B]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl B),Nat.mul_lt_mul_of_pos_right ha.2 hb.1.pos⟩

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap (hb : Valid B) (lt : B < 1001) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M B)) (qm : ¬q ∣ (M B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 169 ≤ p) (bound : (M B)*R < 10^21) (weird : ((M B)*R).Weird)
    (lb : 2*((M B)*R)+31 ≤ ArithmeticFunction.sigma 1 ((M B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M B)*R) ≤ 2*((M B)*R)+R*6000000000) : False := by
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 30700000000 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul_left 194204985 hb.2)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have d1 : ∀ d, Good B d → ¬ Good B (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial hb lt) (by decide) (initial hb lt) hp.pos (by omega) d1
  have d2 : ∀ d, Good B d → ¬(Good B (R*d) ∨ ∃ a, Good B a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy (initial hb lt) (by decide) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M B)*R).divisors, d) - 2*((M B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Good B a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M B)*R)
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

private def A (B u r e f g h : ℕ) :=
  3^1 * 5^1 * 13^(u+1) * 19^(r+1) * 23^(e+1) * 43^(f+1) * 53^(g+1) * B^(h+1)

private def S (B u r e f g h : ℕ) :=
  4 * 6 * ps 13 (u+1) * ps 19 (r+1) * ps 23 (e+1) * ps 43 (f+1) * ps 53 (g+1) * ps B (h+1)

private lemma factored (B u r e f g h : ℕ) :
    A B u r e f g h = M B * (13^u*19^r * 23^e * 43^f * 53^g * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 500000 in
private lemma sigA (hb : Valid B) (u r e f g h : ℕ) : sigma 1 (A B u r e f g h) = S B u r e f g h := by
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^1*5^1*13^(u+1)*19^(r+1)*23^(e+1)*43^(f+1)*53^(g+1)).Coprime B := by
    have cop (x : ℕ) (hr : 0 < x) (le : x ≤ 53) : x.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _),pow_one]
    repeat' first | constructor | exact cop _ (by decide) (by decide)
  rw [rule _ _ _ cop hb.1,rule,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _), pow_one]; decide +kernel)

private lemma tail_coprime (hB : Valid B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (u r e f g i : ℕ) : p.Coprime (A B u r e f g i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _), pow_one]
  have := hB.2
  repeat' first | constructor | exact step _ (by omega) (by omega)

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- The prefix gcd d divides the excess. Check every positive
-- multiplier up to 30/d, including the cases where 19 repeats.
private lemma tiny {U V Z Y : ℕ} (pos : 0 < U)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+31) :
    ∃ t, 0 < t ∧ t ≤ 30 / (2*U).gcd V ∧ V*Y = 2*(U*Z)+(2*U).gcd V*t := by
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

-- If Z = x^e * y and Y = sigma(Z), the polynomial identity below
-- eliminates y. One modulus without a root excludes the pair (Z,Y).
private def blocked (Z Y e : ℕ) : Prop :=
  ∃ m : Fin 24, 0 < m.val ∧ ∀ i : Fin m.val,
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

private def excluded (Z Y : ℕ) :=
  blocked Z Y 1 ∧ blocked Z Y 2 ∧ blocked Z Y 3 ∧ Z.sqrt ^ 2 ≠ Z

private instance (Z Y : ℕ) : Decidable (excluded Z Y) := by
  unfold excluded
  infer_instance

private lemma ill_shaped {p q e f : ℕ} (pl : 169 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : p^e*q^f ≤ 30700000000)
    (bad : excluded (p^e*q^f) (ps p e*ps q f)) : False := by
  have ht : e+f < 5 := by
    by_contra! he
    have h := (Nat.pow_le_pow_right (by decide : 0 < 169) he).trans
      (show 169^(e+f) ≤ p^e*q^f by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left pl e) (Nat.pow_le_pow_left (pl.trans pq.le) f))
    omega
  rcases (show f=1 ∨ e=1 ∨ e=2 ∧ f=2 by omega) with rfl|rfl|⟨rfl,rfl⟩
  · rcases (show e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl
    · exact blocked_impossible p q 1 (by simpa only [pow_one] using bad.1)
    · exact blocked_impossible p q 2 (by simpa only [pow_one] using bad.2.1)
    · exact blocked_impossible p q 3 (by simpa only [pow_one] using bad.2.2.1)
  · rw [pow_one,mul_comm p,mul_comm (ps p 1)] at bad
    rcases (show f=1 ∨ f=2 ∨ f=3 by omega) with rfl|rfl|rfl
    · exact blocked_impossible q p 1 bad.1
    · exact blocked_impossible q p 2 bad.2.1
    · exact blocked_impossible q p 3 bad.2.2.1
  · apply bad.2.2.2
    rw [← mul_pow, sq (p*q), Nat.sqrt_eq, sq]

private def checkPair (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  30 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (30/d),
       let a := k*(t.val+1)
       let bound := d*(10^21/U+a)
       bound < V*14 ∧ ∀ i : Fin 13, d*a < V*(i.val+1) → V*(i.val+1) ≤ bound →
         let Z := V*(i.val+1)/d-a
         let Y := (2*U*Z+d*(t.val+1))/V
         excluded Z Y)

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

-- Screen composite bases with a wheel. Each fixed-base power contributes
-- a factor at least 13, and each extra copy of B contributes at least 169.
private abbrev wheel : ℕ := 3*5*7*11*13*17*19*23*29*31*37*41*43
private def casesAt (b : ℕ) : Prop := b.Coprime wheel →
  ∀ h : Fin 3, ∀ u : Fin (6-2*h.val), ∀ r : Fin (6-2*h.val-u.val),
    ∀ e : Fin (6-2*h.val-u.val-r.val), ∀ f : Fin (6-2*h.val-u.val-r.val-e.val),
    ∀ g : Fin (6-2*h.val-u.val-r.val-e.val-f.val),
      let U := A b u.val r.val e.val f.val g.val h.val
      let V := S b u.val r.val e.val f.val g.val h.val
      U*(b*b) < 10^21 → 2*U*(b-1)^2 < V*b^2 → checkPair U V

private instance (b : ℕ) : Decidable (casesAt b) := by
  unfold casesAt
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
private lemma checked : ∀ i : Fin 416, casesAt (169+2*i.val) := by decide +kernel

private lemma cert_sound {p q e f U V : ℕ} (pl : 169 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (pos : 0 < U) (vp : 0 < V)
    (bound : U*(p^e*q^f) < 10^21) (small : p^e*q^f ≤ 30700000000)
    (good : checkPair U V) (lo : 2*(U*(p^e*q^f)) < V*(ps p e * ps q f)) :
    2*(U*(p^e*q^f))+31 ≤ V*(ps p e * ps q f) := by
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
  have lim : d*(10^21/U+a) < V*14 := check.1
  obtain ⟨s,hs⟩ := residue k ok.1 he
  change d*(Z+a) = V*s at hs
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have zp : 0 < Z := by
    have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    unfold Z; positivity
  have lower : d*a < V*s := hs ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left zp) dp
  have upper : V*s ≤ d*(10^21/U+a) := hs ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
  have lt : s < 14 := by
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

private lemma minBound {p q i j W k : ℕ} (lb : k ≤ B) (lp : B+2 ≤ p)
    (pq : p < q) (pi : 0 < i) (qj : 0 < j) (bound : M B * W * (p^i*q^j) < 10^21) :
    194204985*k*W*(k*k) < 10^21 := by
  exact (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lb))
    (Nat.mul_le_mul ((show k ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show k ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound

-- When B is large, at least one of the first three variable exponents
-- is simple. Its exact ratio improves the geometric series bound enough.
private lemma first_limit {p q u r e f g h i j : ℕ} (lp : B+2 ≤ p) (pq : p < q)
    (pi : 0 < i) (qj : 0 < j) (bound : A B u r e f g h * (p^i*q^j) < 10^21)
    (ab : 2*(A B u r e f g h * (p^i*q^j)) < S B u r e f g h * (ps p i * ps q j)) : B < 1001 := by
  by_contra! high
  rw [factored] at bound
  have one : u=0 ∨ r=0 ∨ e=0 := by
    by_contra! many
    have ws := minBound high lp pq pi qj bound
    have lb := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_self_pow many.1 13) (Nat.le_self_pow many.2.1 19))
      (Nat.le_self_pow many.2.2 23)) (Nat.one_le_pow f 43 (by decide))
    have := Nat.mul_le_mul (Nat.mul_le_mul lb (Nat.one_le_pow g 53 (by decide))) (Nat.one_le_pow h B (by omega))
    omega
  have h13 := ps_bound (p := 13) (k := 12) le_rfl (u+1)
  have h19 := ps_bound (p := 19) (k := 18) le_rfl (r+1)
  have h23 := ps_bound (p := 23) (k := 22) le_rfl (e+1)
  have h43 := ps_bound (p := 43) (k := 42) le_rfl (f+1)
  have rest := Nat.mul_le_mul (ps_bound (p := 53) (k := 52) le_rfl (g+1))
    (Nat.mul_le_mul (ps_bound (k := 1000) high (h+1))
      (Nat.mul_le_mul (ps_bound (p := p) (k := 1000) (by omega) i)
        (ps_bound (p := q) (k := 1000) (by omega) j)))
  unfold A S at ab
  rcases one with hu|hr|he
  · have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h19 h23) h43) rest
    rw [hu] at ab
    norm_num [show ps 13 1 = 14 by decide] at ab
    linarith only [ab,ratio,Nat.zero_le (19^(r+1)*23^(e+1)*43^(f+1)*53^(g+1)*B^(h+1)*(p^i*q^j))]
  · have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h13 h23) h43) rest
    rw [hr] at ab
    norm_num [show ps 19 1 = 20 by decide] at ab
    linarith only [ab,ratio,Nat.zero_le (13^(u+1)*23^(e+1)*43^(f+1)*53^(g+1)*B^(h+1)*(p^i*q^j))]
  · have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h13 h19) h43) rest
    rw [he] at ab
    norm_num [show ps 23 1 = 24 by decide] at ab
    linarith only [ab,ratio,Nat.zero_le (13^(u+1)*19^(r+1)*43^(f+1)*53^(g+1)*B^(h+1)*(p^i*q^j))]

private lemma upper {a p q i j : ℕ} (pl : 169 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/40 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 168) pl i) (ps_bound (k := 168) (p := q) (by omega) j))
  have h' : (168*168)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*169*169)*(a*(p^i*q^j)) := by linarith only [h]
  omega

private lemma selected (hb : Valid B) (lt : B < 1001) {u r e f g h : ℕ}
    (cut : 13^u*19^r*23^e*43^f*53^g*B^h ≤ 1066791) (size : A B u r e f g h * (B*B) < 10^21)
    (ab : 2*A B u r e f g h*(B-1)^2 < S B u r e f g h*B^2) :
    checkPair (A B u r e f g h) (S B u r e f g h) := by
  have b := hb.2
  obtain ⟨k,hk⟩ := hb.1.odd_of_ne_two (by omega)
  have all := checked ⟨k-84,by omega⟩
  change casesAt (169+2*(k-84)) at all
  rw [show 169+2*(k-84) = B by omega] at all
  have cop : B.Coprime wheel := by
    have step (r : ℕ) (hr : 0 < r) (le : r ≤ 43) : B.Coprime r :=
      hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    unfold wheel
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact step _ (by decide) (by decide)
  have lim : u+r+e+f+g+2*h < 6 := by
    by_contra! many
    have wb : 13^(u+r+e+f+g)*169^h ≤ 13^u*19^r*23^e*43^f*53^g*B^h := by
      rw [pow_add,pow_add,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _))
          (Nat.pow_le_pow_left (by decide) _))
          (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _))
            (Nat.pow_le_pow_left b _)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 13) many
    rw [pow_add, pow_mul] at lb
    exact (by decide : ¬ 13^6 ≤ 1066791) (lb.trans (wb.trans cut))
  exact all cop ⟨h,by omega⟩ ⟨u,by dsimp;omega⟩ ⟨r,by dsimp;omega⟩ ⟨e,by dsimp;omega⟩
    ⟨f,by dsimp;omega⟩ ⟨g,by dsimp;omega⟩ size ab

set_option maxHeartbeats 750000 in
private lemma finish (hb : Valid B) {u r e f g h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A B u r e f g h * (p^i*q^j) < 10^21)
    (weird : (A B u r e f g h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A B u r e f g h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have bp : 0 < B := hb.1.pos
  let a := A B u r e f g h
  let w := 13^u*19^r * 23^e * 43^f * 53^g * B^h
  let z := p^i*q^j
  have af : a = M B*w := factored B u r e f g h
  have cp : p.Coprime a := tail_coprime hb hp (by omega) _ _ _ _ _ _
  have cq : q.Coprime a := tail_coprime hb hq (by omega) _ _ _ _ _ _
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S B u r e f g h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA hb]
  have ab : 2*(a*z) < S B u r e f g h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have lt := first_limit lp pq pi qj bound ab
  have wp : 0 < w := by unfold w; positivity
  have pl : 169 ≤ p := by have := hb.2; omega
  have afb : M B*w*(p^i*q^j) < 10^21 := by rw [←af]; exact bound
  have cw : w ≤ 1066791 := by have := minBound hb.2 lp pq pi qj afb; omega
  have sm : p^i*q^j ≤ 30700000000 := by
    have h := Nat.mul_le_mul_right (p^i*q^j)
      ((Nat.mul_le_mul_left 194204985 hb.2).trans (Nat.le_mul_of_pos_right (M B) wp))
    omega
  have size : A B u r e f g h * (B*B) < 10^21 := by
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((show B ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show B ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound
  have need : 2*a*(B-1)^2 < S B u r e f g h*B^2 := by
    have ratio := Nat.mul_le_mul (ps_bound (p := p) (k := B-1) (by omega) i)
      (ps_bound (p := q) (k := B-1) (by omega) j)
    rw [Nat.sub_add_cancel bp] at ratio
    have prod := Nat.mul_le_mul_left (S B u r e f g h) ratio
    have hb1 : 0 < B-1 := by have := hb.2; omega
    have lt := Nat.mul_lt_mul_of_pos_right ab (by positivity : 0 < (B-1)^2)
    apply Nat.lt_of_mul_lt_mul_right (a := z)
    unfold z at lt ⊢
    linarith only [lt,prod]
  have low : 2*(a*z)+31 ≤ sigma 1 (a*z) := by
    rw [sig]
    have sp : 0 < S B u r e f g h := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at ab; omega)
    exact cert_sound pl pq pi qj (by unfold a A; positivity) sp bound sm (selected hb lt cw size need) ab
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/40 :=
    upper pl pq defA cp cq hp hq
  have fac : A B u r e f g h * (p^i*q^j) = M B*(w*z) := by rw [show A B u r e f g h = M B*w from af, mul_assoc]
  change 2*(A B u r e f g h * (p^i*q^j))+31 ≤ sigma 1 (A B u r e f g h * (p^i*q^j)) at low
  change sigma 1 (A B u r e f g h * (p^i*q^j)) ≤
    2*(A B u r e f g h * (p^i*q^j)) + (A B u r e f g h * (p^i*q^j))/40 at high
  rw [fac] at bound weird low high
  have dv : M B ∣ a := by rw [af]; exact dvd_mul_right (M B) w
  refine no_gap hb lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have := Nat.mul_le_mul_right (w*z) (Nat.mul_le_mul_left 194204985 lt.le)
    unfold M at high ⊢
    omega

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

private lemma tail :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,1,true),(5,1,true),(13,1,false),(19,1,false),
        (23,1,false),(43,1,false),(53,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 169) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · contradiction
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨r,_,h4,rfl⟩ := flexible h3
  obtain ⟨e,_,h5,rfl⟩ := flexible h4
  obtain ⟨f,_,h6,rfl⟩ := flexible h5
  obtain ⟨g,_,h7,rfl⟩ := flexible h6
  rw [List.forall₂_nil_left_iff.mp h7]
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hb : Valid B := ⟨hB,by change 169 ≤ B at lb; omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish hb (u := u) (r := r) (e := e) (f := f) (g := g) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

end Tail4353

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  exact Tail4353.tail

