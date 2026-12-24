import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (239, 1, false)] 241 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (241, 1, false)] 243 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (251, 1, false)] 253 2 (10 ^ 21)

-- The three prefixes ending in 53 followed by 239, 241 or 251 share the same argument.
-- Extend the divisor-sum interval of the squarefree kernel by scaled
-- copies. The only positive excess below 31 compatible with divisibility
-- is 30. Modular inverses and a polynomial test exclude that case.
namespace ThreePrefixes
open Finset

private abbrev Valid (B : ℕ) : Prop := B = 239 ∨ B = 241 ∨ B = 251
private abbrev M (B : ℕ) := 140008245 * B
variable {B : ℕ}

private abbrev Good (B a : ℕ) := a ∣ M B ∧ a < M B
private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend (B : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (2200000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M B ∧ x < M B ∧ x + 30 ≤ b) && extend B x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Good B d ∧ d ≤ lo) b) (ok : extend B lo b l = true) :
    Covers (Good B) 2200000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 2200000000 ≤ b := by simpa [extend] using ok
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
private lemma initial (hb : Valid B) : Covers (Good B) 2200000000 := by
  have box : ∀ i : Fin 49, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M B ∧ d < M B ∧ d ≤ 31 := by rcases hb with rfl|rfl|rfl <;> decide
  let l := [39, 69, 155, 299, 589, 1007, 2185, 3705,
      7657, 15105, 28405, 47541, 106795, 203205, 405821, 3021*B,
      1505465, 2641665, 21359*B, 10769865, 85215*B, 156085*B, 301093*B, 140008245,
      903279*B, 1505465*B, 2641665*B, 4516395*B]
  apply extend_sound l 31 79 _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 31, is still in the old interval.
private lemma add_copy (hb : Valid B) {P : ℕ → Prop} {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 31 + r*31 ≤ b) (dis : ∀ d, Good B d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, Good B a ∧ d = r*a) (b+r*2200000000) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-31)/r) 2200000000
  have kl : 31 ≤ k := by
    apply le_min _ (by decide)
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ 2200000000 := min_le_right _ _
  have upper : r*k ≤ t-31 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-31)/r) 2200000000 with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-31) hr
      rw [mul_add, mul_one] at h
      omega
    · rw [min_eq_right hm]; omega
  obtain ⟨s,hs,hse⟩ := hc (t-r*k) (by omega) lower
  obtain ⟨u,hu,hue⟩ := initial hb k kl ku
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
private lemma no_gap (hb : Valid B) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M B)) (qm : ¬q ∣ (M B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 1300 ≤ p) (bound : (M B)*R < 10^21) (weird : ((M B)*R).Weird)
    (lb : 2*((M B)*R)+31 ≤ ArithmeticFunction.sigma 1 ((M B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M B)*R) ≤ 2*((M B)*R)+R*2200000000) : False := by
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 29884671566 := by rcases hb with rfl|rfl|rfl <;> unfold M at bound <;> omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have d1 : ∀ d, Good B d → ¬ Good B (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy hb (initial hb) hp.pos (by omega) d1
  have d2 : ∀ d, Good B d → ¬(Good B (R*d) ∨ ∃ a, Good B a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy hb first rn (by omega) d2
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
  refine weird.2 ⟨by rcases hb with rfl|rfl|rfl <;> unfold M <;> positivity,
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

private def A (B d e f g h : ℕ) :=
  3^1 * 5^1 * 13^1 * 19^(d+1) * 23^(e+1) * 31^(f+1) * 53^(g+1) * B^(h+1)

private def S (B d e f g h : ℕ) :=
  4 * 6 * ps 13 1 * ps 19 (d+1) * ps 23 (e+1) * ps 31 (f+1) * ps 53 (g+1) * ps B (h+1)

private lemma factored (B d e f g h : ℕ) :
    A B d e f g h = M B * (19^d * 23^e * 31^f * 53^g * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 500000 in
private lemma sigA (hb : Valid B) (d e f g h : ℕ) : sigma 1 (A B d e f g h) = S B d e f g h := by
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  rw [rule,rule,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals rcases hb with rfl|rfl|rfl
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _), pow_one]; decide +kernel)

private lemma tail_coprime (hB : Valid B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (d e f g i : ℕ) : p.Coprime (A B d e f g i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _), pow_one]
  rcases hB with rfl|rfl|rfl <;> repeat' first | constructor | exact step _ (by decide) (by decide)

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- Raising 19, 23 or 31 to a square already makes
-- a proper divisor abundant. The two larger fixed primes may repeat.
private lemma square_limits (hb : Valid B) {d e f g h : ℕ}
    (weakAll : ∀ x, x ∣ A B d e f g h → sigma 1 x < 2*x) :
    d = 0 ∧ e = 0 ∧ f = 0 := by
  have no (r : ℕ) (big : 2*(M B*r) < sigma 1 (M B*r))
      (dv : r ∣ 19^d * 23^e * 31^f * 53^g * B^h) : False := by
    apply (not_lt.mpr big.le) (weakAll _ _)
    rw [factored]
    exact Nat.mul_dvd_mul_left _ dv
  have rule := sigA hb
  refine ⟨?_,?_,?_⟩
  · by_contra hd
    refine no 19 ?_ ?_
    · have eq : M B * 19 = A B 1 0 0 0 0 := by rcases hb with rfl|rfl|rfl <;> rfl
      rw [eq,rule]; rcases hb with rfl|rfl|rfl <;> decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self 19 hd) _) _) _) _
  · by_contra he
    refine no 23 ?_ ?_
    · have eq : M B * 23 = A B 0 1 0 0 0 := by rcases hb with rfl|rfl|rfl <;> rfl
      rw [eq,rule]; rcases hb with rfl|rfl|rfl <;> decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 23 he) _) _) _) _
  · by_contra hf
    refine no 31 ?_ ?_
    · have eq : M B * 31 = A B 0 0 1 0 0 := by rcases hb with rfl|rfl|rfl <;> rfl
      rw [eq,rule]; rcases hb with rfl|rfl|rfl <;> decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 31 hf) _) _) _

private lemma limits (hb : Valid B) {p q i j : ℕ} (hp : p.Prime) (lp : B+2 ≤ p) (pq : p < q)
    (pi : 0 < i) (qj : 0 < j) (W : ℕ) (hw : 0 < W)
    (bound : M B*W*(p^i*q^j) < 10^21)
    (defic : ∀ d ∈ (M B*W*(p^i*q^j)).properDivisors, d.Deficient) :
    1300 ≤ p ∧ W ≤ 17683 := by
  have bp : 0 < B := by rcases hb with rfl|rfl|rfl <;> decide
  have pp := Nat.le_self_pow pi.ne' p
  have qq := Nat.le_self_pow qj.ne' q
  have pt : p < p^i*q^j := pp.trans_lt (lt_mul_of_one_lt_right (by omega) (by omega))
  have small : sigma 1 (M B*p) < 2*(M B*p) := by
    apply weak defic
    · exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _)
    · exact (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right (M B) hw)).trans_lt
        (Nat.mul_lt_mul_of_pos_left pt (by unfold M; positivity))
  have cop : p.Coprime (M B) := by
    have h := tail_coprime hb hp (by omega) 0 0 0 0 0
    rcases hb with rfl|rfl|rfl <;> exact h
  have sm : sigma 1 (M B) = 278691840*(1+B) := by
    have eq := sigA hb 0 0 0 0 0
    rcases hb with rfl|rfl|rfl <;> exact eq
  have sp : sigma 1 p = 1+p := by simpa [ps] using ps_sigma hp 1
  rw [prod_sigma cop.symm,sm,sp] at small
  unfold M at small bound
  have hl : 1300 ≤ p := by rcases hb with rfl|rfl|rfl <;> omega
  have big := Nat.mul_le_mul_left (140008245*B*W)
    (Nat.mul_le_mul (hl.trans pp) (hl.trans (pq.le.trans qq)))
  exact ⟨hl,by rcases hb with rfl|rfl|rfl <;> omega⟩

private lemma extra_bounds (hb : Valid B) {g h : ℕ}
    (w : 53^g * B^h ≤ 17683) : g < 3 ∧ h < 2 := by
  have bp : 0 < B := by rcases hb with rfl|rfl|rfl <;> decide
  constructor
  · by_contra! high
    have t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 53) high)
      (Nat.one_le_pow h B bp)
    omega
  · by_contra! high
    have t := Nat.mul_le_mul (Nat.one_le_pow g 53 (by decide))
      (Nat.pow_le_pow_right bp high)
    rcases hb with rfl|rfl|rfl <;> omega

private lemma upper {a p q i j : ℕ} (pl : 1300 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/25 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 1299) pl i) (ps_bound (k := 1299) (p := q) (by omega) j))
  have h' : (1299*1299)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*1300*1300)*(a*(p^i*q^j)) := by linarith only [h]
  omega

-- A nontrivial multiplier W is small enough for a finite certificate.
-- k comes from the first Bézout coefficient, reduced modulo V/30.
private def inverse (U V : ℕ) : ℕ := (Nat.gcdA (2*U) V % (↑(V/30) : ℤ)).toNat

private def works (U V : ℕ) : Prop :=
  let k := inverse U V
  (570 ∣ 2*U ∧ 570 ∣ V) ∨
    (k*(2*U) ≡ 30 [MOD V] ∧ 0 < k ∧ 30*(10^21/U+k) < V)

private instance (U V : ℕ) : Decidable (works U V) := by
  unfold works
  infer_instance

private def finite_test (B : ℕ) : Prop := ∀ g : Fin 3, ∀ h : Fin 2,
  let W := 53^g.val * B^h.val
  let U := A B 0 0 0 g.val h.val
  let V := S B 0 0 0 g.val h.val
  W ≤ 17683 → (30 ∣ 2*U ∧ 30 ∣ V) ∧ (g.val+h.val = 0 ∨ works U V)

set_option maxHeartbeats 1300000 in
private lemma finite_ok (hb : Valid B) : finite_test B := by
  unfold finite_test
  rcases hb with rfl|rfl|rfl <;> decide +kernel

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

private lemma excludes {U V Z Y : ℕ} (k : ℕ) (pos : 0 < U)
    (hc : (570 ∣ 2*U ∧ 570 ∣ V) ∨
      (k*(2*U) ≡ 30 [MOD V] ∧ 0 < k ∧ 30*(10^21/U+k) < V))
    (he : V*Y = 2*(U*Z)+30) (bound : U*Z < 10^21) : False := by
  rcases hc with ⟨hu,hv⟩|⟨hk,hl,hu⟩
  · have hv' : 570 ∣ 2*U*Z + 30 := by
      rw [mul_assoc 2,←he]; exact dvd_mul_of_dvd_left hv Y
    have : 570 ∣ 30 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hu Z)).mpr hv'
    exact (by decide : ¬570 ∣ 30) this
  · have h := Nat.le_of_dvd (by omega) (residue k hk he)
    have : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
    omega

-- If Z = x^e * y and Y = sigma(Z), the polynomial identity below
-- eliminates y. One modulus without a root excludes the pair (Z,Y).
private def blocked (Z Y e : ℕ) : Prop :=
  ∃ m : Fin 26, 0 < m.val ∧ ∀ i : Fin m.val,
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

private lemma ill_shaped {p q e f : ℕ} (pl : 1300 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : p^e*q^f ≤ 29884671566)
    (bad : blocked (p^e*q^f) (ps p e*ps q f) 1 ∧ blocked (p^e*q^f) (ps p e*ps q f) 2) : False := by
  have ht : e+f < 4 := by
    by_contra! he
    have h := (Nat.pow_le_pow_right (by decide : 0 < 1300) he).trans
      (show 1300^(e+f) ≤ p^e*q^f by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left pl e) (Nat.pow_le_pow_left (pl.trans pq.le) f))
    omega
  rcases (show f=1 ∨ e=1 ∧ f=2 by omega) with rfl|⟨rfl,rfl⟩
  · rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · exact blocked_impossible p q 1 (by simpa only [pow_one] using bad.1)
    · exact blocked_impossible p q 2 (by simpa only [pow_one] using bad.2)
  · rw [pow_one,mul_comm p,mul_comm (ps p 1)] at bad
    exact blocked_impossible q p 2 bad.2

-- The possible tail products form an arithmetic progression of length 13
-- for each B. The second coordinate is determined by the excess equation.
private abbrev V (B : ℕ) := 278691840*(1+B)
private def K (B : ℕ) := if B = 239 then 557695613 else if B = 241 then 1498615267 else 2220505001
private def productAt (B t : ℕ) := (V B/30)*(t+1)-K B
private def sigmaAt (B t : ℕ) := (2*M B * productAt B t + 30) / V B

set_option maxHeartbeats 1300000 in
private lemma small_moduli (hb : Valid B) : ∀ t : Fin 13,
    let Z := productAt B t.val
    let Y := sigmaAt B t.val
    blocked Z Y 1 ∧ blocked Z Y 2 := by
  rcases hb with rfl|rfl|rfl <;> decide +kernel

private lemma single (hb : Valid B) {p q e f : ℕ} (pl : 1300 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : M B*(p^e*q^f) < 10^21)
    (he : V B*(ps p e*ps q f) = 2*(M B*(p^e*q^f))+30) : False := by
  have hk : K B*(2*M B) ≡ 30 [MOD V B] := by rcases hb with rfl|rfl|rfl <;> decide
  obtain ⟨k,hk⟩ := residue (K B) hk he
  have t : ∃ t : ℕ, t < 13 ∧ p^e*q^f = productAt B t := by
    refine ⟨k-1,?_⟩
    rcases hb with rfl|rfl|rfl <;> simp only [productAt, V, M, K, ↓reduceIte] at bound hk ⊢ <;>
      norm_num at bound hk ⊢ <;> omega
  obtain ⟨t,ht,eq⟩ := t
  have se : ps p e*ps q f = sigmaAt B t := by
    unfold sigmaAt
    rw [← eq,mul_assoc 2,← he, Nat.mul_div_cancel_left _ (by unfold V; positivity)]
  have h := small_moduli hb ⟨t,ht⟩
  dsimp only at h
  rw [←eq,←se] at h
  exact ill_shaped pl pq pe qf (by rcases hb with rfl|rfl|rfl <;> unfold M at bound <;> omega) h

private lemma not_tiny (hb : Valid B) {p q g h i j : ℕ} (pl : 1300 ≤ p) (pq : p < q)
    (pi : 0 < i) (qj : 0 < j) (w : 53^g * B^h ≤ 17683)
    (bound : A B 0 0 0 g h * (p^i*q^j) < 10^21)
    (lo : 2*(A B 0 0 0 g h * (p^i*q^j)) < S B 0 0 0 g h * (ps p i*ps q j)) :
    2*(A B 0 0 0 g h * (p^i*q^j))+31 ≤ S B 0 0 0 g h * (ps p i*ps q j) := by
  by_contra! high
  obtain ⟨gl,hl⟩ := extra_bounds hb w
  obtain ⟨⟨hu,hv⟩,ht⟩ := finite_ok hb ⟨g,gl⟩ ⟨h,hl⟩ w
  have h30 := tiny hu hv lo high
  rcases ht with hz|hw
  · change g+h = 0 at hz
    obtain ⟨rfl,rfl⟩ : g = 0 ∧ h = 0 := by omega
    have eqA : A B 0 0 0 0 0 = M B := by rcases hb with rfl|rfl|rfl <;> decide
    have eqS : S B 0 0 0 0 0 = V B := by rcases hb with rfl|rfl|rfl <;> decide
    rw [eqA] at bound h30
    rw [eqS] at h30
    exact single hb pl pq pi qj bound h30
  · have bp : 0 < B := by rcases hb with rfl|rfl|rfl <;> decide
    exact excludes (inverse (A B 0 0 0 g h) (S B 0 0 0 g h))
      (by unfold A; positivity) hw h30 bound

set_option maxHeartbeats 750000 in
private lemma finish (hb : Valid B) {d e f g h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A B d e f g h * (p^i*q^j) < 10^21)
    (weird : (A B d e f g h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A B d e f g h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have bp : 0 < B := by rcases hb with rfl|rfl|rfl <;> decide
  have weakAll : ∀ x, x ∣ A B d e f g h → sigma 1 x < 2*x := by
    intro x hx
    have ha : 0 < A B d e f g h := by unfold A; positivity
    have hz : 1 < p^i*q^j := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      omega
    exact weak defic (dvd_mul_of_dvd_left hx _) ((Nat.le_of_dvd ha hx).trans_lt
      (lt_mul_of_one_lt_right ha hz))
  obtain ⟨rfl,rfl,rfl⟩ := square_limits hb weakAll
  let a := A B 0 0 0 g h
  let w := 53^g * B^h
  let z := p^i*q^j
  have af : a = M B*w := by simpa only [pow_zero, one_mul] using factored B 0 0 0 g h
  have cp : p.Coprime a := tail_coprime hb hp (by omega) _ _ _ _ _
  have cq : q.Coprime a := tail_coprime hb hq (by omega) _ _ _ _ _
  have cut : 1300 ≤ p ∧ w ≤ 17683 := by
    apply limits hb hp lp pq pi qj w (by unfold w; positivity)
    · rw [←af]; exact bound
    · rw [←af]; exact defic
  have low : 2*(a*z)+31 ≤ sigma 1 (a*z) := by
    have enough : 2*(a*z) < sigma 1 (a*z) := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp weird.1
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z at enough ⊢
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA hb] at enough ⊢
    exact not_tiny hb cut.1 pq pi qj cut.2 bound enough
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/25 :=
    upper cut.1 pq (weakAll a (dvd_refl _)) cp cq hp hq
  have fac : A B 0 0 0 g h * (p^i*q^j) = M B*(w*z) := by rw [show A B 0 0 0 g h = M B*w from af, mul_assoc]
  change 2*(A B 0 0 0 g h * (p^i*q^j))+31 ≤ sigma 1 (A B 0 0 0 g h * (p^i*q^j)) at low
  change sigma 1 (A B 0 0 0 g h * (p^i*q^j)) ≤
    2*(A B 0 0 0 g h * (p^i*q^j)) + (A B 0 0 0 g h * (p^i*q^j))/25 at high
  rw [fac] at bound weird low high
  have dv : M B ∣ a := by rw [af]; exact dvd_mul_right (M B) w
  refine no_gap hb hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ cut.1 bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · rcases hb with rfl|rfl|rfl <;> unfold M at high ⊢ <;> omega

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

private lemma closes (hb : Valid B) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,1,true),(5,1,true),(13,1,true),(19,1,false),
        (23,1,false),(31,1,false),(53,1,false),(B,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (B+2)) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hsize
  obtain ⟨lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨_,h3,rfl⟩ := fixed h2
  obtain ⟨d,_,h4,rfl⟩ := flexible h3
  obtain ⟨e,_,h5,rfl⟩ := flexible h4
  obtain ⟨f,_,h6,rfl⟩ := flexible h5
  obtain ⟨g,_,h7,rfl⟩ := flexible h6
  obtain ⟨h,_,h8,rfl⟩ := flexible h7
  rw [List.forall₂_nil_left_iff.mp h8]
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish hb (d := d) (e := e) (f := f) (g := g) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

end ThreePrefixes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  exact ⟨ThreePrefixes.closes (B := 239) (Or.inl rfl),
    ThreePrefixes.closes (B := 241) (Or.inr (Or.inl rfl)),
    ThreePrefixes.closes (B := 251) (Or.inr (Or.inr rfl))⟩

