import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @para1lel
-- The factor 5 and a simple prime among 37,43,47 force the excess to be 6 modulo 12.
-- A common interval of subset sums absorbs every larger excess.
namespace FourTail
open Finset

private abbrev M : ℕ := 2829935565
private abbrev Div (a d : ℕ) := d ∣ a ∧ d < a
private abbrev Base := Div M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 40 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (125000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 39 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 125000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 125000000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1, 3, 5, 9, 15, 29, 37, 43, 45}

set_option maxHeartbeats 3000000 in
private lemma base_interval : Covers (Base) 125000000 := by
  have box : ∀ i : Fin 108, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 40 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 45 := by decide
  let l := [87, 185, 333, 705, 1363, 2523, 5217, 10105, 20445, 39527, 78255, 155585, 293045, 592905, 1121655, 2269395, 4387497, 8498305, 15296949, 32527995, 62887457]
  apply extend_sound l 45 147 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-40,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 40, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 40 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 40 + r*40 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-40)/r) L
  have kl : 40 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-40 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-40)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-40) hr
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

private lemma boost {m r b : ℕ} (hc : Covers (Div m) b)
    (hr : 0 < r) (gap : 40 + r*40 ≤ b) (dis : ¬r ∣ m) : Covers (Div (m*r)) (b*r) := by
  have sep : ∀ d, Div m d → ¬Div m (r*d) :=
    fun d _ h => dis (dvd_trans (dvd_mul_right r d) h.1)
  have both := add_copy hc (by omega) hc hr gap sep
  intro t ht hu
  obtain ⟨s,hs,he⟩ := both t ht (by rw [mul_comm b] at hu; omega)
  refine ⟨s, ?_,he⟩
  intro d hd
  rcases hs d hd with ha | ⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left ha.1 _,ha.2.trans_le (Nat.le_mul_of_pos_right m hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl _), Nat.mul_lt_mul_of_pos_right ha.2 hr⟩

private lemma express {n t b : ℕ} (hc : Covers (Div n) b) (mn : M ∣ n) (nn : 0 < n)
    (ht : t % 12 = 6) (hu : t ≤ b) :
    ∃ s : Finset ℕ, (∀ d ∈ s, Div n d) ∧ ∑ d ∈ s, d = t := by
  by_cases h : 40 ≤ t
  · exact hc t h hu
  have ex : ∃ s ∈ small.powerset, ∑ d ∈ s, d = t := by
    have cases : t = 6 ∨ t = 18 ∨ t = 30 := by omega
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨s,hs,he⟩ := ex
  refine ⟨s, ?_,he⟩
  intro d hd
  have g : ∀ d ∈ small, d ∣ M ∧ d < M := by decide
  have a := g d (mem_powerset.mp hs hd)
  exact ⟨a.1.trans mn,a.2.trans_le (Nat.le_of_dvd nn mn)⟩

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- The complement of an excess representation sums to the number itself.
private lemma no_gap {n b : ℕ} (weird : n.Weird) (hc : Covers (Div n) b) (mn : M ∣ n)
    (nn : 0 < n) (odd : Odd n) (dv : 12 ∣ ArithmeticFunction.sigma 1 n)
    (ub : ArithmeticFunction.sigma 1 n ≤ 2*n+b) : False := by
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [ArithmeticFunction.sigma_one_apply] at dv ub
  have tri : 3 ∣ n := (show 3 ∣ M by decide).trans mn
  obtain ⟨k,hk⟩ := odd
  obtain ⟨s,hs,he⟩ := express hc mn nn (t := ((∑ d ∈ n.divisors, d) - 2*n)) (by omega) (by omega)
  have subset : s ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hs d hd)
  refine weird.2 ⟨nn,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

-- At each lift a prime dividing the new scale is absent from the old
-- product. This makes the two sets of divisors disjoint.
private lemma coverage {T B p U : ℕ} (ht : T.Prime) (hb : B.Prime) (hp : p.Prime)
    (lt : 49 ≤ T) (tb : T < B) (bp : B < p) (pu : p ∣ U) (pu' : p ≤ U)
    (size : M*T*B*U < 10^21) :
    Covers (Div (M*T*B*U)) (125000000*T*B*U) := by
  have um : U ≤ 180000000 := by
    have := (Nat.mul_le_mul_right U (Nat.mul_le_mul (Nat.mul_le_mul_left M lt)
      (show 49 ≤ B by omega))).trans_lt size
    unfold M at this
    omega
  have bm : B ≤ 1000000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M lt) h.le)
      (show 1000000 ≤ U by omega)).trans_lt size
    norm_num [M] at this
  have nt {r : ℕ} (hr : r.Prime) (low : 49 ≤ r) : ¬r ∣ M := by
    have step (a : ℕ) (ha : 0 < a) (le : a ≤ 47) : r.Coprime a :=
      hr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd ha h; omega)
    apply hr.coprime_iff_not_dvd.mp
    change r.Coprime (3*3*5*29*29*37*43*47)
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact step _ (by decide) (by decide)
  have c1 := boost base_interval ht.pos (by omega) (nt ht lt)
  have nb : ¬B ∣ M*T := by
    intro h
    rcases hb.dvd_mul.mp h with d|d
    · exact nt hb (by omega) d
    · exact (not_le.mpr tb) (Nat.le_of_dvd ht.pos d)
  have c2 := boost c1 hb.pos (by omega) nb
  have nu : ¬U ∣ M*T*B := by
    intro h
    rcases hp.dvd_mul.mp (pu.trans h) with d|d
    · rcases hp.dvd_mul.mp d with dd|dd
      · exact nt hp (by omega) dd
      · have := Nat.le_of_dvd ht.pos dd; omega
    · have := Nat.le_of_dvd hb.pos d; omega
  have space := Nat.mul_le_mul (Nat.mul_le_mul_left 125000000 lt) (show 49 ≤ B by omega)
  exact boost c2 (by omega) (by omega) nu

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

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def A (k e f : ℕ) :=
  3^2 * 5^1 * 29^2 * 37^(k+1) * 43^(e+1) * 47^(f+1)

private lemma copA {t : ℕ} (hp : t.Prime) (lt : 49 ≤ t) (k e f : ℕ) :
    (A k e f).Coprime t := by
  have cop (x : ℕ) (hr : 0 < x) (le : x ≤ 47) : x.Coprime t :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
  unfold A
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' first | constructor | exact cop _ (by omega) (by omega)

private lemma twelve {k e f : ℕ} (small : 37^k * 43^e * 47^f < 70000) :
    12 ∣ sigma 1 (A k e f) := by
  have simple : k = 0 ∨ e = 0 ∨ f = 0 := by
    by_contra! bad
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow bad.1 37)
      (Nat.le_self_pow bad.2.1 43)) (Nat.le_self_pow bad.2.2 47)
    omega
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  unfold A
  rw [rule,rule,rule,rule,rule]
  · have d : 6 ∣ sigma 1 (3^2) * ps 5 1 * ps 29 2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
    rw [show 12 = 6 * 2 by decide, mul_assoc (sigma 1 (3^2) * ps 5 1 * ps 29 2),
      mul_assoc (sigma 1 (3^2) * ps 5 1 * ps 29 2)]
    apply Nat.mul_dvd_mul d
    rcases simple with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
    · exact dvd_mul_of_dvd_right (by decide) _
  all_goals first | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma upper {x q j : ℕ} (hq : q.Prime) (lq : 49 ≤ q) (pos : 0 < x) (cop : x.Coprime q)
    (defic : ∀ d ∈ (x*q^(j+1)).properDivisors, d.Deficient) :
    sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1)) + x*q^(j+1)/24 := by
  have hq1 : 1 < q^(j+1) := (show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)
  have use := weak defic (dvd_mul_right x _) (lt_mul_of_one_lt_right pos hq1)
  rw [prod_sigma (cop.pow_right _),ps_sigma hq]
  have more := Nat.mul_le_mul use.le (ps_bound (k := 48) lq (j+1))
  have cut : 48*(sigma 1 x*ps q (j+1)) ≤ 98*(x*q^(j+1)) := by linarith only [more]
  omega

set_option maxHeartbeats 1450000 in
private lemma finish {T B p q k e f v u i j : ℕ}
    (ht : T.Prime) (hb : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (ot : Odd T) (ob : Odd B) (op : Odd p) (oq : Odd q)
    (lt : 49 ≤ T) (tb : T < B) (bp : B < p) (pq : p < q)
    (size : A k e f * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1) < 10^21)
    (weird : (A k e f * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1)).Weird)
    (defic : ∀ d ∈ (A k e f * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1)).properDivisors,
      d.Deficient) : False := by
  have tp := ht.pos
  have bh := hb.pos
  have pp := hp.pos
  have qp := hq.pos
  let a := A k e f
  let x := a * T^(v+1) * B^(u+1) * p^(i+1)
  let w := (37^k * 43^e * 47^f) * (T^v * B^u * p^i * q^j)
  let U := w * p * q
  have wp : 0 < w := by unfold w; positivity
  have pos : 0 < x := by unfold x a A; positivity
  have fac : x*q^(j+1) = M*T*B*U := by unfold x a A M U w; ring
  change x*q^(j+1) < 10^21 at size
  rw [fac] at size
  have ws : w < 70000 := by
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M lt)
      (show 49 ≤ B by omega)) (Nat.mul_le_mul (Nat.mul_le_mul_left w (show 49 ≤ p by omega))
        (show 49 ≤ q by omega))
    have lim := low.trans_lt size
    unfold M at lim
    omega
  have first : 12 ∣ sigma 1 a := twelve ((Nat.le_mul_of_pos_right _
    (show 0 < T^v * B^u * p^i * q^j by positivity)).trans_lt ws)
  have ct : a.Coprime T := copA ht lt _ _ _
  have cb : (a * T^(v+1)).Coprime B := (copA hb (by omega) _ _ _).mul_left
    (((Nat.coprime_primes ht hb).mpr tb.ne).pow_left _)
  have cp : (a * T^(v+1) * B^(u+1)).Coprime p := ((copA hp (by omega) _ _ _).mul_left
    (((Nat.coprime_primes ht hp).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hb hp).mpr bp.ne).pow_left _)
  have cq : x.Coprime q := (((copA hq (by omega) _ _ _).mul_left
    (((Nat.coprime_primes ht hq).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hb hq).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hp hq).mpr pq.ne).pow_left _)
  have twelve : 12 ∣ sigma 1 (x*q^(j+1)) := by
    rw [prod_sigma (cq.pow_right _)]
    unfold x
    rw [prod_sigma (cp.pow_right _),prod_sigma (cb.pow_right _),prod_sigma (ct.pow_right _)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left first _) _) _) _
  have high := upper (j := j) hq (by omega) pos cq defic
  have odd : Odd (x*q^(j+1)) := by
    unfold x a A
    repeat' first | apply Odd.mul | apply Odd.pow | assumption | decide
  change (x*q^(j+1)).Weird at weird
  rw [fac] at twelve high odd weird
  have pu : p ∣ U := dvd_mul_of_dvd_left (dvd_mul_left p w) q
  have uu : 0 < U := by unfold U; positivity
  have hc := coverage ht hb hp lt tb bp pu (Nat.le_of_dvd uu pu) size
  apply no_gap weird hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M T) B) U)
    (by unfold M; positivity) odd twelve
  unfold M at high ⊢
  simp only [mul_assoc] at high ⊢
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

end FourTail

open FourTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨T,l⟩,ys⟩ := ys
  · contradiction
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨lt,_,ht,ot,hl,lb,_,hb,ob,hm,lp,_,hp,op,hr,lq,_,hq,oq,hs,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,hy2,rfl⟩ := fixed h1
  obtain ⟨_,hy3,rfl⟩ := fixed hy2
  obtain ⟨k,_,h2,rfl⟩ := flexible hy3
  obtain ⟨e,_,h3,rfl⟩ := flexible h2
  obtain ⟨f,_,h4,rfl⟩ := flexible h3
  rw [List.forall₂_nil_left_iff.mp h4]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  change T+2 ≤ B at lb
  change B+2 ≤ p at lp
  change p+2 ≤ q at lq
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish (k := k) (e := e) (f := f) (v := v) (u := u)
    (i := i) (j := j) ht hb hp hq ot ob op oq lt (by omega) (by omega) (by omega)
  simpa only [A,mul_assoc] using ret
