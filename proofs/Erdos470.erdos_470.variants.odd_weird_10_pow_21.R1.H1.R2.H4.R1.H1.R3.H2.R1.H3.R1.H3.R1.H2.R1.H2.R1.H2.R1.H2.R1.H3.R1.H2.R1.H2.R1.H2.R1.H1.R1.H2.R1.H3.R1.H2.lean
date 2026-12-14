import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 3, false), (7, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (43, 1, false), (59, 1, false)] 61 3 (10 ^ 21)

-- The least remaining prime exceeds 850 by primitive deficiency.
-- The bound 10^21 then leaves just one possible extra prime factor
-- outside the three final primes. Small excesses are checked modulo
-- the prefix sigma, then against simultaneous sum and product residues.
namespace CubeThree
open Finset

private abbrev M : ℕ := 6495691671
private abbrev Base (a : ℕ) := a ∣ M ∧ a < M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (5500000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 18 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 5500000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 5500000000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1, 3, 7, 9, 19, 21, 23}

private lemma base_interval : Covers (Base) 5500000000 := by
  have box : ∀ i : Fin 46, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 19 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 23 := by decide
  let l := [43, 69, 133, 279, 531, 989, 1953, 3999, 7847, 14973, 30659, 58351, 115227, 232047, 433827, 883407, 1747563, 3326007, 6567939, 12662167, 23282049, 48839787, 94140459, 151062597, 209538441, 240581173, 282421377, 309318651, 341878509, 721743519, 927955953, 2165230557]
  apply extend_sound l 23 64 _ (by decide +kernel)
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


-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- The complement of a subset realizing the excess sums to n.
private lemma no_gap {p q R : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pm : ¬p ∣ M) (qm : ¬q ∣ M) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 851 ≤ p) (bound : M*R < 10^21) (weird : (M*R).Weird)
    (lb : 2*(M*R)+19 ≤ ArithmeticFunction.sigma 1 (M*R))
    (ub : ArithmeticFunction.sigma 1 (M*R) ≤ 2*(M*R)+5500000000*R) : False := by
  have rn : 0 < R := by
    by_contra! hz
    have : R = 0 := by omega
    simp [this, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 153948193764 := by unfold M at bound; omega
  have prod := Nat.le_of_dvd rn ((Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr)
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have base : Covers (Div M) 5500000000 := base_interval
  have d1 : ∀ d, Div M d → ¬ Div M (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy base (by omega) base hp.pos (by omega) d1
  have d2 : ∀ d, Div M d → ¬(Div M (R*d) ∨ ∃ a, Div M a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy base (by omega) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ (M*R).divisors, d) - 2*(M*R)) (by omega) (by omega)
  have subset : s ⊆ (M*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Div M a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by unfold M; positivity,
    (M*R).properDivisors \ s, sdiff_subset, ?_⟩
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

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private lemma sig (a b c d e f : ℕ) :
    sigma 1 (3^(a+3)*7^1*19^(b+1)*23^(c+1)*31^(d+1)*43^(e+1)*59^(f+1)) =
      ps 3 (a+3)*8*ps 19 (b+1)*ps 23 (c+1)*ps 31 (d+1)*ps 43 (e+1)*ps 59 (f+1) := by
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  rw [rule,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _), pow_one]; decide +kernel)

private lemma sigM : sigma 1 M = 12976128000 := sig 0 0 0 0 0 0

private lemma tailSmall {Z Y : ℕ} (hz : Z ≤ 2609291419)
    (lo : 2*(383245808589*Z) < 765807820800*Y)
    (hi : 765807820800*Y < 2*(383245808589*Z)+19) : False := by
  obtain ⟨t,ht,eq⟩ : ∃ t, 1 ≤ t ∧ t ≤ 3 ∧ 765807820800*Y = 2*(383245808589*Z)+6*t := by
    exact ⟨(765807820800*Y-2*(383245808589*Z))/6, by omega⟩
  have dv := residue (U := 383245808589) (V := 765807820800) (d := 6)
    11390522127 (by decide) eq.2
  obtain ⟨k,hk⟩ := dv
  have ht3 := eq.1
  have pos : 0 < k := by by_contra! h; linarith only [hk, ht, h, Nat.zero_le Z]
  linarith only [hk, ht3, hz, pos]

private lemma copM {B : ℕ} (hB : B.Prime) (hl : 61 ≤ B) : B.Coprime M := by
  have cop (x : ℕ) (hr : 0 < x) (le : x < B) : B.Coprime x :=
    hB.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
  rw [show M = 3*3*3*7*19*23*31*43*59 by decide]
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact cop _ (by omega) (by omega)

private lemma primeSig {x : ℕ} (h : x.Prime) : sigma 1 x = x + 1 := by
  have he := ps_sigma h 1
  simpa [ps, add_comm] using he


-- Reducing both Z = Bpq and Y = (B+1)(p+1)(q+1) from a single
-- congruence leaves 27 pairs. A modulus below 10 refutes each pair.
private def Bad (Z Y : ℕ) : Prop := ∃ r : Fin 10, 1 < r.val ∧
  ∀ x y z : Fin r.val, 0 < x.val → 0 < y.val → 0 < z.val →
   ¬(x.val*y.val*z.val ≡ Z [MOD r.val] ∧
     (x.val+1)*(y.val+1)*(z.val+1) ≡ Y [MOD r.val])

private instance (Z Y : ℕ) : Decidable (Bad Z Y) := by
  unfold Bad
  infer_instance

set_option maxHeartbeats 2000000 in
private lemma small_check : ∀ i : Fin 27,
    Bad (3035189921 + 5767168000*i.val) (3038758232 + 5773948152*i.val) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma squares_free {B p q : ℕ} (hb : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (lb : 851 ≤ B) (bp : B < p) (pq : p < q) (size : B*p*q ≤ 153948193764)
    (lo : 2*(M*(B*p*q)) < 12976128000*((B+1)*(p+1)*(q+1)))
    (hi : 12976128000*((B+1)*(p+1)*(q+1)) < 2*(M*(B*p*q))+19) : False := by
  have step {x : ℕ} (h : x.Prime) (l : 851 ≤ x) : 2 ∣ x+1 := by
    have := h.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := this
    omega
  obtain ⟨u,hu⟩ := Nat.mul_dvd_mul (Nat.mul_dvd_mul (step hb lb) (step hp (by omega))) (step hq (by omega))
  unfold M at lo hi
  rw [hu] at lo hi
  have lower : 721743519 * (B*p*q) < 5767168000 * u := by linarith only [lo]
  have upper : 5767168000 * u < 721743519 * (B*p*q) + 2 := by linarith only [hi]
  have ev : 5767168000 * u = 721743519 * (B*p*q) + 1 :=
    le_antisymm (Nat.le_of_lt_succ upper) (Nat.succ_le_of_lt lower)
  have eq : 103809024000 * u = 2*(6495691671*(B*p*q))+18*1 := by linarith only [ev]
  clear lo hi lower upper
  have dv := residue (U:=6495691671) (V:=103809024000) (d:=18) 2731978079 (by decide) eq
  obtain ⟨k,hk⟩ := dv
  cases k with
  | zero => simp at hk
  | succ k =>
    have hZ : B*p*q = 3035189921 + 5767168000*k := by linarith only [hk]
    have hY : (B+1)*(p+1)*(q+1) = 3038758232 + 5773948152*k := by linarith only [ev,hu,hZ]
    have imposs := small_check ⟨k,by linarith only [size,hZ]⟩
    change Bad (3035189921 + 5767168000*k) (3038758232 + 5773948152*k) at imposs
    rw [← hZ,← hY] at imposs
    obtain ⟨r,hr,contra⟩ := imposs
    have pos : 0 < r.val := by omega
    have nd {x : ℕ} (hx : x.Prime) (hl : 851 ≤ x) : 0 < x % r.val := by
      apply Nat.pos_of_ne_zero
      intro e
      rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero e) with h|h <;> omega
    have hmod (x : ℕ) : x % r.val ≡ x [MOD r.val] := Nat.mod_mod _ _
    exact contra ⟨_,Nat.mod_lt B pos⟩ ⟨_,Nat.mod_lt p pos⟩ ⟨_,Nat.mod_lt q pos⟩
      (nd hb lb) (nd hp (by omega)) (nd hq (by omega))
      ⟨((hmod B).mul (hmod p)).mul (hmod q),
        (((hmod B).add_right 1).mul ((hmod p).add_right 1)).mul ((hmod q).add_right 1)⟩

private lemma finish {B p q D : ℕ} (hB : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (lb : 851 ≤ B) (bp : B < p) (pq : p < q)
    (ch : D = 1 ∨ D = 19 ∨ D = 23 ∨ D = 31 ∨ D = 43 ∨ D = 59)
    (bn : M*D*(B*p*q) < 10^21)
    (weird : (M*D*(B*p*q)).Weird)
    (defic : ∀ x ∈ (M*D*(B*p*q)).properDivisors, x.Deficient) : False := by
  have hd : 0 < D ∧ D ≤ 59 := by omega
  have core : 0 < M*D := Nat.mul_pos (by decide) hd.1
  have sz := Nat.mul_le_mul (Nat.mul_le_mul lb (lb.trans bp.le)) (lb.trans (bp.trans pq).le)
  have strict := weak defic (dvd_mul_right (M*D) (B*p*q)) (lt_mul_of_one_lt_right core (by omega))
  have cop {r : ℕ} (hr : r.Prime) (hl : 851 ≤ r) : r.Coprime (M*D) :=
    (copM hr (by omega)).mul_right (hr.coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd hd.1 h; omega))
  have cm := ((cop hB lb).mul_left (cop hp (by omega))).mul_left (cop hq (by omega))
  have cp := (Nat.coprime_primes hB hp).mpr bp.ne
  have cq := ((Nat.coprime_primes hB hq).mpr (bp.trans pq).ne).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)
  have hs : sigma 1 (M*D*(B*p*q)) = sigma 1 (M*D)*((B+1)*(p+1)*(q+1)) := by
    rw [prod_sigma cm.symm, prod_sigma cq, prod_sigma cp,primeSig hB,primeSig hp,primeSig hq]
  have ab : 2*(M*D*(B*p*q)) < sigma 1 (M*D)*((B+1)*(p+1)*(q+1)) := by
    rw [← hs, sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have wide : 2*(M*D*(B*p*q))+19 ≤ sigma 1 (M*D*(B*p*q)) := by
    rw [hs]
    by_contra! hi
    rcases ch with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [mul_one,sigM] at ab hi
      exact squares_free hB hp hq lb bp pq (by unfold M at bn; omega) ab hi
    · have he : sigma 1 (M*19) = 247195238400 := sig 0 1 0 0 0 0
      rw [he] at strict; unfold M at strict; omega
    · have he : sigma 1 (M*23) = 298991616000 := sig 0 0 1 0 0 0
      rw [he] at strict; unfold M at strict; omega
    · have he : sigma 1 (M*31) = 402665472000 := sig 0 0 0 1 0 0
      rw [he] at ab hi; unfold M at ab hi; omega
    · have he : sigma 1 (M*43) = 558268416000 := sig 0 0 0 0 1 0
      rw [he] at ab hi; unfold M at ab hi; omega
    · have he : sigma 1 (M*59) = 765807820800 := sig 0 0 0 0 0 1
      rw [he] at ab hi
      exact tailSmall (by unfold M at bn; omega) ab hi
  have up : sigma 1 (M*D*(B*p*q)) ≤ 2*(M*D*(B*p*q))+5500000000*(D*(B*p*q)) := by
    have f {x : ℕ} (l : 851 ≤ x) : 851*(x+1) ≤ 852*x := by omega
    have rr := Nat.mul_le_mul (Nat.mul_le_mul (f lb) (f (lb.trans bp.le))) (f (lb.trans (bp.trans pq).le))
    have combine := Nat.mul_le_mul strict.le rr
    rw [hs]
    unfold M at *
    linarith only [combine, Nat.zero_le (D*(B*p*q))]
  rw [mul_assoc M] at wide bn weird up
  exact no_gap hB hp (hB.coprime_iff_not_dvd.mp (copM hB (by omega)))
    (hp.coprime_iff_not_dvd.mp (copM hp (by omega))) bp
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) lb bn weird wide up

private def E (b c d e f : ℕ) := 19^b*23^c*31^d*43^e*59^f

private lemma choices {b c d e f : ℕ} (sz : E b c d e f ≤ 249) :
    E b c d e f = 1 ∨ E b c d e f = 19 ∨ E b c d e f = 23 ∨
    E b c d e f = 31 ∨ E b c d e f = 43 ∨ E b c d e f = 59 := by
  have mass : 19^(b+c+d+e+f) ≤ E b c d e f := by
    unfold E
    simp only [pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
      (Nat.pow_le_pow_left (by decide) c)) (Nat.pow_le_pow_left (by decide) d))
      (Nat.pow_le_pow_left (by decide) e)) (Nat.pow_le_pow_left (by decide) f)
  have lim : b+c+d+e+f < 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 19) h
    omega
  have le1 (x : ℕ) (h : x < 2) : x = 0 ∨ x = 1 := by omega
  rcases le1 b (by omega) with rfl|rfl <;> rcases le1 c (by omega) with rfl|rfl <;>
    rcases le1 d (by omega) with rfl|rfl <;> rcases le1 e (by omega) with rfl|rfl <;>
    rcases le1 f (by omega) with rfl|rfl <;> first | omega | decide

set_option maxHeartbeats 1600000 in
private lemma reduce (a b c d e f h i j : ℕ) {B p q : ℕ} (hb : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (l : 61 ≤ B) (bp : B < p) (pq : p < q) :
    let n := M * (3^a * E b c d e f * (B^h*p^i*q^j)) * (B*p*q)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n bn weird defic
  let D := 3^a * E b c d e f * (B^h*p^i*q^j)
  have hB := hb.pos
  have hP := hp.pos
  have hQ := hq.pos
  have pd : 0 < D := by unfold D E; positivity
  have big : 1 < D*(p*q) := by
    have t := Nat.mul_le_mul pd (Nat.mul_le_mul (l.trans bp.le) (l.trans (bp.trans pq).le))
    omega
  have strict := weak defic (a := M*B)
    (by change M*B ∣ M*D*(B*p*q); rw [show M*D*(B*p*q) = M*B*(D*(p*q)) by ring]; exact dvd_mul_right _ _)
    (by change M*B < M*D*(B*p*q); rw [show M*D*(B*p*q) = M*B*(D*(p*q)) by ring];
        exact lt_mul_of_one_lt_right (by unfold M; positivity) big)
  rw [prod_sigma (copM hb l).symm, sigM, primeSig hb] at strict
  have minB : 851 ≤ B := by unfold M at strict; omega
  have Z := Nat.mul_le_mul (Nat.mul_le_mul minB (minB.trans bp.le)) (minB.trans (bp.trans pq).le)
  have mp : 0 < M := by decide
  change M*D*(B*p*q) < 10^21 at bn
  have bound : D ≤ 249 := by
    have ht := Nat.mul_le_mul_left (M*D) Z
    unfold M at ht bn
    omega
  have aa : a = 0 := by
    by_contra hn
    have dv : 3 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hn) _) _
    have lt := Nat.mul_le_mul pd Z
    have hf := weak defic (a := M*3) (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left M dv) _)
      (by change M*3 < M*D*(B*p*q); rw [mul_assoc M]; exact Nat.mul_lt_mul_of_pos_left (by omega) mp)
    have he : sigma 1 (M*3) = 39252787200 := sig 1 0 0 0 0 0
    rw [he] at hf
    unfold M at hf; omega
  have sides : 851^(h+i+j) ≤ B^h*p^i*q^j := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left minB h)
      (Nat.pow_le_pow_left (minB.trans bp.le) i)) (Nat.pow_le_pow_left (minB.trans (bp.trans pq).le) j)
  have none : h+i+j = 0 := by
    by_contra hn
    have ltail := (Nat.le_self_pow hn 851).trans sides
    have lprod := Nat.mul_le_mul (show 1 ≤ 3^a * E b c d e f from by
      change 0 < 3^a * E b c d e f; unfold E; positivity) ltail
    unfold D at bound; omega
  have hh : h = 0 := by omega
  have ii : i = 0 := by omega
  have jj : j = 0 := by omega
  have eq : D = E b c d e f := by simp [D,aa,hh,ii,jj]
  have ch := choices (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (by omega)
  rw [←eq] at ch
  exact finish hb hp hq minB bp pq ch bn weird defic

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

private lemma tail :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,3,false),(7,1,true),(19,1,false),(23,1,false),
        (31,1,false),(43,1,false),(59,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 61) ∧ ys.length = 3 →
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
  obtain ⟨⟨x,r⟩,xs,hx0,h1,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  have h3 : 3 = x := hx0.2.1
  have hr : 3 ≤ r := hx0.2.2.1
  subst x
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  obtain ⟨g,_,h6,rfl⟩ := flexible h5
  obtain ⟨v,_,h7,rfl⟩ := flexible h6
  rw [List.forall₂_nil_left_iff.mp h7]
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pi.ne'
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero qj.ne'
  change 61 ≤ B at lb
  have bp : B < p := by change B+2 ≤ p at lp; omega
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := reduce a u e f g v h w z hB hp hq lb bp pq
  have eq : 3^(a+3)*(7^1*(19^(u+1)*(23^(e+1)*(31^(f+1)*(43^(g+1)*(59^(v+1)*
      (B^(h+1)*(p^(w+1)*q^(z+1))))))))) =
      M*(3^a*E u e f g v*(B^h*p^w*q^z))*(B*p*q) := by unfold M E; ring
  rw [eq]
  exact ret

end CubeThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  exact CubeThree.tail

