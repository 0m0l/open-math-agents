import OMAReductions.R_oeis_a370500_R1_H1_R3

-- Reduction target: https://lefttosolve.com/p/oeis-a370500.R1.H1.R3.H3
-- Credit: @yxchen-leo

/-!
# Products of allowed primes with a prescribed additive weight

This is a reduction of the avoidance step in @TheBeems' #268136.
The two interval idea also appears in the discussion of A370500.
Our alternative proof (desk note 2749803) uses Cauchy-Davenport
for the final adjustment instead of a Goldbach estimate.

Both remaining hypotheses are coarse consequences of Guth and
Maynard, New large value estimates for Dirichlet polynomials,
https://arxiv.org/abs/2405.20552 , Corollaries 1.3 and 1.4.
They are not taken as theorems in this file.

For 2^(10n) <= u < 2^(10n+10), two primes leave a remainder of
size about 2^n. Use allowed large primes to shrink it until the
binary length is between 6t and 10t, for t the integer cube root
of n. Then cover all residues modulo an allowed prime z using
exactly 256t smaller allowed primes. Pad with copies of z.
The cost of this last step is only 2^O(t^2), which fits in the
remaining exponent budget.
-/

namespace AvoidSopfr
open OMA.S_oeis_a370500 Finset
open scoped Pointwise

lemma in_primes {a l p : ℕ} :
    p ∈ ((Ico a (a+l)).filter Nat.Prime) ↔ (a ≤ p ∧ p < a+l) ∧ Nat.Prime p := by
  simp only [mem_filter, mem_Ico]

lemma power {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

lemma sopfr_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sopfr (a*b) = sopfr a + sopfr b := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul ha.ne' hb.ne').sum_eq, List.sum_append]

lemma sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr,Nat.primeFactorsList_prime hp]

lemma growth : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1000000*n^8 ≤ 2^n := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt 8 (r := (2:ℝ)) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hh.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/1000000 by norm_num)))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  change (n:ℝ)^8 / 2^n < 1/1000000 at h
  have e : 1000000 * (n:ℝ)^8 ≤ 2^n := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h
    linarith
  exact_mod_cast e

lemma list_minimum (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) :
    2^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (hp x (by simp)).two_le (ih fun y hy => hp y (by simp [hy]))

lemma forbidden {x n : ℕ} (hx : 0 < x) (hn : 1 ≤ n)
    (hu : x ≤ (2^(10*n+10))^8) : x.primeFactors.card ≤ 200*n := by
  have a := list_minimum x.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)
  rw [Nat.prod_primeFactorsList hx.ne'] at a
  rw [←pow_mul] at hu
  have hle : x.primeFactorsList.length ≤ (10*n+10)*8 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (a.trans hu)
  exact x.primeFactorsList.toFinset_card_le.trans (by omega)

lemma copr {p x : ℕ} (h : p.Prime) (hp : p ∉ x.primeFactors) (hx : 0 < x) :
    p.Coprime x :=
  h.coprime_iff_not_dvd.mpr (fun hd => hp (Nat.mem_primeFactors.mpr ⟨h,hd,hx.ne'⟩))

lemma avoid {a l x : ℕ} (hx : 0 < x) (room : x.primeFactors.card < ((Ico a (a+l)).filter Nat.Prime).card) :
    ∃ p, a ≤ p ∧ p < a+l ∧ p.Prime ∧ p.Coprime x := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  obtain ⟨⟨lo,hi⟩,prime⟩ := in_primes.mp hp
  exact ⟨p,lo,hi,prime,copr prime he hx⟩

lemma sums_build {p x : ℕ} (hp : p.Prime) [NeZero p] (A : Finset ℕ)
    (g : ∀ z ∈ A, z.Prime ∧ z < p ∧ z.Coprime x)
    {S : Finset (ZMod p)} (e : S = A.image (fun n : ℕ => (n : ZMod p))) (hs : S.Nonempty)
    (m : ℕ) :
    ∃ D : Finset (ZMod p), min p (1+m*(S.card-1)) ≤ D.card ∧
      ∀ r ∈ D, ∃ y : ℕ, 0 < y ∧ y.Coprime x ∧ y ≤ p^m ∧ sopfr y ≤ m*p ∧
        (sopfr y : ZMod p) = r := by
  induction m with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro r hr
    simp only [mem_singleton] at hr
    exact ⟨1,by simp [sopfr,hr]⟩
  | succ m ih =>
    obtain ⟨D,hd,ih⟩ := ih
    refine ⟨D+S,?_,?_⟩
    · have hpos := hp.pos
      have hc := card_pos.mpr hs
      have hn : D.Nonempty := card_pos.mp (by omega)
      apply le_trans _ (ZMod.cauchy_davenport hp hn hs)
      rw [Nat.succ_mul]
      omega
    · intro r hm
      obtain ⟨s,hs',t,ht,rfl⟩ := mem_add.mp hm
      rw [e] at ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      obtain ⟨pr,lt,c⟩ := g a ha
      obtain ⟨y,hy,cy,by1,by2,ey⟩ := ih s hs'
      refine ⟨y*a,Nat.mul_pos hy pr.pos,cy.mul_left c,?_,?_,?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul by1 lt.le
      · rw [sopfr_mul hy pr.pos,sopfr_prime pr,Nat.succ_mul]
        exact Nat.add_le_add by2 lt.le
      · rw [sopfr_mul hy pr.pos,sopfr_prime pr,Nat.cast_add,ey]

lemma times_prime {p : ℕ} (hp : p.Prime) (d : ℕ) : sopfr (p^d) = d*p := by
  induction d with
  | zero => simp [sopfr]
  | succ d ih =>
    rw [pow_succ, sopfr_mul (pow_pos hp.pos d) hp.pos, ih, sopfr_prime hp,Nat.succ_mul]

lemma pad {p x m n k : ℕ} (hp : p.Prime) (cp : p.Coprime x) (A : Finset ℕ)
    (ha : ∀ z ∈ A, z.Prime ∧ z < p ∧ z.Coprime x)
    (room : p ≤ m*(A.card-1)) (low : m*p ≤ n) (high : n ≤ k*p) :
    ∃ y : ℕ, 0 < y ∧ y.Coprime x ∧ y ≤ p^(m+k) ∧ sopfr y = n := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) := A.image (fun a : ℕ => (a : ZMod p))
  have cs : S.card = A.card := by
    apply card_image_iff.mpr
    intro a h b g e
    have eq := congrArg ZMod.val e
    change (a : ZMod p).val = (b : ZMod p).val at eq
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (ha a h).2.1,
      Nat.mod_eq_of_lt (ha b g).2.1] at eq
  have ps := hp.pos
  have hs : S.Nonempty := by
    apply card_pos.mp
    rw [cs]
    by_contra! z
    rw [show A.card-1=0 by omega,mul_zero] at room
    omega
  obtain ⟨D,bd,rp⟩ := sums_build hp A ha (S:=S) rfl hs m
  have allD : D = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]
    rw [cs] at bd
    omega
  obtain ⟨y,hy,cy,by1,by2,ey⟩ := rp (n:ZMod p) (by simp [allD])
  have le : sopfr y ≤ n := by2.trans low
  have dvd := (Nat.modEq_iff_dvd' le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp ey)
  obtain ⟨d,hd⟩ := dvd
  have dk : d ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ ps
    rw [←hd,Nat.mul_comm p k]
    omega
  refine ⟨y*p^d,Nat.mul_pos hy (pow_pos ps d),cy.mul_left (cp.pow_left d),?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul by1 (Nat.pow_le_pow_right ps dk)
  · rw [sopfr_mul hy (pow_pos ps d),times_prime hp,Nat.mul_comm d p]
    omega

lemma rich_of_uniform {x t : ℕ} (ht : 1 ≤ t) (hu :
    (∀ m : ℕ, t ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) → l ≤ 32*m*((Ico a (a+l)).filter Nat.Prime).card))
    (growth' : ∀ m : ℕ, t ≤ m → 1000000*m^8 ≤ 2^m)
    (h : x.primeFactors.card ≤ 1600*t^3) :
    (∀ m : ℕ, t ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) →
    l ≤ 64*m*((((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1)) := by
  intro m mt a l low ha hi hh
  have hm : 1 ≤ m := by omega
  have e := hu m mt a l low ha hi hh
  have f : 64*m*(x.primeFactors.card+1) ≤ l := by
    have t3 := Nat.pow_le_pow_left mt 3
    have m4 := Nat.pow_le_pow_right hm (show 4 ≤ (8:ℕ) by decide)
    have m1 := Nat.pow_le_pow_right hm (show 1 ≤ (8:ℕ) by decide)
    rw [pow_one] at m1
    calc
      _ ≤ 64*m*(1600*m^3+1) := Nat.mul_le_mul_left _ (by omega)
      _ = 102400*m^4 + 64*m := by ring
      _ ≤ 1000000*m^8 := by omega
      _ ≤ 2^m := growth' m mt
      _ ≤ 2^(3*m) := power (by omega)
      _ ≤ l := low
  have sub := Finset.card_sdiff_add_card_inter ((Ico a (a+l)).filter Nat.Prime) x.primeFactors
  have sub2 : (((Ico a (a+l)).filter Nat.Prime) ∩ x.primeFactors).card ≤ x.primeFactors.card :=
    Finset.card_le_card Finset.inter_subset_right
  have count : ((Ico a (a+l)).filter Nat.Prime).card ≤
      (((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card - 1 + (x.primeFactors.card + 1) := by omega
  have z := Nat.mul_le_mul_left (64*m) count
  rw [Nat.mul_add] at z
  linarith

lemma pick {x a l m : ℕ} (hx : 0 < x) (hl : 0 < l)
    (h : l ≤ 64*m*((((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1)) :
    ∃ p : ℕ, a ≤ p ∧ p < a+l ∧ p.Prime ∧ p.Coprime x := by
  have pos : 0 < (((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card := by
    by_contra! z
    rw [show (((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1=0 by omega,mul_zero] at h
    omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨ph,out⟩ := mem_sdiff.mp hp
  obtain ⟨⟨lo,hi⟩,pr⟩ := in_primes.mp ph
  exact ⟨p,lo,hi,pr,copr pr out hx⟩

lemma terminal {t x R : ℕ} (ht : 1 ≤ t) (hx : 0 < x) (hr :
    (∀ m : ℕ, t ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) →
    l ≤ 64*m*((((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1)))
    (grow : 1000000*t^8 ≤ 2^t) (lo : 2^(6*t) ≤ R) (hi : R < 2^(10*t)) :
    ∃ y : ℕ, 0 < y ∧ y.Coprime x ∧ y ≤ 2^(24000*t^2) ∧ sopfr y = R := by
  let L := R / (2048*t)
  have hp : 0 < 2048*t := by omega
  have Llow : 2^(3*t) ≤ L := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have t8 := Nat.pow_le_pow_right ht (show 1 ≤ (8:ℕ) by decide)
    rw [pow_one] at t8
    have m : 2048*t ≤ 2^(3*t) := le_trans (show 2048*t ≤ 2^t by omega) (power (by omega))
    calc
      _ ≤ 2^(3*t) * 2^(3*t) := Nat.mul_le_mul_left _ m
      _ = 2^(6*t) := by rw [←pow_add]; congr 1; omega
      _ ≤ R := lo
  have pl : 0 < L := lt_of_lt_of_le (by positivity) Llow
  have n1 : 2048*t*L ≤ R := Nat.mul_div_le _ _
  have n2 : R < 2048*t*(L+1) := Nat.lt_mul_div_succ _ hp
  have big : 3*L ≤ R := le_trans (Nat.mul_le_mul_right L (by omega : 3 ≤ 2048*t)) n1
  have bound := power (show 10*t ≤ 10*t+12 by omega)
  have small := hr t le_rfl L L Llow le_rfl (by omega) (Or.inl (by omega))
  have large := hr t le_rfl (2*L) L Llow (by omega) (by omega) (Or.inl le_rfl)
  obtain ⟨p,z1,z2,pr,cop⟩ := pick hx pl large
  let A := ((Ico L (L+L)).filter Nat.Prime) \ x.primeFactors
  have ha : ∀ a ∈ A, a.Prime ∧ a < p ∧ a.Coprime x := by
    intro a ma
    obtain ⟨m,out⟩ := mem_sdiff.mp ma
    obtain ⟨⟨_,lt⟩,prime⟩ := in_primes.mp m
    exact ⟨prime,by omega,copr prime out hx⟩
  have room : p ≤ (256*t) * (A.card-1) := by
    change L ≤ 64*t*(A.card-1) at small
    linarith
  have v1 : 256*t*p ≤ R := by nlinarith
  have v2 : R ≤ 2048*t*p := by nlinarith
  obtain ⟨y,y1,y2,y3,y4⟩ := pad pr cop A ha room v1 v2
  refine ⟨y,y1,y2,y3.trans ?_,y4⟩
  calc
    _ ≤ (2^(10*t))^(256*t+2048*t) := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^(24000*t^2) := by rw [←pow_mul]; apply power; nlinarith [sq_nonneg t]

lemma decade {R t : ℕ} (h : 2^(10*t) ≤ R) :
    ∃ m : ℕ, t ≤ m ∧ 2^(10*m) ≤ R ∧ R < 2^(10*m+10) := by
  have pos : 0 < R := lt_of_lt_of_le (by positivity) h
  let k := Nat.log 2 R
  have hl : 2^k ≤ R := Nat.pow_log_le_self _ pos.ne'
  have hu : R < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have htk : 10*t ≤ k := by
    by_contra! small
    have := power (show k+1 ≤ 10*t by omega)
    omega
  exact ⟨k/10,by omega, le_trans (power (by omega)) hl,
    lt_of_lt_of_le hu (power (by omega))⟩

/-- Repeatedly use one allowed large prime until the remainder is
in the Cauchy-Davenport range. The cost is at most cubic. -/
theorem tail {t x : ℕ} (ht : 2 ≤ t) (hx : 0 < x) (hr :
    (∀ m : ℕ, t ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) →
    l ≤ 64*m*((((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1)))
    (grow : 1000000*t^8 ≤ 2^t) (R : ℕ) (lo : 2^(6*t) ≤ R) :
    ∃ y : ℕ, 0 < y ∧ y.Coprime x ∧ y ≤ R^3 * 2^(24000*t^2) ∧ sopfr y = R := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    have rp : 0 < R := lt_of_lt_of_le (by positivity) lo
    by_cases hi : R < 2^(10*t)
    · obtain ⟨y,a,b,c,d⟩ := terminal (by omega) hx hr grow lo hi
      exact ⟨y,a,b,c.trans (Nat.le_mul_of_pos_left _ (by positivity)),d⟩
    obtain ⟨m,hm,ml,mu⟩ := decade (le_of_not_gt hi)
    let L : ℕ := 2^(6*m)
    have pl : 0 < L := by unfold L; positivity
    have rr : 4*L ≤ R := calc
      _ = 2^(2+6*m) := by rw [pow_add]; rfl
      _ ≤ 2^(10*m) := power (by omega)
      _ ≤ R := ml
    have bound := power (show 10*m+10 ≤ 10*m+12 by omega)
    have h1 : 2^(3*m) ≤ L := power (by omega)
    obtain ⟨p,a,b,c,d⟩ :=
      pick hx pl (hr m hm (R-2*L) L h1 (by omega) (by omega) (Or.inr le_rfl))
    have cut : 2^(6*t) ≤ R-p := (power (show 6*t ≤ 6*m by omega)).trans
      (show L ≤ R-p by omega)
    obtain ⟨y,hp,hc,hy,hs⟩ := ih (R-p) (by omega) cut
    refine ⟨p*y,Nat.mul_pos c.pos hp,d.mul_left hc,?_,?_⟩
    · have size : (R-p)^3 ≤ R^2 := calc
        _ ≤ (2^(1+6*m))^3 := by
          apply Nat.pow_le_pow_left
          rw [pow_add,pow_one]
          change R-p ≤ 2*L
          omega
        _ ≤ (2^(10*m))^2 := by rw [←pow_mul,←pow_mul]; apply power; omega
        _ ≤ R^2 := Nat.pow_le_pow_left ml _
      calc
        _ ≤ p * ((R-p)^3 * 2^(24000*t^2)) := Nat.mul_le_mul_left _ hy
        _ ≤ R * (R^2 * 2^(24000*t^2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ size)
        _ = R^3 * 2^(24000*t^2) := by ring
    · rw [sopfr_mul c.pos hp,sopfr_prime c,hs]
      omega

/-- Choose the first two prime factors. The first leaves one of many
possible starting points, so that the exceptional h can all be avoided. -/
theorem front {x n u : ℕ} (hn : 2 ≤ n) (hx : 0 < x)
    (few : x.primeFactors.card ≤ 200*n)
    (rich :
    (∀ m : ℕ, n ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) →
    l ≤ 64*m*((((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1))) (avg :
    (∀ m : ℕ, n ≤ m → 128*m*((Ioc (2^(6*m)) (2*2^(6*m))).filter
        (fun a : ℕ => ((Ico a (a+2^m)).filter Nat.Prime).card ≤ 1000*m)).card ≤ 2^(6*m)))
    (lo : 2^(10*n) ≤ u) (hi : u < 2^(10*n+10)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p.Coprime x ∧ q.Coprime x ∧
      u ≤ p ∧ p ≤ 2*u ∧ q ≤ 3*2^(6*n) ∧
      p+q+2^n ≤ 2*u ∧ 2*u ≤ p+q+2*2^n := by
  let X : ℕ := 2^(6*n)
  let Y : ℕ := 2^n
  let a := 2*u-2*X-2*Y
  let D := ((Ico a (a+X)).filter Nat.Prime) \ x.primeFactors
  have py : 0 < Y := by unfold Y; positivity
  have yx : Y ≤ X := power (by omega)
  have hx4 : 4*X ≤ u := calc
    _ = 2^(2+6*n) := by rw [pow_add]; rfl
    _ ≤ 2^(10*n) := power (by omega)
    _ ≤ u := lo
  have ub : 2*u ≤ 2^(10*n+12) := calc
    _ ≤ 2*2^(10*n+10) := Nat.mul_le_mul_left _ hi.le
    _ = 2^(1+(10*n+10)) := by rw [pow_add 2 1,pow_one]
    _ ≤ _ := power (by omega)
  have al : u ≤ a := by unfold a; omega
  have au : a ≤ 2*u := by unfold a; omega
  have dn : X ≤ 64*n*(D.card-1) :=
    rich n le_rfl a X (power (by omega)) (by omega) (au.trans ub) (Or.inr le_rfl)
  have big : ((Ioc (2^(6*n)) (2*2^(6*n))).filter
        (fun a : ℕ => ((Ico a (a+2^n)).filter Nat.Prime).card ≤ 1000*n)).card < D.card := by
    have nn : 128*n*((Ioc (2^(6*n)) (2*2^(6*n))).filter
        (fun a : ℕ => ((Ico a (a+2^n)).filter Nat.Prime).card ≤ 1000*n)).card ≤ X := avg n le_rfl
    by_contra! z
    have z1 := Nat.mul_le_mul_left (64*n) (show D.card-1 ≤ ((Ioc (2^(6*n)) (2*2^(6*n))).filter
        (fun a : ℕ => ((Ico a (a+2^n)).filter Nat.Prime).card ≤ 1000*n)).card by omega)
    linarith
  let f (p : ℕ) := 2*u-p-2*Y
  have good (p : ℕ) (h : p ∈ D) :
      u ≤ p ∧ p ≤ 2*u ∧ X < f p ∧ f p ≤ 2*X ∧ p+f p+2*Y=2*u := by
    have ht := (in_primes.mp (mem_sdiff.mp h).1).1
    dsimp [f]
    dsimp [a] at ht
    omega
  have cd : (D.image f).card = D.card := by
    apply card_image_iff.mpr
    intro v hv w hw e
    have a1 := good v hv
    have a2 := good w hw
    omega
  rw [←cd] at big
  obtain ⟨h,hin,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card big
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hin
  obtain ⟨l1,l2,l3,l4,l5⟩ := good p hp
  obtain ⟨mp,op⟩ := mem_sdiff.mp hp
  have pp := (in_primes.mp mp).2
  have cnt : 1000*n < ((Ico (f p) ((f p)+Y)).filter Nat.Prime).card := by
    by_contra! small
    exact hout (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l3,l4⟩,small⟩)
  obtain ⟨q,hq1,hq2,pr,cop⟩ :=
    avoid (a:=f p) (l:=Y) hx (lt_of_le_of_lt (by omega) cnt)
  change q < f p + Y at hq2
  exact ⟨p,q,pp,pr,copr pp op hx,cop,l1,l2,show q ≤ 3*X by omega,
    show p+q+Y ≤ 2*u by omega,show 2*u ≤ p+q+2*Y by omega⟩

lemma scale {n t : ℕ} (ht : 1 ≤ t) (hn : t^3 ≤ n) :
    ∃ m : ℕ, t ≤ m ∧ m^3 ≤ n ∧ n ≤ 8*m^3 := by
  have t3 : t ≤ t^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ (3:ℕ) by decide)
  let m := Nat.findGreatest (fun k => k^3 ≤ n) n
  have mt : t ≤ m := Nat.le_findGreatest (t3.trans hn) hn
  have mp : m^3 ≤ n := Nat.findGreatest_spec (P := fun k => k^3 ≤ n) (t3.trans hn) hn
  have nt : n < (m+1)^3 := by
    by_contra! z
    have z' : m+1 ≤ (m+1)^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < m+1)
        (show 1 ≤ (3:ℕ) by decide)
    exact Nat.findGreatest_is_greatest (P := fun k => k^3 ≤ n) (show m < m+1 by omega)
      (z'.trans z) z
  refine ⟨m,mt,mp,nt.le.trans ?_⟩
  simpa only [mul_pow,show (2:ℕ)^3 = 8 by decide] using
    Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) 3

theorem assemble (uni :
    ∃ N : ℕ, (∀ m : ℕ, N ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) → l ≤ 32*m*((Ico a (a+l)).filter Nat.Prime).card)) (avg :
    ∃ N : ℕ, (∀ m : ℕ, N ≤ m → 128*m*((Ioc (2^(6*m)) (2*2^(6*m))).filter
        (fun a : ℕ => ((Ico a (a+2^m)).filter Nat.Prime).card ≤ 1000*m)).card ≤ 2^(6*m))) :
    OMA.R_oeis_a370500_R1_H1_R3.H3 := by
  obtain ⟨N,hN⟩ := uni
  obtain ⟨M,hM⟩ := avg
  obtain ⟨K,hK⟩ := growth
  let L := N + M + K + 25000
  have hL : 25000 ≤ L := by unfold L; omega
  refine ⟨2^(10*(L^3)),?_⟩
  intro u hu x hx hu8
  obtain ⟨n,nn,lo,hi⟩ := decade hu
  obtain ⟨t,ht,tn,nt⟩ := scale (by omega) nn
  have t1 : t ≤ t^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t)
      (show 1 ≤ (3:ℕ) by decide)
  have nt1 : N ≤ t ∧ M ≤ n ∧ K ≤ t := by unfold L at ht; omega
  have grow : ∀ m, t ≤ m → 1000000*m^8 ≤ 2^m := fun m h => hK m (by omega)
  have few : x.primeFactors.card ≤ 200*n :=
    forbidden hx (by omega) (hu8.trans (Nat.pow_le_pow_left hi.le _))
  have rich :
    (∀ m : ℕ, t ≤ m → ∀ a l : ℕ, 2^(3*m) ≤ l → l ≤ a → a ≤ 2^(10*m+12) →
    (a ≤ 2*l ∨ 2^(6*m) ≤ l) →
    l ≤ 64*m*((((Ico a (a+l)).filter Nat.Prime) \ x.primeFactors).card-1)) := rich_of_uniform (by omega)
    (fun m hm => hN m (by omega)) grow (by omega)
  obtain ⟨p,q,pp,qp,pc,qc,pu,ph,qh,low,high⟩ :=
    front (by omega : 2 ≤ n) hx few (fun m hm => rich m (by omega))
      (fun m hm => hM m (by omega)) lo hi
  let R := 2*u-p-q
  have slack : 24000*t^2+6 ≤ n := by
    have h1 : 25000*t^2 ≤ t^3 := by
      rw [show t^3 = t*t^2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : t ≤ t^2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t)
        (show 1 ≤ (2:ℕ) by decide)
    omega
  have small : 2^(6*t) ≤ R := by
    have z := Nat.pow_le_pow_right (by omega : 0 < t) (show 1 ≤ (2:ℕ) by decide)
    rw [pow_one] at z
    exact (power (show 6*t ≤ n by omega)).trans (show 2^n ≤ R by unfold R; omega)
  obtain ⟨y,yp,yc,yb,ys⟩ := tail (by omega : 2 ≤ t) hx rich (grow t le_rfl) R small
  refine ⟨p*q*y,?_,?_,?_,(pc.mul_left qc).mul_left yc⟩
  · exact pu.trans ((Nat.le_mul_of_pos_right _ qp.pos).trans (Nat.le_mul_of_pos_right _ yp))
  · have pt : R ≤ 2*2^n := by unfold R; omega
    calc
      _ ≤ (2*u)*(3*2^(6*n))*((2*2^n)^3 * 2^(24000*t^2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul ph qh)
          (yb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pt _)))
      _ = u * (48 * (2^(6*n) * (2^n)^3 * 2^(24000*t^2))) := by ring
      _ ≤ u * (2^6 * (2^(6*n) * (2^n)^3 * 2^(24000*t^2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      _ = u * 2^(6+(6*n+n*3+24000*t^2)) := by rw [←pow_mul,←pow_add,←pow_add,←pow_add]
      _ ≤ u * 2^(10*n) := Nat.mul_le_mul_left _ (power (by omega))
      _ ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_left _ lo
  · rw [sopfr_mul (Nat.mul_pos pp.pos qp.pos) yp, sopfr_mul pp.pos qp.pos, sopfr_prime pp,
      sopfr_prime qp,ys]
    unfold R
    omega

end AvoidSopfr

namespace OMA.R_oeis_a370500_R1_H1_R3_H3_R1

open Finset

/-- A uniform prime count. The long case uses a fixed fraction of the
starting point. The short case has length at least a constant times a^(3/5). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a l : ℕ, 2^(3*n) ≤ l → l ≤ a → a ≤ 2^(10*n+12) →
    (a ≤ 2*l ∨ 2^(6*n) ≤ l) →
    l ≤ 32*n*((Ico a (a+l)).filter Nat.Prime).card

/-- An exceptional set bound for intervals of relative exponent 1/6. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    128*n*((Ioc (2^(6*n)) (2*2^(6*n))).filter
      (fun a : ℕ => ((Ico a (a+2^n)).filter Nat.Prime).card ≤ 1000*n)).card ≤ 2^(6*n)

theorem main : H1 → H2 → OMA.R_oeis_a370500_R1_H1_R3.H3 := by
  exact AvoidSopfr.assemble

end OMA.R_oeis_a370500_R1_H1_R3_H3_R1
