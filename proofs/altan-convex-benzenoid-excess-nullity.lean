import OMAStatements.S_altan_convex_benzenoid_excess_nullity

namespace OMA.S_altan_convex_benzenoid_excess_nullity

open Finset

/- The prime interval estimate. All the estimates on factorial ratios are
   cross-multiplied, so that the whole argument takes place in ℕ. -/
namespace Interval

def topF (h : ℕ) : ℕ := (30 * h).factorial * h.factorial
def botF (h : ℕ) : ℕ := (15 * h).factorial * (10 * h).factorial * (6 * h).factorial

theorem topPos (h : ℕ) : 0 < topF h := by
  unfold topF
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem botPos (h : ℕ) : 0 < botF h := by
  unfold botF
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

set_option maxHeartbeats 3000000 in
theorem residue (w : ℕ) :
    w / 2 + w / 3 + w / 5 ≤ w + w / 30 ∧
    w + w / 30 ≤ w / 2 + w / 3 + w / 5 + 1 := by
  obtain ⟨q,r,hr,hw⟩ : ∃ q r : ℕ, r < 30 ∧ w = 30 * q + r :=
    ⟨w / 30, w % 30, Nat.mod_lt _ (by decide), by omega⟩
  subst w
  have part (l m : ℕ) (hl : 0 < l) (he : l*m=30) :
      (30*q+r)/l = m*q+r/l := by
    have ha : 30*q+r = r+l*(m*q) := by rw [← mul_assoc, he, add_comm]
    rw [ha, Nat.add_mul_div_left _ _ hl, add_comm]
  rw [part 2 15 (by decide) (by decide), part 3 10 (by decide) (by decide),
    part 5 6 (by decide) (by decide), part 30 1 (by decide) (by decide)]
  interval_cases r <;> norm_num <;> omega

set_option maxHeartbeats 900000 in
theorem floors (h k : ℕ) :
    (15*h)/k + (10*h)/k + (6*h)/k ≤ (30*h)/k + h/k ∧
    (30*h)/k + h/k ≤ (15*h)/k + (10*h)/k + (6*h)/k + 1 ∧
    (5*h < k → k ≤ 30*h → (15*h)/k + (10*h)/k + (6*h)/k + 1 ≤ (30*h)/k + h/k) := by
  have divs (l r : ℕ) (hl : 0 < l) (he : l*r = 30) :
      (30*h)/k/l = (r*h)/k := by
    rw [Nat.div_div_eq_div_mul, mul_comm k l, ← he, mul_assoc,
      Nat.mul_div_mul_left _ _ hl]
  have e2 := divs 2 15 (by decide) (by decide)
  have e3 := divs 3 10 (by decide) (by decide)
  have e5 := divs 5 6 (by decide) (by decide)
  have e30 := divs 30 1 (by decide) (by decide)
  rw [one_mul] at e30
  rw [← e2, ← e3, ← e5, ← e30]
  refine ⟨(residue _).1, (residue _).2, ?_⟩
  intro hlo hhi
  have hk : 0 < k := by omega
  have lo : 1 ≤ 30*h/k := (Nat.le_div_iff_mul_le hk).2 (by simpa using hhi)
  have hi : 30*h/k < 6 := (Nat.div_lt_iff_lt_mul hk).2 (by omega)
  generalize 30*h/k = w at lo hi ⊢
  interval_cases w <;> decide

theorem topCount {p : ℕ} (hp : p.Prime) (h l : ℕ) (hl : Nat.log p (30*h) < l) :
    (topF h).factorization p =
      (∑ i ∈ Ico 1 l, (30*h) / p^i) + (∑ i ∈ Ico 1 l, h / p^i) := by
  have hl' : Nat.log p h < l := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hl
  rw [topF, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Nat.factorization_factorial hp hl, Nat.factorization_factorial hp hl']

theorem botCount {p : ℕ} (hp : p.Prime) (h l : ℕ) (hl : Nat.log p (30*h) < l) :
    (botF h).factorization p =
      (∑ i ∈ Ico 1 l, (15*h) / p^i) + (∑ i ∈ Ico 1 l, (10*h) / p^i) +
      ∑ i ∈ Ico 1 l, (6*h) / p^i := by
  have h15 : Nat.log p (15*h) < l := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hl
  have h10 : Nat.log p (10*h) < l := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hl
  have h6 : Nat.log p (6*h) < l := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hl
  rw [botF, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Finsupp.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Nat.factorization_factorial hp h15, Nat.factorization_factorial hp h10,
    Nat.factorization_factorial hp h6]

set_option maxHeartbeats 900000 in
theorem counts {p : ℕ} (hp : p.Prime) (h : ℕ) :
    (botF h).factorization p ≤ (topF h).factorization p ∧
    (topF h).factorization p ≤ (botF h).factorization p + Nat.log p (30*h) := by
  let l := Nat.log p (30*h)
  have card : (∑ _i ∈ Ico 1 (l+1), (1 : ℕ)) = l := by simp
  rw [topCount hp h (l+1) (Nat.lt_succ_self _), botCount hp h (l+1) (Nat.lt_succ_self _)]
  simp only [← sum_add_distrib]
  constructor
  · exact sum_le_sum fun i _ => (floors h (p^i)).1
  · calc
      _ ≤ ∑ i ∈ Ico 1 (l+1), ((15*h)/p^i + (10*h)/p^i + (6*h)/p^i + 1) :=
        sum_le_sum fun i _ => (floors h (p^i)).2.1
      _ = _ := by rw [sum_add_distrib, card]

theorem occupied {p : ℕ} (hp : p.Prime) (h : ℕ)
    (lo : 5*h < p) (hi : p ≤ 30*h) (sq : 30*h < p^2) :
    (botF h).factorization p + 1 ≤ (topF h).factorization p := by
  have hl : Nat.log p (30*h) < 2 := Nat.log_lt_of_lt_pow' (by decide) sq
  rw [topCount hp h 2 hl, botCount hp h 2 hl]
  simpa only [show Ico (1 : ℕ) 2 = {1} from Nat.Ico_succ_singleton 1, sum_singleton, pow_one]
    using (floors h p).2.2 lo hi

def smallPart (m : ℕ) : ℕ := ∏ p ∈ Icc 1 m.sqrt, p ^ Nat.log p m

theorem smallPos (m : ℕ) : 0 < smallPart m := by
  unfold smallPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (mem_Icc.mp hp).1 _

theorem smallBound {m : ℕ} (hm : 0 < m) : smallPart m ≤ m ^ m.sqrt := by
  calc
    smallPart m ≤ ∏ _p ∈ Icc 1 m.sqrt, m :=
      by
        unfold smallPart
        exact Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hm.ne'
    _ = m ^ m.sqrt := by simp

theorem smallCount {m p : ℕ} (hp : p.Prime) (h : p ≤ m.sqrt) :
    Nat.log p m ≤ (smallPart m).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (smallPos m).ne').mp
  unfold smallPart
  exact Finset.dvd_prod_of_mem (fun r => r ^ Nat.log r m) (mem_Icc.mpr ⟨hp.one_lt.le, h⟩)


set_option maxHeartbeats 1800000 in
theorem upper {u v q : ℕ} (hv : v ≤ u) (hu : 0 < u) (hq : 0 < q)
    (hgap : ∀ p : ℕ, p.Prime → 30*v < p → p ≤ 30*u → p = q) :
    topF u * botF v ≤ topF v * botF u * smallPart (30*u) * primorial (5*v) * q := by
  have hn : topF u * botF v ≠ 0 := (Nat.mul_pos (topPos u) (botPos v)).ne'
  have h1 := Nat.mul_pos (topPos v) (botPos u)
  have h2 := Nat.mul_pos h1 (smallPos (30*u))
  have h3 := Nat.mul_pos h2 (primorial_pos (5*v))
  have h4 := Nat.mul_pos h3 hq
  apply Nat.le_of_dvd h4
  apply (Nat.factorization_le_iff_dvd hn h4.ne').mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (topPos u).ne' (botPos v).ne', Finsupp.add_apply,
      Nat.factorization_mul h3.ne' hq.ne', Finsupp.add_apply,
      Nat.factorization_mul h2.ne' (primorial_pos (5*v)).ne', Finsupp.add_apply,
      Nat.factorization_mul h1.ne' (smallPos (30*u)).ne', Finsupp.add_apply,
      Nat.factorization_mul (topPos v).ne' (botPos u).ne', Finsupp.add_apply]
    have high := (counts hp u).2
    have low := (counts hp v).1
    by_cases hsmall : p ≤ (30*u).sqrt
    · have := smallCount hp hsmall
      omega
    have sq := Nat.sqrt_lt'.mp (lt_of_not_ge hsmall)
    have hl : Nat.log p (30*u) < 2 := Nat.log_lt_of_lt_pow' (by decide) sq
    by_cases hleft : p ≤ 5*v
    · have hc := (hp.dvd_iff_one_le_factorization (primorial_pos (5*v)).ne').mp
        (hp.dvd_primorial_iff.mpr hleft)
      omega
    by_cases hmid : p ≤ 30*v
    · have := occupied hp v (by omega) hmid (by omega)
      omega
    by_cases hright : p ≤ 30*u
    · have he := hgap p hp (by omega) hright
      have hc := (hp.dvd_iff_one_le_factorization hq.ne').mp (dvd_of_eq he)
      omega
    · have he : Nat.log p (30*u) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem lowerFactor (h r : ℕ) :
    (r*h).factorial * (r*h)^r ≤ (r*(h+1)).factorial := by
  rw [mul_add, mul_one, ← Nat.factorial_mul_ascFactorial]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.le_succ (r*h)) r).trans (Nat.pow_succ_le_ascFactorial _ _)

theorem upperFactor (h r : ℕ) :
    (r*(h+1)).factorial ≤ (r*h).factorial * (r*(h+1))^r := by
  rw [mul_add, mul_one, ← Nat.factorial_mul_ascFactorial]
  exact Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)

set_option maxHeartbeats 900000 in
theorem topStep (h : ℕ) :
    topF h * (30^30 * h^31) ≤ topF (h+1) := by
  have h1 := lowerFactor h 30
  have h2 : h.factorial * h ≤ (h+1).factorial := by simpa using lowerFactor h 1
  unfold topF
  calc
    _ = (30*h).factorial * (30*h)^30 * (h.factorial * h) := by
        rw [mul_pow]
        ring
    _ ≤ _ := Nat.mul_le_mul h1 h2

def cDen : ℕ := 15^15 * 10^10 * 6^6

set_option maxHeartbeats 900000 in
theorem botStep (h : ℕ) :
    botF (h+1) ≤ botF h * (cDen * (h+1)^31) := by
  unfold botF cDen
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (upperFactor h 15) (upperFactor h 10))
      (upperFactor h 6)
    _ = _ := by
      rw [mul_pow 15, mul_pow 10, mul_pow 6]
      generalize h + 1 = k
      ring

set_option maxHeartbeats 900000 in
theorem numerical {h : ℕ} (hh : 32 ≤ h) :
    2^38 * (cDen * (h+1)^31) ≤ 30^30 * h^31 := by
  have h0 : 2^38 * cDen * 33^31 ≤ 30^30 * 32^31 := by
    unfold cDen
    norm_num
  have hs := Nat.pow_le_pow_left (show 32*(h+1) ≤ 33*h by omega) 31
  rw [mul_pow, mul_pow] at hs
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (show 0 < 32 by decide) 31)
  calc
    _ = 2^38 * cDen * (32^31 * (h+1)^31) := by ring
    _ ≤ 2^38 * cDen * (33^31 * h^31) := Nat.mul_le_mul_left _ hs
    _ = 2^38 * cDen * 33^31 * h^31 := by ring
    _ ≤ 30^30 * 32^31 * h^31 := Nat.mul_le_mul_right _ h0
    _ = _ := by ring

theorem ratioStep {h : ℕ} (hh : 32 ≤ h) :
    2^38 * topF h * botF (h+1) ≤ topF (h+1) * botF h := by
  calc
    _ ≤ 2^38 * topF h * (botF h * (cDen * (h+1)^31)) := Nat.mul_le_mul_left _ (botStep h)
    _ = topF h * (2^38 * (cDen * (h+1)^31)) * botF h := by ring
    _ ≤ topF h * (30^30 * h^31) * botF h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (numerical hh))
    _ ≤ _ := Nat.mul_le_mul_right _ (topStep h)

set_option maxHeartbeats 900000 in
theorem ratio {u v : ℕ} (h : v ≤ u) (hv : 32 ≤ v) :
    2^(38*(u-v)) * (topF v * botF u) ≤ topF u * botF v := by
  induction u, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have eq : 38*(n+1-v) = 38*(n-v)+38 := by omega
    rw [eq, pow_add]
    refine Nat.le_of_mul_le_mul_left ?_ (botPos n)
    calc
      _ = (2^(38*(n-v)) * (topF v * botF n)) * (2^38 * botF (n+1)) := by ac_rfl
      _ ≤ (topF n * botF v) * (2^38 * botF (n+1)) := Nat.mul_le_mul_right _ ih
      _ = (2^38 * topF n * botF (n+1)) * botF v := by ac_rfl
      _ ≤ (topF (n+1) * botF n) * botF v :=
        Nat.mul_le_mul_right _ (ratioStep (hv.trans hn))
      _ = _ := by ac_rfl

set_option maxHeartbeats 900000 in
theorem forty {k : ℕ} (hk : 512 ≤ k) : k^40 ≤ 2^(k-2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    calc
      (512 : ℕ)^40 = (2^9)^40 := by norm_num
      _ = 2^(9*40) := (pow_mul 2 9 40).symm
      _ ≤ 2^(512-2) := Nat.pow_le_pow_right (by decide) (by omega)
  | succ n hn ih =>
    have ha := Nat.pow_le_pow_left (show 512*(n+1) ≤ 513*n by omega) 40
    rw [mul_pow, mul_pow] at ha
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (show 0 < 512 by decide) 40)
    calc
      _ ≤ 513^40 * n^40 := ha
      _ ≤ (2*512^40) * 2^(n-2) := Nat.mul_le_mul (by norm_num) ih
      _ = _ := by rw [show n+1-2 = n-2+1 by omega, pow_succ (2:ℕ) (n-2)]; ring

set_option maxHeartbeats 1800000 in
theorem powerBound (t : ℕ) (ht : 2200 ≤ t) :
    (120*t)^((120*t).sqrt+1) ≤ 2^(6*t) := by
  let k := (120*t).sqrt+1
  have hs : 512 ≤ (120*t).sqrt :=
    Nat.le_sqrt'.mpr (by rw [show (512:ℕ)^2=262144 by decide]; omega)
  have hsq : (120*t) < k^2 := Nat.lt_succ_sqrt' _
  have hdeg : (k-2)*k ≤ 120*t := by
    have h := Nat.sqrt_le' (120*t)
    have hk : k-2+2=k := by unfold k; omega
    have he : k-2+1 = (120*t).sqrt := by unfold k; omega
    have heq : (k-2)*k+1 = (120*t).sqrt^2 := by
      calc
        _ = (k-2)*(k-2+2)+1 := by rw [hk]
        _ = (k-2+1)^2 := by ring
        _ = _ := by rw [he]
    omega
  have h : ((120*t)^k)^20 ≤ (2^(6*t))^20 := by
    calc
      _ ≤ ((k^2)^k)^20 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hsq.le k) 20
      _ = (k^40)^k := by
        simp only [← pow_mul]
        congr 1
        ring
      _ ≤ (2^(k-2))^k := Nat.pow_le_pow_left (forty (by unfold k; omega)) k
      _ ≤ (2^(6*t))^20 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hh
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hh (by decide))


set_option maxHeartbeats 1800000 in
theorem large (N q : ℕ) (hN : 264000 ≤ N) (hq : 0 < q) :
    ∃ p : ℕ, p.Prime ∧ 3*N < 4*p ∧ p ≤ N ∧ p ≠ q := by
  let t := N / 120
  let u := 4*t
  let v := 3*(t+1)
  have ht : 2200 ≤ t := by unfold t; omega
  have hv : v ≤ u := by unfold u v; omega
  have hu : 0 < u := by unfold u; omega
  have hm : 30*u = 120*t := by unfold u; omega
  have hmN : 30*u ≤ N := by rw [hm]; unfold t; omega
  have hvN : 3*N < 4*(30*v) := by unfold v t; omega
  let r := min q (30*u)
  have hr : 0 < r := lt_min hq (by omega)
  by_contra hn
  have gap : ∀ p : ℕ, p.Prime → 30*v < p → p ≤ 30*u → p = r := by
    intro p hp hpv hpu
    have he : p = q := by
      by_contra hne
      exact hn ⟨p, hp, by omega, hpu.trans hmN, hne⟩
    exact he.trans (min_eq_left (show q ≤ 30*u by omega)).symm
  have lo := ratio hv (show 32 ≤ v by unfold v; omega)
  have hi := upper hv hu hr gap
  have hb : smallPart (30*u) * r ≤ 2^(6*t) := by
    calc
      _ ≤ (30*u)^(30*u).sqrt * (30*u) :=
        Nat.mul_le_mul (smallBound (by omega)) (min_le_right _ _)
      _ = (120*t)^((120*t).sqrt+1) := by rw [hm, pow_succ]
      _ ≤ _ := powerBound t ht
  have he : 2^(38*(u-v)) ≤ 2^(6*t) * 4^(5*v) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (topPos v) (botPos u))
    calc
      _ ≤ _ := lo.trans hi
      _ = smallPart (30*u) * r * primorial (5*v) * (topF v * botF u) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hb (primorial_le_four_pow _))
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add] at he
  exact (not_lt_of_ge he) (Nat.pow_lt_pow_right (by decide) (by unfold u v; omega))

theorem pair {N p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (lo : r ≤ N) (hi : 3*N < 4*p) :
    ∃ s : ℕ, s.Prime ∧ 3*N < 4*s ∧ s ≤ N ∧ s ≠ q := by
  by_cases he : p = q
  · exact ⟨r, hr, by omega, lo, by omega⟩
  · exact ⟨p, hp, hi, hpr.le.trans lo, he⟩

set_option maxHeartbeats 12000000 in
theorem prime (N q : ℕ) (hN : 29 ≤ N) (hq : 0 < q) :
    ∃ p : ℕ, p.Prime ∧ 3*N < 4*p ∧ p ≤ N ∧ p ≠ q := by
  by_cases h0 : 3*N < 4*23
  · exact pair (p := 23) (r := 29) (by norm_num) (by norm_num) (by decide) (by omega) h0
  by_cases h1 : 3*N < 4*29
  · exact pair (p := 29) (r := 31) (by norm_num) (by norm_num) (by decide) (by omega) h1
  by_cases h2 : 3*N < 4*31
  · exact pair (p := 31) (r := 37) (by norm_num) (by norm_num) (by decide) (by omega) h2
  by_cases h3 : 3*N < 4*37
  · exact pair (p := 37) (r := 41) (by norm_num) (by norm_num) (by decide) (by omega) h3
  by_cases h4 : 3*N < 4*43
  · exact pair (p := 43) (r := 47) (by norm_num) (by norm_num) (by decide) (by omega) h4
  by_cases h5 : 3*N < 4*47
  · exact pair (p := 47) (r := 53) (by norm_num) (by norm_num) (by decide) (by omega) h5
  by_cases h6 : 3*N < 4*59
  · exact pair (p := 59) (r := 61) (by norm_num) (by norm_num) (by decide) (by omega) h6
  by_cases h7 : 3*N < 4*73
  · exact pair (p := 73) (r := 79) (by norm_num) (by norm_num) (by decide) (by omega) h7
  by_cases h8 : 3*N < 4*89
  · exact pair (p := 89) (r := 97) (by norm_num) (by norm_num) (by decide) (by omega) h8
  by_cases h9 : 3*N < 4*109
  · exact pair (p := 109) (r := 113) (by norm_num) (by norm_num) (by decide) (by omega) h9
  by_cases h10 : 3*N < 4*137
  · exact pair (p := 137) (r := 139) (by norm_num) (by norm_num) (by decide) (by omega) h10
  by_cases h11 : 3*N < 4*179
  · exact pair (p := 179) (r := 181) (by norm_num) (by norm_num) (by decide) (by omega) h11
  by_cases h12 : 3*N < 4*233
  · exact pair (p := 233) (r := 239) (by norm_num) (by norm_num) (by decide) (by omega) h12
  by_cases h13 : 3*N < 4*307
  · exact pair (p := 307) (r := 311) (by norm_num) (by norm_num) (by decide) (by omega) h13
  by_cases h14 : 3*N < 4*401
  · exact pair (p := 401) (r := 409) (by norm_num) (by norm_num) (by decide) (by omega) h14
  by_cases h15 : 3*N < 4*521
  · exact pair (p := 521) (r := 523) (by norm_num) (by norm_num) (by decide) (by omega) h15
  by_cases h16 : 3*N < 4*683
  · exact pair (p := 683) (r := 691) (by norm_num) (by norm_num) (by decide) (by omega) h16
  by_cases h17 : 3*N < 4*907
  · exact pair (p := 907) (r := 911) (by norm_num) (by norm_num) (by decide) (by omega) h17
  by_cases h18 : 3*N < 4*1193
  · exact pair (p := 1193) (r := 1201) (by norm_num) (by norm_num) (by decide) (by omega) h18
  by_cases h19 : 3*N < 4*1579
  · exact pair (p := 1579) (r := 1583) (by norm_num) (by norm_num) (by decide) (by omega) h19
  by_cases h20 : 3*N < 4*2089
  · exact pair (p := 2089) (r := 2099) (by norm_num) (by norm_num) (by decide) (by omega) h20
  by_cases h21 : 3*N < 4*2767
  · exact pair (p := 2767) (r := 2777) (by norm_num) (by norm_num) (by decide) (by omega) h21
  by_cases h22 : 3*N < 4*3673
  · exact pair (p := 3673) (r := 3677) (by norm_num) (by norm_num) (by decide) (by omega) h22
  by_cases h23 : 3*N < 4*4877
  · exact pair (p := 4877) (r := 4889) (by norm_num) (by norm_num) (by decide) (by omega) h23
  by_cases h24 : 3*N < 4*6481
  · exact pair (p := 6481) (r := 6491) (by norm_num) (by norm_num) (by decide) (by omega) h24
  by_cases h25 : 3*N < 4*8629
  · exact pair (p := 8629) (r := 8641) (by norm_num) (by norm_num) (by decide) (by omega) h25
  by_cases h26 : 3*N < 4*11497
  · exact pair (p := 11497) (r := 11503) (by norm_num) (by norm_num) (by decide) (by omega) h26
  by_cases h27 : 3*N < 4*15319
  · exact pair (p := 15319) (r := 15329) (by norm_num) (by norm_num) (by decide) (by omega) h27
  by_cases h28 : 3*N < 4*20407
  · exact pair (p := 20407) (r := 20411) (by norm_num) (by norm_num) (by decide) (by omega) h28
  by_cases h29 : 3*N < 4*27191
  · exact pair (p := 27191) (r := 27197) (by norm_num) (by norm_num) (by decide) (by omega) h29
  by_cases h30 : 3*N < 4*36241
  · exact pair (p := 36241) (r := 36251) (by norm_num) (by norm_num) (by decide) (by omega) h30
  by_cases h31 : 3*N < 4*48311
  · exact pair (p := 48311) (r := 48313) (by norm_num) (by norm_num) (by decide) (by omega) h31
  by_cases h32 : 3*N < 4*64399
  · exact pair (p := 64399) (r := 64403) (by norm_num) (by norm_num) (by decide) (by omega) h32
  by_cases h33 : 3*N < 4*85847
  · exact pair (p := 85847) (r := 85853) (by norm_num) (by norm_num) (by decide) (by omega) h33
  by_cases h34 : 3*N < 4*114419
  · exact pair (p := 114419) (r := 114451) (by norm_num) (by norm_num) (by decide) (by omega) h34
  by_cases h35 : 3*N < 4*152533
  · exact pair (p := 152533) (r := 152539) (by norm_num) (by norm_num) (by decide) (by omega) h35
  by_cases h36 : 3*N < 4*203353
  · exact pair (p := 203353) (r := 203363) (by norm_num) (by norm_num) (by decide) (by omega) h36
  exact large N q (by omega) hq

end Interval


namespace Balanced

def clash (A B C A₁ B₁ C₁ T : ℕ) : Prop :=
  A*A₁ + B*B₁ + C*C₁ + 6*T = 2*(A*B + B*C + C*A)

def bad (ch : ℕ → ℕ → ℕ) (a b c : ℕ) : Prop :=
  let n := a+b+c
  clash (ch n a) (ch n b) (ch n c) (ch n (a-1)) (ch n (b-1)) (ch n (c-1))
    (ch n a * ch (b+c) b)

def quick (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

theorem quick_eq {n k : ℕ} (h : k ≤ n) : quick n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem slices (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 13) :
    ∀ i : Fin b, ∀ j : Fin (35-b), ¬bad quick (i.val+1) b (j.val+b) := by
  unfold bad clash
  interval_cases b <;> decide +kernel

theorem box {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hb : b ≤ 13) (hc : c ≤ 34) : ¬bad Nat.choose a b c := by
  have h := slices b (by omega) hb ⟨a-1, by omega⟩ ⟨c-b, by omega⟩
  change ¬bad quick (a-1+1) b (c-b+b) at h
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hbc] at h
  simp only [bad] at h ⊢
  rw [quick_eq (show a ≤ a+b+c by omega), quick_eq (show b ≤ a+b+c by omega),
    quick_eq (show c ≤ a+b+c by omega), quick_eq (show a-1 ≤ a+b+c by omega),
    quick_eq (show b-1 ≤ a+b+c by omega), quick_eq (show c-1 ≤ a+b+c by omega),
    quick_eq (show b ≤ b+c by omega)] at h
  exact h

theorem factorial_once {n p : ℕ} (hp : p.Prime) (hn : p ≤ n) (h2 : n < 2*p) :
    ¬p*p ∣ n.factorial := by
  have hsq : n < p^2 := h2.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ hp.two_le)
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hsq
  rw [← sq, hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial hp hlog, show Ico (1 : ℕ) 2 = {1} from Nat.Ico_succ_singleton 1,
    sum_singleton, pow_one]
  exact not_le.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr h2)

theorem force {n k p : ℕ} (hp : p.Prime) (hn : p ≤ n)
    (hk : k < p) (hr : n-k < p) : p ∣ n.choose k := by
  have hh := hp.dvd_factorial.mpr hn
  rw [← Nat.choose_mul_factorial_mul_factorial (hk.le.trans hn)] at hh
  rcases hp.dvd_mul.mp hh with h | h
  · exact (hp.dvd_mul.mp h).resolve_right (fun e => hk.not_ge (hp.dvd_factorial.mp e))
  · exact (hr.not_ge (hp.dvd_factorial.mp h)).elim

theorem avoid {n k p : ℕ} (hp : p.Prime) (hn : p ≤ n) (h2 : n < 2*p)
    (hk : k ≤ n) (hr : p ≤ n-k) : ¬p ∣ n.choose k := by
  intro he
  apply factorial_once hp hn h2
  rw [← Nat.choose_mul_factorial_mul_factorial hk]
  exact mul_dvd_mul (dvd_mul_of_dvd_left he _) (hp.dvd_factorial.mpr hr)

theorem mod_one {p A B C A₁ B₁ C₁ T : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hA₁ : ¬p ∣ A₁) (hB : p ∣ B) (hC : p ∣ C) (hT : p ∣ T) :
    ¬clash A B C A₁ B₁ C₁ T := by
  intro eq
  unfold clash at eq
  have right : p ∣ 2*(A*B + B*C + C*A) := dvd_mul_of_dvd_right
    (dvd_add (dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_left hB _))
      (dvd_mul_of_dvd_left hC _)) _
  rw [← eq, ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hT 6),
    ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hC C₁),
    ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hB B₁)] at right
  exact hA₁ ((hp.dvd_mul.mp right).resolve_left hA)

theorem mod_two {p A B C A₁ B₁ C₁ T : ℕ} (hp : p.Prime) (h6 : 6 < p)
    (hA : p ∣ A) (hB : p ∣ B) (hC : p ∣ C) (ha : p ∣ A₁) (hb : p ∣ B₁) (hc : p ∣ C₁)
    (hT : ¬p*p ∣ T) : ¬clash A B C A₁ B₁ C₁ T := by
  intro eq
  unfold clash at eq
  have right : p*p ∣ 2*(A*B + B*C + C*A) := dvd_mul_of_dvd_right
    (dvd_add (dvd_add (mul_dvd_mul hA hB) (mul_dvd_mul hB hC)) (mul_dvd_mul hC hA)) _
  have left : p*p ∣ A*A₁ + B*B₁ + C*C₁ :=
    dvd_add (dvd_add (mul_dvd_mul hA ha) (mul_dvd_mul hB hb)) (mul_dvd_mul hC hc)
  rw [← eq, ← Nat.dvd_add_iff_right left] at right
  have cop : Nat.Coprime p 6 :=
    hp.coprime_iff_not_dvd.mpr (fun e => h6.not_ge (Nat.le_of_dvd (by decide) e))
  have pp := cop.pow_left 2
  rw [sq] at pp
  exact hT (pp.dvd_of_dvd_mul_left right)

theorem product_dvd (a b c : ℕ) :
    (a+b+c).choose a * (b+c).choose b ∣ (a+b+c).factorial := by
  have ha := Nat.choose_mul_factorial_mul_factorial (show a ≤ a+b+c by omega)
  have hb := Nat.choose_mul_factorial_mul_factorial (show b ≤ b+c by omega)
  rw [show a+b+c-a = b+c by omega] at ha
  rw [← ha, ← hb]
  exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

set_option maxHeartbeats 1800000 in
theorem compact {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < 2*b) (hn : 29 ≤ a+b+c) : ¬bad Nat.choose a b c := by
  simp only [bad]
  obtain ⟨p,hp,pl,pu,hne⟩ := Interval.prime _ (b+c+1) hn (by omega)
  have hB : p ∣ (a+b+c).choose b := force hp pu (by omega) (by omega)
  have hC : p ∣ (a+b+c).choose c := force hp pu (by omega) (by omega)
  by_cases hsmall : p ≤ b+c
  · have hA : ¬p ∣ (a+b+c).choose a := avoid hp pu (by omega) (by omega) (by omega)
    have hA' : ¬p ∣ (a+b+c).choose (a-1) := avoid hp pu (by omega) (by omega) (by omega)
    exact mod_one hp hA hA' hB hC (dvd_mul_of_dvd_right
      (force hp hsmall (show b < p by omega) (by omega)) _)
  · have hT : ¬p*p ∣ (a+b+c).choose a * (b+c).choose b :=
      fun d => factorial_once hp pu (by omega) (d.trans (product_dvd a b c))
    exact mod_two hp (by omega) (force (k := a) hp pu (by omega) (by omega)) hB hC
      (force (k := a-1) hp pu (by omega) (by omega))
      (force (k := b-1) hp pu (by omega) (by omega))
      (force (k := c-1) hp pu (by omega) (by omega)) hT


/- Lower bounds for the ratios of binomial coefficients, with no division. -/
set_option maxHeartbeats 900000 in
theorem compareSides (a b c u v : ℕ) (hu : v ≤ u) (he : u*(a+b) ≤ v*(a+c)) :
    u^a * (a+b+c).choose b ≤ v^a * (a+b+c).choose c := by
  induction a with
  | zero =>
    rw [Nat.choose_symm_of_eq_add (show 0+b+c = b+c by omega)]
    simp
  | succ a ih =>
    have hh : u*(a+b) ≤ v*(a+c) := by
      rw [show a+1+b = a+b+1 by omega,
        show a+1+c = a+c+1 by omega, mul_add, mul_add v, mul_one, mul_one] at he
      omega
    specialize ih hh
    let n := a+b+c
    have hb : n.choose b * (n+1) = (n+1).choose b * (a+1+c) := by
      rw [Nat.choose_mul_succ_eq, show n+1-b = a+1+c by unfold n; omega]
    have hc : n.choose c * (n+1) = (n+1).choose c * (a+1+b) := by
      rw [Nat.choose_mul_succ_eq, show n+1-c = a+1+b by unfold n; omega]
    rw [show a.succ+b+c = n+1 by unfold n; omega, pow_succ, pow_succ]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < a+1+c by omega)
    calc
      _ = u * (u^a * n.choose b) * (n+1) := by
        rw [mul_assoc (u^a*u), ← hb]
        ac_rfl
      _ ≤ u * (v^a * n.choose c) * (n+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = v^a * (n+1).choose c * (u * (a+1+b)) := by
        rw [mul_assoc u, mul_assoc (v^a), hc]
        ac_rfl
      _ ≤ v^a * (n+1).choose c * (v * (a+1+c)) := Nat.mul_le_mul_left _ he
      _ = _ := by ac_rfl

theorem gain {a b c : ℕ} (u v k : ℕ) (hv : 0 < v) (hu : v ≤ u)
    (he : u*(a+b) ≤ v*(a+c)) (hk : k ≤ a) :
    u^k * (a+b+c).choose b ≤ v^k * (a+b+c).choose c := by
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hv (a-k))
  calc
    _ ≤ u^(a-k) * (u^k * (a+b+c).choose b) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu (a-k))
    _ = u^a * (a+b+c).choose b := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ ≤ _ := compareSides a b c u v hu he
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

theorem successive (n a k : ℕ) (h : 3*(a+k) ≤ n+1) :
    2^k * n.choose a ≤ n.choose (a+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2*n.choose (a+k) ≤ n.choose (a+k+1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < a+k+1 by omega)
      rw [Nat.choose_succ_right_eq]
      calc
        _ = n.choose (a+k) * (2*(a+k+1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ, ← Nat.add_assoc]
    calc
      _ = 2*(2^k*n.choose a) := by ac_rfl
      _ ≤ 2*n.choose (a+k) := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ _ := hk

theorem previous {a b c : ℕ} (u v : ℕ) (hc : 0 < c)
    (he : u*(a+b+1) ≤ v*c) :
    u*(a+b+c).choose c ≤ v*(a+b+c).choose (c-1) := by
  have h := Nat.choose_succ_right_eq (a+b+c) (c-1)
  rw [Nat.sub_add_cancel hc, show a+b+c-(c-1) = a+b+1 by omega] at h
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < a+b+1 by omega)
  calc
    _ = (a+b+c).choose c * (u*(a+b+1)) := by ac_rfl
    _ ≤ (a+b+c).choose c * (v*c) := Nat.mul_le_mul_left _ he
    _ = _ := by rw [mul_left_comm, h, mul_assoc]

theorem longHigh {A B C A₁ B₁ C₁ T : ℕ} (hb : 0 < B)
    (ha : A ≤ B) (hc : 3*B ≤ C) (hd : 14*B < 3*C₁) : ¬clash A B C A₁ B₁ C₁ T := by
  have hpos : 0 < C := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right hd hpos
  have h1 := Nat.mul_le_mul_right B ha
  have h2 := Nat.mul_le_mul_right C ha
  have h3 := Nat.mul_le_mul_right B hc
  have h4 : 2*(A*B+B*C+C*A) < C*C₁ := by
    linarith only [hlt, h1, h2, h3, Nat.zero_le (B*C)]
  intro eq
  unfold clash at eq
  omega

theorem longLow {A B C A₁ B₁ C₁ T : ℕ} (hb : 0 < B)
    (ha : 32*A ≤ B) (hc : B ≤ C) (hd : 9*B < 4*C₁) : ¬clash A B C A₁ B₁ C₁ T := by
  have hpos : 0 < C := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right hd hpos
  have h1 := Nat.mul_le_mul_right B ha
  have h2 := Nat.mul_le_mul_right C ha
  have h3 := Nat.mul_le_mul_right B hc
  have h4 : 2*(A*B+B*C+C*A) < C*C₁ := by
    linarith only [hlt, h1, h2, h3, Nat.zero_le (B*C)]
  intro eq
  unfold clash at eq
  omega

set_option maxHeartbeats 1800000 in
theorem elongated {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hel : 5*b ≤ c ∨ (2*b ≤ c ∧ 8 ≤ b)) : ¬bad Nat.choose a b c := by
  let n := a+b+c
  have hb : 0 < n.choose b := Nat.choose_pos (by unfold n; omega)
  have h1 := successive n a (b-a) (by unfold n; omega)
  rw [Nat.add_sub_of_le hab] at h1
  have hAB : n.choose a ≤ n.choose b :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2 : ℕ)) (b-a))).trans h1
  change ¬clash (n.choose a) (n.choose b) (n.choose c)
    (n.choose (a-1)) (n.choose (b-1)) (n.choose (c-1)) (n.choose a * (b+c).choose b)
  rcases hel with hl | ⟨hl,hb8⟩
  · have h2 := gain (a := a) (b := b) (c := c) 3 1 1 (by decide) (by decide) (by omega) ha
    have h3 := previous (a := a) (b := b) (c := c) 5 3 (by omega) (by omega)
    norm_num only [pow_one, one_mul] at h2
    apply longHigh hb hAB
    · exact h2
    · unfold n at *
      omega
  · by_cases h4 : 4 ≤ a
    · have h2 := gain (a := a) (b := b) (c := c) 3 2 4 (by decide) (by decide) (by omega) h4
      have h3 := previous (a := a) (b := b) (c := c) 16 17 (by omega) (by omega)
      norm_num at h2
      apply longHigh hb hAB <;> unfold n at * <;> omega
    · have h2 := gain (a := a) (b := b) (c := c) 19 11 1 (by decide) (by decide) (by omega) ha
      have h3 := previous (a := a) (b := b) (c := c) 4 3 (by omega) (by omega)
      rw [pow_one, pow_one] at h2
      have h5 : 32 ≤ 2^(b-a) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 5 ≤ b-a by omega)
      have h6 := (Nat.mul_le_mul_right (n.choose a) h5).trans h1
      apply longLow hb h6 <;> unfold n at * <;> omega

theorem sorted {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ¬bad Nat.choose a b c := by
  by_cases h : 5*b ≤ c ∨ (2*b ≤ c ∧ 8 ≤ b)
  · exact elongated ha hab hbc h
  by_cases h' : c < 2*b ∧ 29 ≤ a+b+c
  · exact compact ha hab hbc h'.1 h'.2
  exact box ha hab hbc (by omega) (by omega)

end Balanced


noncomputable section

def fac (n : ℕ) : ℝ := n.factorial
def bin (n k : ℕ) : ℝ := n.choose k
def sgn (r : ℕ) : ℝ := (-1 : ℝ)^r

theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem fac_ne (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

theorem fac_succ (n : ℕ) : fac (n+1) = (n+1 : ℝ)*fac n := by
  simp [fac, Nat.factorial_succ]

theorem bin_pos {n k : ℕ} (h : k ≤ n) : 0 < bin n k := by
  unfold bin
  exact_mod_cast Nat.choose_pos h

theorem bin_fac {n k r : ℕ} (h : n = k+r) :
    bin n k = fac n / (fac k * fac r) := by
  have hh := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  rw [show n-k = r by omega] at hh
  apply (eq_div_iff (mul_ne_zero (fac_ne k) (fac_ne r))).2
  rw [← mul_assoc]
  unfold bin fac
  exact_mod_cast hh

theorem sgn_succ (i : ℕ) : sgn (i+1) = -sgn i := by
  simp [sgn, pow_succ]

theorem sgn_add (i j : ℕ) : sgn (i+j) = sgn i * sgn j := by
  exact pow_add _ _ _

theorem sgn_self (i : ℕ) : sgn i * sgn i = 1 := by
  unfold sgn
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem sgn_pair {i j k : ℕ} (h : i+j=k) : sgn i * sgn k = sgn j := by
  rw [← h, sgn_add, ← mul_assoc, sgn_self, one_mul]

def kTerm (a b c : ℕ) : ℝ := fac (a+b+c)*fac a / (fac (a+b)*fac (a+c))
def pTerm (a b c : ℕ) : ℝ := bin (a+b+c) (a-1) / bin (b+c) b
def scale3 (a b c : ℕ) : ℝ := fac (a+b+c) / (fac a * fac b * fac c)

def score (a b c : ℕ) (e : ℝ) : ℝ := 2 - kTerm b c a - kTerm c a b + e * pTerm a b c

def totalScore (a b c : ℕ) : ℝ :=
  score a b c 1 + score b c a 1 + score c a b 1

theorem kTerm_gt {a b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) : 1 < kTerm a b c := by
  have hb' := bin_pos (show b ≤ a+b by omega)
  have eq : kTerm a b c * bin (a+b) b = bin (a+b+c) b := by
    unfold kTerm
    rw [bin_fac (show a+b = b+a by omega), bin_fac (show a+b+c = b+(a+c) by omega)]
    field_simp [fac_ne] <;> ring
  apply (mul_lt_mul_iff_left₀ hb').mp
  rw [one_mul, eq]
  have h0 : (a+b).choose b < (a+b+1).choose b := by
    rw [Nat.choose_succ_left _ _ hb]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega : b-1 ≤ a+b))
  have h1 := Nat.choose_le_choose b (show a+b+1 ≤ a+b+c by omega)
  unfold bin
  exact_mod_cast h0.trans_le h1

theorem score_neg {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    score a b c (-1) < 0 := by
  have hp : 0 < pTerm a b c := div_pos (bin_pos (show a-1 ≤ a+b+c by omega))
    (bin_pos (show b ≤ b+c by omega))
  unfold score
  linarith only [hp, kTerm_gt (a := b) hc ha, kTerm_gt (a := c) ha hb]

theorem scale3_rot (a b c : ℕ) : scale3 a b c = scale3 b c a := by
  unfold scale3
  rw [show b+c+a = a+b+c by omega]
  congr 1
  ac_rfl

theorem scale3_eq (a b c : ℕ) : scale3 a b c = bin (a+b+c) a * bin (b+c) b := by
  unfold scale3
  rw [bin_fac (show a+b+c = a+(b+c) by omega), bin_fac (show b+c = b+c by rfl)]
  field_simp [fac_ne] <;> ring

theorem scaleK (a b c : ℕ) : scale3 a b c * kTerm a b c = bin (a+b+c) b * bin (a+b+c) c := by
  unfold scale3 kTerm
  rw [bin_fac (show a+b+c = b+(a+c) by omega), bin_fac (show a+b+c = c+(a+b) by omega)]
  field_simp [fac_ne] <;> ring

theorem scaleP (a b c : ℕ) :
    scale3 a b c * pTerm a b c = bin (a+b+c) a * bin (a+b+c) (a-1) := by
  unfold pTerm
  rw [scale3_eq]
  have h := (bin_pos (show b ≤ b+c by omega)).ne'
  field_simp <;> ring

theorem scaledScore (a b c : ℕ) :
    scale3 a b c * score a b c 1 =
      2 * scale3 a b c - bin (a+b+c) c * bin (a+b+c) a -
        bin (a+b+c) a * bin (a+b+c) b + bin (a+b+c) a * bin (a+b+c) (a-1) := by
  have k1 := scaleK b c a
  have k2 := scaleK c a b
  rw [← scale3_rot a b c, show b+c+a = a+b+c by omega] at k1
  rw [scale3_rot c a b, show c+a+b = a+b+c by omega] at k2
  unfold score
  rw [one_mul, mul_add, mul_sub, mul_sub, k1, k2, scaleP, mul_comm (scale3 a b c) 2]

set_option maxHeartbeats 900000 in
theorem sortedScore {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    totalScore a b c ≠ 0 := by
  intro eq
  have h1 := scaledScore a b c
  have h2 := scaledScore b c a
  have h3 := scaledScore c a b
  rw [← scale3_rot a b c, show b+c+a = a+b+c by omega] at h2
  rw [scale3_rot c a b, show c+a+b = a+b+c by omega] at h3
  have hz := congrArg (fun x => scale3 a b c * x) eq
  change scale3 a b c * totalScore a b c = scale3 a b c * 0 at hz
  rw [totalScore, mul_add, mul_add, h1, h2, h3, scale3_eq, mul_zero] at hz
  let A := bin (a+b+c) a
  let B := bin (a+b+c) b
  let C := bin (a+b+c) c
  have hb : A * bin (a+b+c) (a-1) + B * bin (a+b+c) (b-1) + C * bin (a+b+c) (c-1) +
      6*(A * bin (b+c) b) = 2*(A*B+B*C+C*A) := by
    unfold A B C
    linarith only [hz]
  apply Balanced.sorted ha hab hbc
  simp only [Balanced.bad, Balanced.clash]
  unfold A B C bin at hb
  exact_mod_cast hb

set_option maxHeartbeats 900000 in
theorem scoreSwap (a b c : ℕ) : totalScore a b c = totalScore a c b := by
  have k (i j l : ℕ) : kTerm i j l = kTerm i l j := by
    unfold kTerm
    rw [show i+j+l = i+l+j by omega, mul_comm (fac (i+j))]
  have p (i j l : ℕ) : pTerm i j l = pTerm i l j := by
    unfold pTerm bin
    rw [show i+j+l = i+l+j by omega, Nat.choose_symm_add (a := j) (b := l), add_comm j l]
  unfold totalScore score
  rw [k a b c, k b c a, k c a b, p a b c, p b c a, p c a b]
  ring

theorem scoreRot (a b c : ℕ) : totalScore a b c = totalScore b c a := by
  unfold totalScore
  ac_rfl

theorem score_ne {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    totalScore a b c ≠ 0 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact sortedScore ha hab hbc
    · rcases le_total a c with hac | hca
      · rw [scoreSwap]; exact sortedScore ha hac hcb
      · rw [← scoreRot c a b]; exact sortedScore hc hca hab
  · rcases le_total a c with hac | hca
    · rw [scoreRot, scoreSwap]; exact sortedScore hb hba hac
    · rcases le_total b c with hbc | hcb
      · rw [scoreRot]; exact sortedScore hb hbc hca
      · rw [← scoreRot c a b, scoreSwap]; exact sortedScore hc hcb hba


/- The signed, factorial-normalized difference operator. Its input is a row
   indexed by nonnegative integers. The code uses recurrences instead of
   polynomial division or an inverse matrix. -/
namespace Diff

def dd : ℕ → ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ
  | 0, x => LinearMap.proj x
  | n+1, x => ((n : ℝ)+1)⁻¹ • (dd n x - dd n (x+1))

theorem start (x : ℕ) (f : ℕ → ℝ) : dd 0 x f = f x := rfl

theorem step (n x : ℕ) (f : ℕ → ℝ) :
    dd (n+1) x f = (dd n x f - dd n (x+1) f) / ((n : ℝ)+1) := by
  rw [dd]
  change ((n : ℝ)+1)⁻¹ * (dd n x f - dd n (x+1) f) = _
  rw [div_eq_mul_inv, mul_comm]

theorem locality {n x : ℕ} {f g : ℕ → ℝ}
    (h : ∀ u, x ≤ u → u ≤ x+n → f u = g u) : dd n x f = dd n x g := by
  induction n generalizing x with
  | zero => exact h x le_rfl (by omega)
  | succ n ih =>
    rw [step, step, ih (x := x) (fun u lo hi => h u lo (by omega)),
      ih (x := x+1) (fun u lo hi => h u (by omega) (by omega))]

theorem mult (n x : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    dd n x (fun u => c * f u) = c * dd n x f := by
  exact map_smul (dd n x) c f

theorem minus (n x : ℕ) (f g : ℕ → ℝ) :
    dd n x (fun u => f u - g u) = dd n x f - dd n x g :=
  map_sub (dd n x) f g

theorem plus (n x : ℕ) (f g : ℕ → ℝ) :
    dd n x (fun u => f u + g u) = dd n x f + dd n x g :=
  map_add (dd n x) f g

theorem sum_rows (n x : ℕ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    dd n x (fun u => ∑ i ∈ s, g i u) = ∑ i ∈ s, dd n x (g i) := by
  have he : (fun u => ∑ i ∈ s, g i u) = ∑ i ∈ s, g i := by
    funext u
    rw [Finset.sum_apply]
  rw [he, map_sum]

theorem shift (n x : ℕ) (f : ℕ → ℝ) :
    dd n x (fun u => f (u+1)) = dd n (x+1) f := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [step, step, ih, ih]

theorem reverse (n x S : ℕ) (f : ℕ → ℝ) (h : x+n ≤ S) :
    dd n x (fun u => f (S-u)) = sgn n * dd n (S-x-n) f := by
  induction n generalizing x with
  | zero => simp [start, sgn]
  | succ n ih =>
    rw [step, ih x (by omega), ih (x+1) (by omega), sgn_succ, step]
    rw [show S-(x+1)-n = S-x-(n+1) by omega, show S-x-n = S-x-(n+1)+1 by omega]
    ring

def fall (x k : ℕ) : ℝ := x.descFactorial k

theorem fall0 (x : ℕ) : fall x 0 = 1 := by simp [fall]

theorem fall_zero {x k : ℕ} (h : x < k) : fall x k = 0 := by
  simp [fall, Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem fall_fac {x k r : ℕ} (h : x = k+r) : fall x k = fac x / fac r := by
  have hh := Nat.factorial_mul_descFactorial (show k ≤ x by omega)
  rw [show x-k = r by omega] at hh
  apply (eq_div_iff (fac_ne r)).2
  rw [mul_comm]
  unfold fac fall
  exact_mod_cast hh

theorem fall_next (x k : ℕ) : fall x (k+1) = ((x:ℝ)-k) * fall x k := by
  by_cases h : k ≤ x
  · simp only [fall, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · rw [fall_zero (by omega : x < k+1), fall_zero (by omega : x < k), mul_zero]

theorem fall_step (x k : ℕ) :
    fall (x+1) k = fall x k + (k : ℝ) * fall x (k-1) := by
  cases k with
  | zero => simp [fall0]
  | succ k =>
    have hh : fall (x+1) (k+1) = ((x:ℝ)+1) * fall x k := by
      rw [fall, fall, Nat.succ_descFactorial_succ]
      push_cast
      rfl
    rw [hh, fall_next, Nat.add_sub_cancel]
    push_cast
    ring

def basis (S i j u : ℕ) : ℝ := fall u i * fall (S-u) j

theorem basis_step (S i j u : ℕ) (h : u < S) :
    basis S i j u - basis S i j (u+1) =
      (j:ℝ) * basis (S-1) i (j-1) u - (i:ℝ) * basis (S-1) (i-1) j u := by
  unfold basis
  have h1 : S-u = S-1-u+1 := by omega
  rw [show S-(u+1) = S-1-u by omega, h1, fall_step (S-1-u) j, fall_step u i]
  ring

theorem basis_recur (n x S i j : ℕ) (h : x+(n+1) ≤ S) :
    dd (n+1) x (basis S i j) =
      ((j:ℝ) * dd n x (basis (S-1) i (j-1)) -
        (i:ℝ) * dd n x (basis (S-1) (i-1) j)) / ((n:ℝ)+1) := by
  rw [step, ← shift n x (basis S i j), ← minus]
  have he : dd n x (fun u => basis S i j u - basis S i j (u+1)) =
      dd n x (fun u => (j:ℝ) * basis (S-1) i (j-1) u - (i:ℝ) * basis (S-1) (i-1) j u) :=
    locality fun u _ hu => basis_step S i j u (by omega)
  rw [he, minus, mult, mult]

set_option maxHeartbeats 900000 in
theorem basis_value {n x S i j : ℕ} (h : x+n ≤ S) (hij : i+j ≤ n) :
    dd n x (basis S i j) = if i+j = n then sgn i else 0 := by
  induction n generalizing i j S with
  | zero =>
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i
    subst j
    simp [start, basis, fall0, sgn]
  | succ n ih =>
    rw [basis_recur n x S i j h]
    have ht : (j:ℝ) * dd n x (basis (S-1) i (j-1)) =
        (j:ℝ) * (if i+j = n+1 then sgn i else 0) := by
      by_cases hj : j = 0
      · simp [hj]
      · rw [ih (S := S-1) (i := i) (j := j-1) (by omega) (by omega)]
        simp only [show i+(j-1)=n ↔ i+j=n+1 by omega]
    have hr : (i:ℝ) * dd n x (basis (S-1) (i-1) j) =
        (i:ℝ) * (if i+j = n+1 then -sgn i else 0) := by
      by_cases hi : i = 0
      · simp [hi]
      · have he : sgn (i-1) = -sgn i := by
          have hh := sgn_succ (i-1)
          rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hh
          rw [hh, neg_neg]
        rw [ih (S := S-1) (i := i-1) (j := j) (by omega) (by omega), he]
        simp only [show i-1+j=n ↔ i+j=n+1 by omega]
    rw [ht, hr]
    by_cases he : i+j=n+1
    · simp only [if_pos he]
      apply (div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0)).2
      have he' : (i:ℝ)+j = (n:ℝ)+1 := by exact_mod_cast he
      rw [← he']
      ring
    · simp [he]

set_option maxHeartbeats 900000 in
theorem reciprocal (n x : ℕ) :
    dd n x (fun u => 1/((u:ℝ)+1)) = fac x / fac (x+n+1) := by
  induction n generalizing x with
  | zero =>
    rw [start, Nat.add_zero, fac_succ]
    field_simp [fac_ne] <;> ring
  | succ n ih =>
    rw [step, ih x, ih (x+1), show x+(n+1)+1 = x+1+n+1 by omega,
      show x+1+n+1 = (x+n+1)+1 by omega, fac_succ (x+n+1), fac_succ x]
    push_cast
    field_simp [fac_ne] <;> ring

def edgeTerm (S k u : ℕ) : ℝ := fall (S-u) k / ((u:ℝ)+1)

theorem edge_recur {x n S : ℕ} (h : x+n ≤ S) (k : ℕ) :
    dd n x (edgeTerm S (k+1)) =
      ((S:ℝ)+1-k) * dd n x (edgeTerm S k) - dd n x (basis S 0 k) := by
  rw [← mult, ← minus]
  apply locality
  intro u _ hu
  unfold edgeTerm basis
  rw [fall_next, fall0, Nat.cast_sub (show u ≤ S by omega)]
  field_simp <;> ring

theorem edge_low {x n S : ℕ} (h : x+n ≤ S) (k : ℕ) (hk : k ≤ n) :
    dd n x (edgeTerm S k) = fall (S+1) k * (fac x / fac (x+n+1)) := by
  induction k with
  | zero =>
    change dd n x (fun u => fall (S-u) 0 / ((u:ℝ)+1)) = _
    simp only [fall0, one_mul]
    exact reciprocal n x
  | succ k ih =>
    rw [edge_recur h, ih (by omega), basis_value h (by omega : 0+k ≤ n),
      if_neg (by omega : 0+k ≠ n), fall_next]
    push_cast
    ring

theorem edge_value {x n S : ℕ} (h : x+n ≤ S) :
    dd n x (edgeTerm S (n+1)) = fall (S+1) (n+1) * (fac x / fac (x+n+1)) - 1 := by
  rw [edge_recur h, edge_low h n le_rfl, basis_value h (by omega : 0+n ≤ n),
    if_pos (Nat.zero_add n), fall_next]
  simp only [sgn, pow_zero, Nat.cast_add, Nat.cast_one]
  ring


def altData (S c u : ℕ) : ℝ := sgn (u-c) * fac u * fac (S-u)

set_option maxHeartbeats 900000 in
theorem alt_value {n x S c : ℕ} (h : x+n ≤ S) (hc : c ≤ x) :
    dd n x (altData S c) = sgn (x-c) * fac x * fac (S-x-n) * bin (S+1) n := by
  induction n generalizing x with
  | zero => simp [start, altData, bin]
  | succ n ih =>
    have hb : bin (S+1) (n+1) * ((n:ℝ)+1) = bin (S+1) n * ((S:ℝ)+1-n) := by
      have he := Nat.choose_succ_right_eq (S+1) n
      have hc' := congrArg (fun z : ℕ => (z : ℝ)) he
      simp only [Nat.cast_mul, Nat.cast_sub (show n ≤ S+1 by omega), Nat.cast_add,
        Nat.cast_one] at hc'
      exact hc'
    rw [step, ih (x := x) (by omega) hc, ih (x := x+1) (by omega) (by omega),
      show S-(x+1)-n = S-x-(n+1) by omega, show S-x-n = (S-x-(n+1))+1 by omega,
      show x+1-c = (x-c)+1 by omega, sgn_succ, fac_succ (S-x-(n+1)), fac_succ x]
    rw [div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0), mul_assoc _ (bin (S+1) (n+1)), hb]
    rw [Nat.cast_sub (by omega : n+1 ≤ S-x), Nat.cast_sub (by omega : x ≤ S)]
    push_cast
    ring

end Diff

/- Negative lower indices in Pascal's triangle are zero. -/
def pas (n : ℕ) (i : ℤ) : ℝ := if 0 ≤ i then bin n i.toNat else 0

theorem pas_nat (n i : ℕ) : pas n i = bin n i := by simp [pas]
theorem pas_neg (n : ℕ) {i : ℤ} (h : i < 0) : pas n i = 0 := if_neg (by omega)

theorem pas_high {n : ℕ} {i : ℤ} (h : (n:ℤ) < i) : pas n i = 0 := by
  simp [pas, bin, Nat.choose_eq_zero_of_lt (by omega : n < i.toNat)]

theorem pas_flip (n : ℕ) (i : ℤ) : pas n ((n:ℤ)-i) = pas n i := by
  by_cases h : i < 0
  · rw [pas_neg n h, pas_high (by omega : (n:ℤ) < (n:ℤ)-i)]
  by_cases h' : (n:ℤ) < i
  · rw [pas_high h', pas_neg n (by omega : (n:ℤ)-i < 0)]
  simp only [pas, if_pos (show 0 ≤ i by omega), if_pos (show 0 ≤ (n:ℤ)-i by omega), bin]
  rw [show ((n:ℤ)-i).toNat = n-i.toNat by omega, Nat.choose_symm (by omega : i.toNat ≤ n)]

theorem pas_step (n : ℕ) (i : ℤ) : pas (n+1) i = pas n i + pas n (i-1) := by
  rcases lt_trichotomy i 0 with h | h | h
  · rw [pas_neg (n+1) h, pas_neg n h, pas_neg n (by omega : i-1 < 0), add_zero]
  · subst i
    simp [pas, bin]
  · simp only [pas, if_pos h.le, if_pos (show 0 ≤ i-1 by omega), bin]
    rw [Nat.choose_succ_left _ _ (by omega : 0 < i.toNat),
      show (i-1).toNat = i.toNat-1 by omega, Nat.cast_add, add_comm]

namespace Diff

def weight (S R u : ℕ) : ℝ := fac u * fac (S-u) / fac R

set_option maxHeartbeats 900000 in
theorem scaledPas {n R S u t : ℕ} (h : S=R+n) (hu : u ≤ S) (ht : t ≤ n) :
    weight S R u * pas R ((u:ℤ)-t) = basis S t (n-t) u := by
  unfold weight basis
  by_cases hlo : u < t
  · rw [pas_neg R (by omega : (u:ℤ)-t < 0), fall_zero hlo, mul_zero, zero_mul]
  by_cases hhi : R < u-t
  · rw [pas_high (by omega : (R:ℤ) < (u:ℤ)-t), fall_zero (by omega : S-u < n-t), mul_zero, mul_zero]
  rw [show (u:ℤ)-t = ((u-t:ℕ):ℤ) by omega, pas_nat,
    bin_fac (show R = (u-t)+(R-(u-t)) by omega), fall_fac (show u=t+(u-t) by omega),
    fall_fac (show S-u = (n-t)+(R-(u-t)) by omega)]
  field_simp [fac_ne] <;> ring

theorem scaledEdge {n R S u : ℕ} (h : S=R+n) (hu : u ≤ S) :
    weight S R u * bin R (u+1) = edgeTerm S (n+1) u := by
  unfold weight edgeTerm
  by_cases hh : R < u+1
  · rw [show bin R (u+1) = 0 by simp [bin, Nat.choose_eq_zero_of_lt hh],
      fall_zero (by omega : S-u < n+1), mul_zero, zero_div]
  rw [bin_fac (show R = (u+1)+(R-(u+1)) by omega),
    fall_fac (show S-u = (n+1)+(R-(u+1)) by omega), fac_succ u]
  field_simp [fac_ne] <;> ring

theorem leftSum (n x S R : ℕ) (z : ℕ → ℝ) (h : S=R+n) (hx : x+n ≤ S) :
    dd n x (fun u => weight S R u *
      (∑ t ∈ range (n+1), sgn t * z t * pas R ((u:ℤ)-t))) =
      ∑ t ∈ range (n+1), z t := by
  calc
    _ = dd n x (fun u => ∑ t ∈ range (n+1), (sgn t*z t) * basis S t (n-t) u) := by
      apply locality
      intro u _ hu
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro t ht
      have ht' : t ≤ n := by have := mem_range.mp ht; omega
      rw [← scaledPas h (by omega : u ≤ S) ht', mul_left_comm]
    _ = _ := by
      rw [sum_rows n x _ (fun t u => (sgn t*z t)*basis S t (n-t) u)]
      refine sum_congr rfl ?_
      intro t ht
      have ht' : t ≤ n := by have := mem_range.mp ht; omega
      rw [mult, basis_value hx (by omega : t+(n-t) ≤ n), if_pos (by omega : t+(n-t)=n),
        mul_right_comm, sgn_self, one_mul]

theorem firstEdge {n R S B C : ℕ} (hS : S=R+n) (hR : R=B+C) :
    dd n C (edgeTerm S (n+1)) = kTerm C (n+1) B - 1 := by
  rw [edge_value (by omega : C+n ≤ S), fall_fac (show S+1 = (n+1)+R by omega)]
  unfold kTerm
  rw [show C+(n+1)+B = S+1 by omega, show C+(n+1) = C+n+1 by omega,
    show C+B = R by omega]
  field_simp [fac_ne] <;> ring

theorem secondEdge {n R S B C : ℕ} (hS : S=R+n) (hR : R=B+C) :
    sgn (n+1) * dd n C (fun u => edgeTerm S (n+1) (S-u)) = 1 - kTerm B C (n+1) := by
  rw [reverse n C S (edgeTerm S (n+1)) (by omega),
    show S-C-n = B by omega, firstEdge hS (show R=C+B by omega), sgn_succ, ← mul_assoc,
    neg_mul, sgn_self]
  unfold kTerm
  rw [show B+(n+1)+C = B+C+(n+1) by omega, mul_comm (fac (B+(n+1))) (fac (B+C))]
  ring

theorem interior {n R S B C c d : ℕ} (hS : S=R+n) (hR : R=B+C) (hx : C=c+d) :
    (fac R)⁻¹ * dd n C (altData S c) = sgn d * pTerm (n+1) B C := by
  rw [alt_value (by omega : C+n ≤ S) (by omega : c ≤ C),
    show C-c=d by omega, show S-C-n=B by omega]
  unfold pTerm
  rw [Nat.add_sub_cancel, show n+1+B+C = S+1 by omega, bin_fac (show B+C = B+C from rfl)]
  rw [← hR]
  field_simp [fac_ne] <;> ring

set_option maxHeartbeats 900000 in
theorem window {a b c D d : ℕ} (ha : 1 ≤ a) (hd : d ≤ D) (z : ℕ → ℝ) (L : ℝ)
    (eqn : ∀ u : ℕ, c ≤ u → u < c+a+D →
      (∑ t ∈ range a, sgn t * z t * pas (b+c+D) ((u:ℤ)-t)) =
      L * (sgn (u-c) - bin (b+c+D) (u+1) + sgn a * bin (b+c+D) (a+b+c+D-1-u+1))) :
    (∑ t ∈ range a, z t) = L * score a (b+D-d) (c+d) (sgn d) := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n+1 := ⟨a-1, by omega⟩
  let R := b+c+D
  let S := n+1+b+c+D-1
  let B := b+D-d
  let C := c+d
  have hS : S=R+n := by unfold S R; omega
  have hR : R=B+C := by unfold R B C; omega
  have hx : C+n ≤ S := by omega
  rw [← leftSum n C S R z hS hx]
  calc
    _ = dd n C (fun u => L * ((fac R)⁻¹ * altData S c u - edgeTerm S (n+1) u +
            sgn (n+1) * edgeTerm S (n+1) (S-u))) := by
      apply locality
      intro u lo hi
      have hu : u ≤ S := by omega
      have he : (∑ t ∈ range (n+1), sgn t*z t*pas R ((u:ℤ)-t)) =
          L * (sgn (u-c) - bin R (u+1) + sgn (n+1) * bin R (S-u+1)) :=
        eqn u (by unfold C at lo; omega) (by unfold C at hi; omega)
      rw [he, ← scaledEdge hS hu, ← scaledEdge hS (by omega : S-u ≤ S)]
      unfold altData weight
      rw [Nat.sub_sub_self hu]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [mult, plus, minus, mult, mult, interior hS hR (show C=c+d from rfl),
        firstEdge hS hR, secondEdge hS hR]
      change L * (sgn d * pTerm (n+1) B C - (kTerm C (n+1) B - 1) +
        (1 - kTerm B C (n+1))) = L * score (n+1) B C (sgn d)
      unfold score
      ring

end Diff


namespace Sweep

def row (n : ℕ) (u : ℤ) (f : ℤ → ℝ) : ℝ :=
  ∑ r ∈ range (n+1), pas n r * f (u-r)

theorem zeroRow (u : ℤ) (f : ℤ → ℝ) : row 0 u f = f u := by
  simp [row, pas, bin]

theorem addRow (n : ℕ) (u : ℤ) (f g : ℤ → ℝ) :
    row n u (fun j => f j + g j) = row n u f + row n u g := by
  simp only [row, mul_add, sum_add_distrib]

theorem subRow (n : ℕ) (u : ℤ) (f g : ℤ → ℝ) :
    row n u (fun j => f j - g j) = row n u f - row n u g := by
  simp only [row, mul_sub, sum_sub_distrib]

theorem mulRow (n : ℕ) (u : ℤ) (L : ℝ) (f : ℤ → ℝ) :
    row n u (fun j => L * f j) = L * row n u f := by
  unfold row
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem rowStep (n : ℕ) (u : ℤ) (f : ℤ → ℝ) :
    row (n+1) u f = row n u f + row n u (fun j => f (j-1)) := by
  unfold row
  simp only [pas_step n, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ, pas_high (show (n:ℤ) < (↑(n+1 : ℕ) : ℤ) by omega),
      zero_mul, add_zero]
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, pas_neg _ (show (-1:ℤ) < 0 by decide), zero_mul,
      add_zero, zero_add]
    refine sum_congr rfl ?_
    intro r _
    rw [show (↑(r+1 : ℕ) : ℤ)-1 = r by omega,
      show u-(↑(r+1 : ℕ) : ℤ) = u-r-1 by omega]

theorem spike (n : ℕ) (u t : ℤ) (v : ℝ) :
    row n u (fun j => if j=t then v else 0) = pas n (u-t)*v := by
  unfold row
  by_cases h : 0 ≤ u-t ∧ u-t ≤ (n:ℤ)
  · rw [sum_eq_single_of_mem (u-t).toNat (mem_range.mpr (by omega : (u-t).toNat < n+1))]
    · have he : ((u-t).toNat : ℤ) = u-t := by omega
      dsimp only
      rw [he, if_pos (show u-(u-t) = t by omega)]
    · intro r _ hr
      dsimp only
      rw [if_neg (by omega : u-(r:ℤ) ≠ t), mul_zero]
  · have he : pas n (u-t) = 0 := by
      by_cases h' : u-t < 0
      · exact pas_neg _ h'
      · exact pas_high (by omega)
    rw [he, zero_mul]
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    dsimp only
    rw [if_neg (by omega : u-(r:ℤ) ≠ t), mul_zero]

theorem lastRow (n a : ℕ) (u : ℤ) (f : ℤ → ℝ)
    (hf : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f t = 0) :
    row n u f = ∑ t ∈ range a, pas n (u-t) * f t := by
  have rep (j : ℤ) : f j = ∑ t ∈ range a, if j=(t:ℤ) then f t else 0 := by
    by_cases hj : 0 ≤ j ∧ j < (a:ℤ)
    · rw [sum_eq_single_of_mem j.toNat (mem_range.mpr (by omega : j.toNat < a))]
      · rw [show (j.toNat : ℤ) = j by omega, if_pos rfl]
      · intro i _ hi
        exact if_neg (by omega)
    · rw [hf j (by omega)]
      symm
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact if_neg (by omega)
  calc
    row n u f = ∑ r ∈ range (n+1), ∑ t ∈ range a,
        pas n r * (if u-r=(t:ℤ) then f t else 0) := by
      unfold row
      refine sum_congr rfl ?_
      intro r _
      rw [← mul_sum, ← rep]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => spike n u t (f t)

def line (f : ℤ → ℤ → ℝ) (u : ℕ) (i : ℕ) : ℝ :=
  sgn i * row i u (f ((i:ℤ)-1))

def forcing (a c S i : ℕ) (j : ℤ) : ℝ :=
  (if i=0 then sgn (j.toNat-c) else 0) -
  (if j=0 then sgn i else 0) + (if j=(S:ℤ)-i then sgn (i+a) else 0)

set_option maxHeartbeats 900000 in
theorem forceRow (a c S i u : ℕ) (hu : u ≤ S) :
    sgn i * row i u (forcing a c S i) =
      (if i=0 then sgn (u-c) else 0) - bin i u + sgn a * bin i (S-u) := by
  have hf : row i u (fun j => if i=0 then sgn (j.toNat-c) else 0) =
      if i=0 then sgn (u-c) else 0 := by
    by_cases hi : i=0
    · subst i
      simp [zeroRow]
    · simp [row, hi]
  have hz := spike i u 0 (sgn i)
  rw [sub_zero, pas_nat] at hz
  have hs := spike i u ((S:ℤ)-i) (sgn (i+a))
  rw [show (u:ℤ)-(S-i) = (i:ℤ)-((S-u:ℕ):ℤ) by omega, pas_flip, pas_nat] at hs
  unfold forcing
  rw [addRow, subRow, hf, hz, hs, mul_add, mul_sub,
    mul_left_comm (sgn i) (bin i u), sgn_self, mul_one,
    mul_left_comm (sgn i) (bin i (S-u)), sgn_pair (show i+a=i+a by rfl),
    mul_comm (bin i (S-u))]
  by_cases hi : i=0
  · subst i
    simp [sgn]
  · simp [hi]

set_option maxHeartbeats 900000 in
theorem lineStep (a c S i u : ℕ) (hu : u ≤ S) (L : ℝ) (f : ℤ → ℤ → ℝ)
    (h : ∀ j : ℤ, (u:ℤ)-i ≤ j → j ≤ u →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = L*forcing a c S i j) :
    line f u i - line f u (i+1) =
      L * ((if i=0 then sgn (u-c) else 0) - bin i u + sgn a * bin i (S-u)) := by
  have he : row i u (fun j => f ((i:ℤ)-1) j + (f i j + f i (j-1))) =
      row i u (fun j => L*forcing a c S i j) := by
    unfold row
    refine sum_congr rfl ?_
    intro r hr
    have := mem_range.mp hr
    dsimp only
    rw [h ((u:ℤ)-r) (by omega) (by omega)]
  rw [addRow, addRow, ← rowStep, mulRow] at he
  unfold line
  rw [sgn_succ, show ((↑(i+1 : ℕ) : ℤ)-1) = i by omega, ← forceRow a c S i u hu,
    mul_left_comm L (sgn i), ← he]
  ring

theorem hockey (R u : ℕ) : (∑ i ∈ range R, bin i u) = bin R (u+1) := by
  induction R with
  | zero => simp [bin]
  | succ R ih =>
    rw [sum_range_succ, ih]
    unfold bin
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

def endValues (R : ℕ) (f : ℤ → ℤ → ℝ) (t : ℕ) : ℝ :=
  -(sgn R * sgn t) * f ((R:ℤ)-1) t

set_option maxHeartbeats 900000 in
theorem project {a c S R u : ℕ} (hR : 0 < R) (hu : u ≤ S)
    (L : ℝ) (f : ℤ → ℤ → ℝ) (hstart : ∀ j, f (-1) j = 0)
    (hend : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f ((R:ℤ)-1) t = 0)
    (h : ∀ i < R, ∀ j : ℤ, (u:ℤ)-i ≤ j → j ≤ u →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = L*forcing a c S i j) :
    (∑ t ∈ range a, sgn t * endValues R f t * pas R ((u:ℤ)-t)) =
      L * (sgn (u-c) - bin R (u+1) + sgn a * bin R (S-u+1)) := by
  have hh : (∑ i ∈ range R, (line f u i - line f u (i+1))) =
      ∑ i ∈ range R, L * ((if i=0 then sgn (u-c) else 0) - bin i u + sgn a * bin i (S-u)) :=
    sum_congr rfl fun i hi => lineStep a c S i u hu L f (h i (mem_range.mp hi))
  rw [sum_range_sub', ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hockey, hockey, sum_ite_eq', if_pos (mem_range.mpr hR)] at hh
  have h0 : line f u 0 = 0 := by simp [line, zeroRow, hstart]
  rw [h0, zero_sub] at hh
  rw [← hh, line, lastRow R a u _ hend, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro t _
  unfold endValues
  have ht := sgn_self t
  linear_combination -(sgn R * f ((R:ℤ)-1) t * pas R ((u:ℤ)-t)) * ht

theorem result {a b c D d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : d ≤ D)
    (L : ℝ) (f : ℤ → ℤ → ℝ) (hstart : ∀ j, f (-1) j = 0)
    (hend : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f ((↑(b+c+D : ℕ) : ℤ)-1) t = 0)
    (h : ∀ i < b+c+D, ∀ j : ℤ, (c:ℤ) ≤ i+j → j < (c:ℤ)+a+D →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = L*forcing a c (a+b+c+D-1) i j) :
    (∑ t ∈ range a, endValues (b+c+D) f t) =
      L * score a (b+D-d) (c+d) (sgn d) := by
  apply Diff.window ha hd
  intro u lo hi
  refine project (a := a) (c := c) (S := a+b+c+D-1) (R := b+c+D) (u := u)
    (by omega) (by omega) L f hstart hend ?_
  exact fun i hi' j hj hj' => h i hi' j (by omega) (by omega)

end Sweep


/- Geometry of the closed lattice polygon. First establish a local filling
   rule in the dual triangular lattice, then propagate it along a row. -/
namespace Geo

def faces (F : Finset Site) : Prop := ∀ f ∈ F, level f = 2

def close (x y : ℤ) : Prop := x ≤ y+1 ∧ y ≤ x+1

def near (p q : Site) : Prop := close p.x q.x ∧ close p.y q.y ∧ close p.z q.z

def under (v f : Site) : Prop :=
  (v.x ≤ f.x ∧ f.x ≤ v.x+1) ∧ (v.y ≤ f.y ∧ f.y ≤ v.y+1) ∧
    (v.z ≤ f.z ∧ f.z ≤ v.z+1)

theorem site_ext {p q : Site} (x : p.x=q.x) (y : p.y=q.y) (z : p.z=q.z) : p=q := by
  cases p
  cases q
  rw [Site.mk.injEq]
  exact ⟨x,y,z⟩

theorem near_symm {f g : Site} (h : near f g) : near g f := by
  unfold near close at *
  omega

theorem chain_symm {u v : Site} (h : lattice u v) : lattice v u := Or.symm h

theorem bond_symm {F : Finset Site} {v w : Site} (h : bond F v w) : bond F w v := by
  obtain ⟨hl,f,hf,hv,hw⟩ := h
  exact ⟨chain_symm hl, f, hf, hw, hv⟩

theorem rim_symm {F : Finset Site} {v w : Site} (h : rim F v w) : rim F w v := by
  obtain ⟨hb,f,hf,hl,hv,hw⟩ := h
  exact ⟨bond_symm hb, f, hf, hl, hw, hv⟩

theorem corner_under {v f : Site} (h : v ∈ corners f) : under v f := by
  simp only [corners, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [under] <;> omega

set_option maxHeartbeats 900000 in
theorem corner_level {v f : Site} (hf : level f = 2) (h : v ∈ corners f) :
    level v = 1 ∨ level v = 0 := by
  simp only [corners, mem_insert, mem_singleton] at h
  unfold level at hf
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [level] <;> omega

set_option maxHeartbeats 1000000 in
theorem corner_of_under {v f : Site} (hf : level f = 2)
    (hv : level v = 1 ∨ level v = 0) (h : under v f) : v ∈ corners f := by
  rcases v with ⟨x,y,z⟩
  simp only [level, under, corners, mem_insert, mem_singleton, Site.mk.injEq] at *
  omega

theorem same_vertex {p q v : Site} (hp : v ∈ corners p) (hq : v ∈ corners q) : near p q := by
  have h1 := corner_under hp
  have h2 := corner_under hq
  unfold under at h1 h2
  unfold near close
  omega

theorem down_level {v w : Site} (h : w ∈ down v) : level w = level v - 1 := by
  simp only [down, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp only [level] <;> omega

theorem down_iff {v w : Site} (h : level w = level v - 1) :
    w ∈ down v ↔ w.x ≤ v.x ∧ w.y ≤ v.y ∧ w.z ≤ v.z := by
  rcases w with ⟨x,y,z⟩
  simp only [down, mem_insert, mem_singleton, Site.mk.injEq, level] at *
  omega

theorem lattice_levels {u v : Site} (h : lattice u v) :
    (level u = 1 ∧ level v = 0) ∨ (level u = 0 ∧ level v = 1) := by
  rcases h with ⟨hu,hh⟩ | ⟨hv,hh⟩
  · have := down_level hh
    exact Or.inl ⟨hu, by omega⟩
  · have := down_level hh
    exact Or.inr ⟨by omega, hv⟩

set_option maxHeartbeats 2000000 in
theorem meet {p q : Site} (hp : level p = 2) (hq : level q = 2) (hn : near p q) (he : p ≠ q) :
    ∃ u v, lattice u v ∧ u ∈ corners p ∧ v ∈ corners p ∧ u ∈ corners q ∧ v ∈ corners q := by
  let u : Site := ⟨min p.x q.x, min p.y q.y, min p.z q.z⟩
  let v : Site := ⟨max p.x q.x - 1, max p.y q.y - 1, max p.z q.z - 1⟩
  have hd : p.x ≠ q.x ∨ p.y ≠ q.y ∨ p.z ≠ q.z := by
    by_contra! h
    exact he (site_ext h.1 h.2.1 h.2.2)
  unfold near close at hn
  have extremes (a b : ℤ) :
      (a ≤ b ∧ min a b = a ∧ max a b = b) ∨ (b ≤ a ∧ min a b = b ∧ max a b = a) := by
    rcases le_total a b with e | e
    · exact Or.inl ⟨e,min_eq_left e,max_eq_right e⟩
    · exact Or.inr ⟨e,min_eq_right e,max_eq_left e⟩
  have hx := extremes p.x q.x
  have hy := extremes p.y q.y
  have hz := extremes p.z q.z
  have hu : level u = 1 := by
    unfold level at hp hq
    simp only [u, level]
    omega
  have hv : level v = 0 := by
    unfold level at hp hq
    simp only [v, level]
    omega
  refine ⟨u,v, Or.inl ⟨hu, (down_iff (show level v = level u - 1 by omega)).2 ?_⟩,
    corner_of_under hp (Or.inl hu) ?_, corner_of_under hp (Or.inr hv) ?_,
    corner_of_under hq (Or.inl hu) ?_, corner_of_under hq (Or.inr hv) ?_⟩ <;>
    simp only [under, u, v] <;> omega

set_option maxHeartbeats 1800000 in
theorem third {p q v : Site} (hv : level v = 1 ∨ level v = 0) :
    ∃ r, level r = 2 ∧ v ∈ corners r ∧ r ≠ p ∧ r ≠ q := by
  suffices ∃ a b c, (level a = 2 ∧ v ∈ corners a) ∧
      (level b = 2 ∧ v ∈ corners b) ∧ (level c = 2 ∧ v ∈ corners c) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c by
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := this
    by_cases h1 : a = p ∨ a = q
    · by_cases h2 : b = p ∨ b = q
      · exact ⟨c, hc.1, hc.2, by grind, by grind⟩
      · exact ⟨b, hb.1, hb.2, fun e => h2 (Or.inl e), fun e => h2 (Or.inr e)⟩
    · exact ⟨a, ha.1, ha.2, fun e => h1 (Or.inl e), fun e => h1 (Or.inr e)⟩
  rcases hv with hv | hv
  · refine ⟨⟨v.x+1,v.y,v.z⟩, ⟨v.x,v.y+1,v.z⟩, ⟨v.x,v.y,v.z+1⟩, ?_⟩
    rcases v with ⟨x,y,z⟩
    simp only [level, corners, mem_insert, mem_singleton, add_sub_cancel_right,
      Site.mk.injEq, true_and, and_true, true_or, or_true, ne_eq] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨⟨v.x+1,v.y+1,v.z⟩, ⟨v.x+1,v.y,v.z+1⟩, ⟨v.x,v.y+1,v.z+1⟩, ?_⟩
    rcases v with ⟨x,y,z⟩
    simp only [level, corners, mem_insert, mem_singleton, add_sub_cancel_right,
      Site.mk.injEq, true_and, and_true, true_or, or_true, ne_eq] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/- Graph degree and incidence with the enclosed faces. -/
open Classical in
def onFace (p v : Site) : Finset Site := (corners p).filter (lattice v)

theorem onFace_iff {p v w : Site} : w ∈ onFace p v ↔ w ∈ corners p ∧ lattice v w := by
  classical
  rw [onFace, mem_filter]

theorem neighbor_iff {F : Finset Site} {v w : Site} :
    w ∈ neighbors (benzenoid F) v ↔ w ∈ (benzenoid F).verts ∧ bond F v w := by
  classical
  rw [neighbors, mem_filter] <;> rfl

theorem onFace_sub {F : Finset Site} {p v : Site} (hp : p ∈ F) (hv : v ∈ corners p) :
    onFace p v ⊆ neighbors (benzenoid F) v := by
  intro w hw
  obtain ⟨hw',hl⟩ := onFace_iff.mp hw
  refine neighbor_iff.mpr ⟨?_,hl,p,hp,hv,hw'⟩
  change w ∈ F.biUnion corners
  exact mem_biUnion.mpr ⟨p,hp,hw'⟩

set_option maxHeartbeats 5000000 in
theorem onFace_two {p v : Site} (hp : level p=2) (hv : v ∈ corners p) :
    (onFace p v).card = 2 := by
  unfold level at hp
  simp only [corners,mem_insert,mem_singleton] at hv
  apply card_eq_two.mpr
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨p.x-1,p.y-1,p.z⟩,⟨p.x-1,p.y,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y-1,p.z⟩,⟨p.x,p.y-1,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y,p.z-1⟩,⟨p.x,p.y-1,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y,p.z⟩,⟨p.x,p.y-1,p.z⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y,p.z⟩,⟨p.x,p.y,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x,p.y-1,p.z⟩,⟨p.x,p.y,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega

set_option maxHeartbeats 900000 in
theorem sameFace {x y p q : Site} (hp : level p=2) (hq : level q=2)
    (he : level x=level y) (hne : x ≠ y) (xp : x ∈ corners p) (yp : y ∈ corners p)
    (xq : x ∈ corners q) (yq : y ∈ corners q) : p=q := by
  have xd := corner_under xp
  have yd := corner_under yp
  have xu := corner_under xq
  have yu := corner_under yq
  have diff : x.x ≠ y.x ∨ x.y ≠ y.y ∨ x.z ≠ y.z := by
    by_contra! h
    exact hne (site_ext h.1 h.2.1 h.2.2)
  unfold under at xd yd xu yu
  unfold level at hp hq he
  have sx : x.x ≠ y.x → p.x=q.x := by omega
  have sy : x.y ≠ y.y → p.y=q.y := by omega
  have sz : x.z ≠ y.z → p.z=q.z := by omega
  apply site_ext <;> omega

set_option maxHeartbeats 900000 in
theorem tip_single {F : Finset Site} (hf : faces F) (v : Site) :
    tip F v ↔ ∃! p, p ∈ F ∧ v ∈ corners p := by
  unfold tip degree
  constructor
  · intro ht
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp ht
    have hx : x ∈ neighbors (benzenoid F) v := by rw [he]; simp
    have hy : y ∈ neighbors (benzenoid F) v := by rw [he]; simp
    have bx := (neighbor_iff.mp hx).2
    have byn := (neighbor_iff.mp hy).2
    have lev : level x = level y := by
      have lx := lattice_levels bx.1
      have ly := lattice_levels byn.1
      omega
    have both (r : Site) (hr : r ∈ F) (hvr : v ∈ corners r) :
        x ∈ corners r ∧ y ∈ corners r := by
      have eq := eq_of_subset_of_card_le (onFace_sub hr hvr)
        (ht.le.trans (onFace_two (hf r hr) hvr).symm.le)
      rw [← eq] at hx hy
      exact ⟨(onFace_iff.mp hx).1,(onFace_iff.mp hy).1⟩
    obtain ⟨p,hp,hvp,_⟩ := bx.2
    refine ⟨p,⟨hp,hvp⟩,?_⟩
    rintro q ⟨hq,hvq⟩
    obtain ⟨xq,yq⟩ := both q hq hvq
    obtain ⟨xp,yp⟩ := both p hp hvp
    exact sameFace (hf q hq) (hf p hp) lev hxy xq yq xp yp
  · rintro ⟨p,⟨hp,hvp⟩,unique⟩
    have eq : neighbors (benzenoid F) v = onFace p v := by
      refine Finset.Subset.antisymm ?_ (onFace_sub hp hvp)
      intro w hw
      obtain ⟨hl,q,hq,hvq,hwq⟩ := (neighbor_iff.mp hw).2
      have e := unique q ⟨hq,hvq⟩
      subst q
      exact onFace_iff.mpr ⟨hwq,hl⟩
    rw [eq, onFace_two (hf p hp) hvp]

set_option maxHeartbeats 900000 in
theorem degree_max (F : Finset Site) (v : Site) : degree F v ≤ 3 := by
  have three (x y z : Site) : ({x,y,z} : Finset Site).card ≤ 3 := by
    have hy := card_insert_le y ({z} : Finset Site)
    rw [card_singleton] at hy
    exact (card_insert_le x {y,z}).trans (by omega)
  unfold degree
  by_cases hl : level v=1
  · refine (card_le_card (show neighbors (benzenoid F) v ⊆ down v from ?_)).trans
      (three ⟨v.x-1,v.y,v.z⟩ ⟨v.x,v.y-1,v.z⟩ ⟨v.x,v.y,v.z-1⟩)
    intro w hw
    rcases (neighbor_iff.mp hw).2.1 with ⟨_,h⟩ | ⟨h,he⟩
    · exact h
    · have := down_level he
      omega
  · let up : Finset Site := {⟨v.x+1,v.y,v.z⟩,⟨v.x,v.y+1,v.z⟩,⟨v.x,v.y,v.z+1⟩}
    refine (card_le_card (show neighbors (benzenoid F) v ⊆ up from ?_)).trans
      (three ⟨v.x+1,v.y,v.z⟩ ⟨v.x,v.y+1,v.z⟩ ⟨v.x,v.y,v.z+1⟩)
    intro w hw
    have he : v ∈ down w := by
      rcases (neighbor_iff.mp hw).2.1 with h | h
      · exact (hl h.1).elim
      · exact h.2
    unfold up
    rcases v with ⟨i,j,k⟩
    rcases w with ⟨r,s,t⟩
    simp only [down,mem_insert,mem_singleton,Site.mk.injEq] at he ⊢
    omega

theorem degree_three {F : Finset Site} (hf : faces F) {v w : Site}
    (hb : bond F v w) (hn : ¬tip F v) : degree F v=3 := by
  obtain ⟨p,hp,hv,_⟩ := hb.2
  have lo : 2 ≤ degree F v :=
    (onFace_two (hf p hp) hv).symm.le.trans (card_le_card (onFace_sub hp hv))
  have hi := degree_max F v
  unfold tip at hn
  omega

theorem tip_mem {F : Finset Site} {v : Site} (h : tip F v) : v ∈ (benzenoid F).verts := by
  unfold tip degree at h
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (neighbors (benzenoid F) v).card by rw [h]; decide)
  obtain ⟨p,hp,hv,_⟩ := (neighbor_iff.mp hw).2.2
  change v ∈ F.biUnion corners
  exact mem_biUnion.mpr ⟨p,hp,hv⟩

set_option maxHeartbeats 1800000 in
theorem tip_rim {F : Finset Site} (hf : faces F) {v w : Site} (ht : tip F v)
    (hb : bond F v w) : rim F v w := by
  obtain ⟨hl,p,hp,hv,hw⟩ := hb
  refine ⟨⟨hl,p,hp,hv,hw⟩, ?_⟩
  suffices ∃ a b, a ≠ b ∧ (level a = 2 ∧ v ∈ corners a ∧ w ∈ corners a) ∧
      (level b = 2 ∧ v ∈ corners b ∧ w ∈ corners b) by
    obtain ⟨a,b,hab,ha,hb'⟩ := this
    by_cases h : a ∈ F
    · refine ⟨b, ?_, hb'⟩
      intro h'
      exact hab (ExistsUnique.unique ((tip_single hf v).mp ht) ⟨h,ha.2.1⟩ ⟨h',hb'.2.1⟩)
    · exact ⟨a,h,ha⟩
  clear hp hv hw ht p
  have up (s t : Site) (hs : level s = 1) (ht : t ∈ down s) :
      ∃ a b, a ≠ b ∧ (level a = 2 ∧ s ∈ corners a ∧ t ∈ corners a) ∧
        (level b = 2 ∧ s ∈ corners b ∧ t ∈ corners b) := by
    rcases s with ⟨x,y,z⟩
    simp only [down, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨⟨x,y+1,z⟩,⟨x,y,z+1⟩,?_⟩
      simp only [level, corners, mem_insert, mem_singleton, add_sub_cancel_right,
        Site.mk.injEq, true_and, and_true, true_or, or_true, ne_eq] at *
      exact ⟨by omega, by omega, by omega⟩
    · refine ⟨⟨x+1,y,z⟩,⟨x,y,z+1⟩,?_⟩
      simp only [level, corners, mem_insert, mem_singleton, add_sub_cancel_right,
        Site.mk.injEq, true_and, and_true, true_or, or_true, ne_eq] at *
      exact ⟨by omega, by omega, by omega⟩
    · refine ⟨⟨x+1,y,z⟩,⟨x,y+1,z⟩,?_⟩
      simp only [level, corners, mem_insert, mem_singleton, add_sub_cancel_right,
        Site.mk.injEq, true_and, and_true, true_or, or_true, ne_eq] at *
      exact ⟨by omega, by omega, by omega⟩
  rcases hl with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact up v w hs ht
  · obtain ⟨a,b,hab,ha,hb'⟩ := up w v hs ht
    exact ⟨a,b,hab,⟨ha.1,ha.2.2,ha.2.1⟩,hb'.1,hb'.2.2,hb'.2.1⟩

theorem missing {F : Finset Site} (hf : faces F) (hc : isConvex F)
    {p q : Site} (hp : p ∈ F) (hq : q ∉ F) (hl : level q=2) (hn : near p q) :
    ∃ r, level r=2 ∧ near r p ∧ near r q ∧ r ≠ q ∧ r ∉ F := by
  obtain ⟨u,v,huv,hup,hvp,huq,hvq⟩ := meet (hf p hp) hl hn (by rintro rfl; contradiction)
  have hr : rim F u v := ⟨⟨huv,p,hp,hup,hvp⟩,q,hq,hl,huq,hvq⟩
  have hh : tip F u ∨ tip F v := by
    by_cases ht : tip F u
    · exact Or.inl ht
    · right
      by_contra hn'
      exact hc u v hr ⟨degree_three hf hr.1 ht,degree_three hf (bond_symm hr.1) hn'⟩
  have aux (x : Site) (hxp : x ∈ corners p) (hxq : x ∈ corners q) (ht : tip F x) :
      ∃ r, level r=2 ∧ near r p ∧ near r q ∧ r ≠ q ∧ r ∉ F := by
    obtain ⟨r,hr,hxr,hrp,hrq⟩ := third (p := p) (q := q) (corner_level hl hxq)
    exact ⟨r, hr, same_vertex hxr hxp, same_vertex hxr hxq, hrq,
      fun hw => hrp (ExistsUnique.unique ((tip_single hf x).mp ht) ⟨hw,hxr⟩ ⟨hp,hxp⟩)⟩
  exact hh.elim (aux u hup huq) (aux v hvp hvq)


theorem around {n : ℕ} (P : Fin (n+1) → Prop)
    (step : ∀ i, P i ↔ P (finRotate (n+1) i)) (i : Fin (n+1)) :
    P i ↔ P 0 := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < n := by omega
    have e := step ⟨i, h.trans_le n.le_succ⟩
    rw [finRotate_of_lt h] at e
    exact e.symm.trans (ih (by omega))

def stable (F H : Finset Site) : Prop :=
  ∀ p ∈ H, ∀ q ∈ F, near p q → q ∈ H

def touches (H : Finset Site) (v : Site) : Prop := ∃ p ∈ H, v ∈ corners p

theorem border {F H : Finset Site} (hf : faces F)
    (hs : H ⊆ F) (hn : H.Nonempty) (hc : stable F H) :
    ∃ u v, rim F u v ∧ touches H u := by
  obtain ⟨p,hp,hmax⟩ := H.exists_max_image Site.x hn
  let q : Site := ⟨p.x+1,p.y-1,p.z⟩
  have hl := hf p (hs hp)
  have hq : level q = 2 := by
    unfold level at hl
    simp only [level,q]
    omega
  have ha : near p q := by simp only [near,close,q]; omega
  have hne : p ≠ q := by
    intro e
    have := congrArg Site.x e
    simp only [q] at this
    omega
  have hno : q ∉ F := by
    intro h
    have := hmax q (hc p hp q h ha)
    simp only [q] at this
    omega
  obtain ⟨u,v,huv,hu,hv,h1,h2⟩ := meet hl hq ha hne
  exact ⟨u,v,⟨⟨huv,p,hs hp,hu,hv⟩,q,hno,hq,h1,h2⟩,p,hp,hu⟩

theorem nonempty {F : Finset Site} (h : isBenzenoid F) : F.Nonempty := by
  obtain ⟨_,n,C,_,hC⟩ := h
  have e : rim F (C 0) (C (finRotate _ 0)) :=
    (hC _ _).mpr ⟨0, Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨p,hp,_⟩ := e.1.2
  exact ⟨p,hp⟩

set_option maxHeartbeats 900000 in
theorem connected {F H : Finset Site} (h : isBenzenoid F) (hs : H ⊆ F)
    (hn : H.Nonempty) (hc : stable F H) : F ⊆ H := by
  obtain ⟨hf,n,C,_,hC⟩ := h
  have along (u v : Site) (h : rim F u v) (hu : touches H u) : touches H v := by
    obtain ⟨p,hp,hpu⟩ := hu
    obtain ⟨q,hq,hqu,hqv⟩ := h.1.2
    exact ⟨q,hc p hp q hq (same_vertex hpu hqu),hqv⟩
  have step (i : Fin (n+3)) : touches H (C i) ↔ touches H (C (finRotate _ i)) := by
    have he := (hC (C i) (C (finRotate _ i))).2 ⟨i,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨along _ _ he, along _ _ (rim_symm he)⟩
  have circle (u v : Site) (hr : rim F u v) : touches H u ↔ touches H (C 0) := by
    obtain ⟨i,⟨e,_⟩ | ⟨_,e⟩⟩ := (hC u v).mp hr
    · rw [e]
      exact around (n := n+2) (fun j => touches H (C j)) step i
    · rw [e]
      exact around (n := n+2) (fun j => touches H (C j)) step (finRotate _ i)
  obtain ⟨a,b,he,ht⟩ := border hf hs hn hc
  have touchZero := (circle a b he).mp ht
  intro p hp
  by_contra hno
  have sub : F \ H ⊆ F := fun _ h' => (mem_sdiff.mp h').1
  have st : stable F (F \ H) := by
    intro r hr s hs' hn'
    exact mem_sdiff.mpr ⟨hs', fun h' => (mem_sdiff.mp hr).2
      (hc s h' r (sub hr) (near_symm hn'))⟩
  obtain ⟨u,v,hr,r,hr',hu⟩ := border hf sub ⟨p,mem_sdiff.mpr ⟨hp,hno⟩⟩ st
  obtain ⟨s,hs',hus⟩ := (circle u v hr).mpr touchZero
  exact (mem_sdiff.mp hr').2 (hc s hs' r (sub hr') (same_vertex hus hu))

def band (H : Finset Site) (X : Site → ℤ) (p : Site) : Prop :=
  (∃ a ∈ H, X a ≤ X p) ∧ (∃ b ∈ H, X p ≤ X b)

def inBox (H : Finset Site) (p : Site) : Prop :=
  band H Site.x p ∧ band H Site.y p ∧ band H Site.z p

def full (H : Finset Site) : Prop := ∀ p, level p=2 → inBox H p → p ∈ H

theorem band_neg (H : Finset Site) (X : Site → ℤ) (p : Site) :
    band H (fun u => -X u) p ↔ band H X p := by
  simp only [band, neg_le_neg_iff]
  exact and_comm

/- A choice of the three signed coordinate axes in the dual plane. -/
structure Axes where
  X : Site → ℤ
  Y : Site → ℤ
  Z : Site → ℤ
  K : ℤ
  inj : ∀ p q, X p=X q → Y p=Y q → Z p=Z q → p=q
  onto : ∀ x y z, ∃ p, X p=x ∧ Y p=y ∧ Z p=z
  plane : ∀ p, level p=2 ↔ X p + Y p + Z p = K
  dist : ∀ p q, near p q ↔ close (X p) (X q) ∧ close (Y p) (Y q) ∧ close (Z p) (Z q)
  bounds : ∀ H p, inBox H p ↔ band H X p ∧ band H Y p ∧ band H Z p

def axes : Axes where
  X := Site.x
  Y := Site.y
  Z := Site.z
  K := 2
  inj := fun _ _ => site_ext
  onto := fun x y z => ⟨⟨x,y,z⟩, rfl,rfl,rfl⟩
  plane := fun _ => Iff.rfl
  dist := fun _ _ => Iff.rfl
  bounds := fun _ _ => Iff.rfl

def Axes.rot (A : Axes) : Axes where
  X := A.Y
  Y := A.Z
  Z := A.X
  K := A.K
  inj := fun p q h k l => A.inj p q l h k
  onto := by
    intro x y z
    obtain ⟨p,a,b,c⟩ := A.onto z x y
    exact ⟨p,b,c,a⟩
  plane := by intro p; rw [A.plane]; omega
  dist := by intro p q; rw [A.dist]; tauto
  bounds := by intro H p; rw [A.bounds]; tauto

def Axes.swap (A : Axes) : Axes where
  X := A.X
  Y := A.Z
  Z := A.Y
  K := A.K
  inj := fun p q h k l => A.inj p q h l k
  onto := by
    intro x y z
    obtain ⟨p,a,b,c⟩ := A.onto x z y
    exact ⟨p,a,c,b⟩
  plane := by intro p; rw [A.plane]; omega
  dist := by intro p q; rw [A.dist]; tauto
  bounds := by intro H p; rw [A.bounds]; tauto

def Axes.rev (A : Axes) : Axes where
  X := fun p => -A.X p
  Y := fun p => -A.Y p
  Z := fun p => -A.Z p
  K := -A.K
  inj := fun p q h k l => A.inj p q (neg_injective h) (neg_injective k) (neg_injective l)
  onto := by
    intro x y z
    obtain ⟨p,a,b,c⟩ := A.onto (-x) (-y) (-z)
    exact ⟨p, by omega, by omega, by omega⟩
  plane := by intro p; rw [A.plane]; omega
  dist := by intro p q; rw [A.dist]; unfold close; omega
  bounds := by intro H p; rw [A.bounds, band_neg, band_neg, band_neg]


set_option maxHeartbeats 2500000 in
theorem fillAbove {F H : Finset Site} (hf : faces F) (hc : isConvex F)
    (hs : H ⊆ F) (hfull : full H) (A : Axes) {p q : Site}
    (hp : p ∈ H) (hq : q ∈ F) (hn : near p q)
    (hx : A.X q = A.X p + 1) (hmax : ∀ u ∈ H, A.X u ≤ A.X p)
    (n : ℕ) (t : Site) (ht : level t=2) (htx : A.X t=A.X q)
    (hty : A.Y t=A.Y q+n) (low : ∃ r ∈ insert q H, A.Z r ≤ A.Z t) : t ∈ F := by
  have plt := (A.plane p).mp (hf p (hs hp))
  have qlt := (A.plane q).mp (hf q hq)
  have npq := (A.dist p q).mp hn
  unfold close at npq
  induction n generalizing t with
  | zero =>
    have tlt := (A.plane t).mp ht
    have et := A.inj t q htx (by omega) (by omega)
    exact et.symm ▸ hq
  | succ n ih =>
    have tlt := (A.plane t).mp ht
    obtain ⟨r,hr,hrz⟩ := low
    have hr' : r ∈ H := by
      rcases mem_insert.mp hr with h | h
      · subst r
        omega
      · exact h
    have rlt := (A.plane r).mp (hf r (hs hr'))
    have hrx := hmax r hr'
    have fill (v : Site) (vl : level v=2) (vx : A.X v=A.X p)
        (vy : A.Y t ≤ A.Y v) (vy' : A.Y v ≤ A.Y t + 1) : v ∈ F := by
      have vlt := (A.plane v).mp vl
      apply hs
      apply hfull v vl
      exact (A.bounds H v).mpr
        ⟨⟨⟨p,hp,vx.ge⟩,⟨p,hp,vx.le⟩⟩,⟨⟨p,hp,by omega⟩,⟨r,hr',by omega⟩⟩,
          ⟨r,hr',by omega⟩,⟨p,hp,by omega⟩⟩
    obtain ⟨v,vx,vy,vz⟩ := A.onto (A.X p) (A.Y t) (A.Z t+1)
    have vl := (A.plane v).mpr (by omega)
    have hv := fill v vl vx vy.ge (by omega)
    have adj : near v t := (A.dist v t).mpr (by unfold close; omega)
    by_contra hout
    obtain ⟨w,wl,nv,nt,ne,hw⟩ := missing hf hc hv hout ht adj
    have wlt := (A.plane w).mp wl
    have nwv := (A.dist w v).mp nv
    have nwt := (A.dist w t).mp nt
    unfold close at nwv nwt
    have wx : A.X w=A.X q := by
      by_contra e
      exact hw (fill w wl (by omega) (by omega) (by omega))
    have wy : A.Y w ≠ A.Y t := fun e => ne (A.inj w t (by omega) e (by omega))
    exact hw (ih w wl wx (by omega) ⟨r,hr,by omega⟩)

set_option maxHeartbeats 900000 in
theorem upperCoordinate {F H : Finset Site} (hf : faces F) (hc : isConvex F)
    (hs : H ⊆ F) (hfull : full H) {p q t : Site}
    (hp : p ∈ H) (hq : q ∈ F) (hn : near p q) (ht : level t=2)
    (htb : inBox (insert q H) t) (hno : t ∉ F) (A : Axes) :
    ∃ u ∈ H, A.X t ≤ A.X u := by
  by_contra! hmax
  obtain ⟨x,y,z⟩ := (A.bounds _ _).mp htb
  obtain ⟨s,hs',hx⟩ := x.2
  have he : A.X t ≤ A.X q := by
    rcases mem_insert.mp hs' with e | h
    · subst s
      exact hx
    · exact ((hmax s h).not_ge hx).elim
  have n := (A.dist p q).mp hn
  unfold close at n
  have hxp := hmax p hp
  have hxq : A.X q = A.X p + 1 := by omega
  have htop : ∀ u ∈ H, A.X u ≤ A.X p := by
    intro u hu
    have := hmax u hu
    omega
  have hl := (A.plane t).mp ht
  have hq' := (A.plane q).mp (hf q hq)
  apply hno
  by_cases hy : A.Y q ≤ A.Y t
  · exact fillAbove hf hc hs hfull A hp hq hn hxq htop (A.Y t-A.Y q).toNat
      t ht (by omega) (by omega) z.1
  · exact fillAbove hf hc hs hfull A.swap hp hq hn hxq htop (A.Z t-A.Z q).toNat
      t ht (show A.X t = A.X q by omega)
      (show A.Z t = A.Z q + ((A.Z t-A.Z q).toNat:ℤ) by omega) y.1

theorem extendBox {F H : Finset Site} (hf : faces F) (hc : isConvex F)
    (hs : H ⊆ F) (hfull : full H) {p q : Site}
    (hp : p ∈ H) (hq : q ∈ F) (hn : near p q) :
    ∀ t, level t=2 → inBox (insert q H) t → t ∈ F := by
  intro t ht htb
  by_contra hno
  have sides (A : Axes) : band H A.X t := by
    have up := upperCoordinate hf hc hs hfull hp hq hn ht htb hno
    obtain ⟨u,hu,he⟩ := up A.rev
    change -A.X t ≤ -A.X u at he
    exact ⟨⟨u,hu,by omega⟩,up A⟩
  exact hno (hs (hfull t ht ⟨sides axes, sides axes.rot, sides axes.rot.rot⟩))

theorem absorb {H : Finset Site} {p t : Site} {X : Site → ℤ}
    (h : band H X p) (h' : band (insert p H) X t) : band H X t := by
  obtain ⟨⟨a,ha,hap⟩,⟨b,hb,hpb⟩⟩ := h
  obtain ⟨⟨c,hc,hct⟩,⟨d,hd,htd⟩⟩ := h'
  constructor
  · rcases mem_insert.mp hc with h | h
    · subst c
      exact ⟨a,ha,hap.trans hct⟩
    · exact ⟨c,h,hct⟩
  · rcases mem_insert.mp hd with h | h
    · subst d
      exact ⟨b,hb,htd.trans hpb⟩
    · exact ⟨d,h,htd⟩

set_option maxHeartbeats 900000 in
theorem boxLemma {F : Finset Site} (h : isBenzenoid F) (hc : isConvex F) : full F := by
  classical
  obtain ⟨a,ha⟩ := nonempty h
  let good (U : Finset Site) : Prop := ∀ t, level t=2 → inBox U t → t ∈ F
  let choices := F.powerset.filter fun U => a ∈ U ∧ good U
  have seed : ({a} : Finset Site) ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), mem_singleton_self _, ?_⟩
    intro t _ ht
    simp only [inBox, band, mem_singleton, exists_eq_left] at ht
    have he : t=a := site_ext (by omega) (by omega) (by omega)
    exact he.symm ▸ ha
  obtain ⟨H,hH,hmax⟩ := choices.exists_max_image Finset.card ⟨_,seed⟩
  obtain ⟨hsub,hx,hgood⟩ := mem_filter.mp hH
  have hs := mem_powerset.mp hsub
  have enlarge (q : Site) (hq : q ∈ F) (h' : good (insert q H)) : q ∈ H := by
    have hg : insert q H ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hq hs), mem_insert_of_mem hx, h'⟩
    have := hmax _ hg
    by_contra hn
    rw [card_insert_of_notMem hn] at this
    omega
  have hfull : full H := by
    intro q hq hbox
    apply enlarge q (hgood q hq hbox)
    intro t ht hb
    exact hgood t ht ⟨absorb hbox.1 hb.1, absorb hbox.2.1 hb.2.1, absorb hbox.2.2 hb.2.2⟩
  have st : stable F H := by
    intro p hp q hq hn
    exact enlarge q hq (extendBox h.1 hc hs hfull hp hq hn)
  have he := Finset.Subset.antisymm hs (connected h hs ⟨a,hx⟩ st)
  rw [← he]
  exact hfull


/- Coordinates on the box. Both changes of orientation are genuine
   equivalences on sites, including sites outside the chosen polygon. -/
def fits (m v : Site) : Prop :=
  (0 ≤ v.x ∧ v.x ≤ m.x) ∧ (0 ≤ v.y ∧ v.y ≤ m.y) ∧ (0 ≤ v.z ∧ v.z ≤ m.z)

def inner (m f : Site) : Prop :=
  (1 ≤ f.x ∧ f.x ≤ m.x) ∧ (1 ≤ f.y ∧ f.y ≤ m.y) ∧ (1 ≤ f.z ∧ f.z ≤ m.z)

def small (m : Site) (s : ℤ) := m.x < s ∧ m.y < s ∧ m.z < s
def wide (m : Site) (s : ℤ) := s ≤ m.y+m.z ∧ s ≤ m.z+m.x ∧ s ≤ m.x+m.y

structure Chart (F : Finset Site) where
  valid : faces F
  m : Site
  s : ℤ
  low : small m s
  high : wide m s
  col : ℤ
  color : col=1 ∨ col=0
  v : Site ≃ Site
  f : Site ≃ Site
  X : ∀ u, level (v u)=col ↔ level u=s
  Y : ∀ u, level (v u)=1-col ↔ level u=s-1
  region : ∀ p, f p ∈ F ↔ level p=s+1 ∧ inner m p
  incident : ∀ u p, under (v u) (f p) ↔ under u p
  edge : ∀ u w, level u=s → level w=s-1 → (lattice (v u) (v w) ↔ w ∈ down u)

def translate (d : Site) : Site ≃ Site where
  toFun u := ⟨u.x+d.x,u.y+d.y,u.z+d.z⟩
  invFun u := ⟨u.x-d.x,u.y-d.y,u.z-d.z⟩
  left_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)
  right_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)

def mirror (m : Site) : Site ≃ Site where
  toFun u := ⟨m.x-u.x,m.y-u.y,m.z-u.z⟩
  invFun u := ⟨m.x-u.x,m.y-u.y,m.z-u.z⟩
  left_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)
  right_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)

def turn : Site ≃ Site where
  toFun u := ⟨u.z,u.x,u.y⟩
  invFun u := ⟨u.y,u.z,u.x⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem bounds_exist (F : Finset Site) (hne : F.Nonempty) (X : Site → ℤ) :
    ∃ l r : ℤ, (∀ u ∈ F, l < X u ∧ X u ≤ r) ∧
      (∃ v ∈ F, X v=l+1) ∧ (∃ w ∈ F, X w=r) ∧
      ∀ u, band F X u ↔ l < X u ∧ X u ≤ r := by
  obtain ⟨v,hv,hmin⟩ := F.exists_min_image X hne
  obtain ⟨w,hw,hmax⟩ := F.exists_max_image X hne
  refine ⟨X v-1, X w, fun u hu => ⟨by have := hmin u hu; omega, hmax u hu⟩,
    ⟨v,hv,by omega⟩, ⟨w,hw,rfl⟩, ?_⟩
  intro u
  constructor
  · rintro ⟨⟨a,ha,hau⟩,⟨b,hb,hub⟩⟩
    have := hmin a ha
    exact ⟨by omega, hub.trans (hmax b hb)⟩
  · rintro ⟨hu,hu'⟩
    exact ⟨⟨v,hv,by omega⟩,w,hw,hu'⟩

set_option maxHeartbeats 1500000 in
theorem initial {F : Finset Site} (h : isBenzenoid F) (hc : isConvex F) :
    Nonempty (Chart F) := by
  have hn := nonempty h
  have hf := h.1
  obtain ⟨lx,rx,bx,⟨ax,hax,eax⟩,⟨px,hpx,epx⟩,ex⟩ := bounds_exist F hn Site.x
  obtain ⟨ly,ry,ybounds,⟨ay,hay,eay⟩,⟨py,hpy,epy⟩,ey⟩ := bounds_exist F hn Site.y
  obtain ⟨lz,rz,bz,⟨az,haz,eaz⟩,⟨pz,hpz,epz⟩,ez⟩ := bounds_exist F hn Site.z
  let d : Site := ⟨lx,ly,lz⟩
  let m : Site := ⟨rx-lx,ry-ly,rz-lz⟩
  let s := 1-lx-ly-lz
  have all (p : Site) (hp : p ∈ F) :
      p.x+p.y+p.z=2 ∧ (lx < p.x ∧ p.x ≤ rx) ∧ (ly < p.y ∧ p.y ≤ ry) ∧ (lz < p.z ∧ p.z ≤ rz) :=
    ⟨hf p hp, bx p hp, ybounds p hp, bz p hp⟩
  have lo : small m s := by
    have i := all px hpx
    have j := all py hpy
    have k := all pz hpz
    simp only [small,m,s]
    omega
  have hi : wide m s := by
    have i := all ax hax
    have j := all ay hay
    have k := all az haz
    simp only [wide,m,s]
    omega
  refine ⟨⟨hf,m,s,lo,hi,1,Or.inl rfl,translate d,translate d,?_,?_,?_,?_,?_⟩⟩
  · intro u
    change (u.x+lx)+(u.y+ly)+(u.z+lz)=1 ↔ level u=s
    unfold level s
    omega
  · intro u
    change (u.x+lx)+(u.y+ly)+(u.z+lz)=1-1 ↔ level u=s-1
    unfold level s
    omega
  · intro p
    have he : ∀ q, q ∈ F ↔ level q=2 ∧ inBox F q := by
      intro q
      constructor
      · intro hq
        exact ⟨hf q hq,(ex q).mpr (bx q hq),(ey q).mpr (ybounds q hq),(ez q).mpr (bz q hq)⟩
      · exact fun hh => boxLemma h hc q hh.1 hh.2
    rw [he]
    unfold inBox
    rw [ex,ey,ez]
    simp only [translate, Equiv.coe_fn_mk, d, m, s, inner, level]
    omega
  · intro u p
    simp only [under, translate, Equiv.coe_fn_mk, d]
    omega
  · intro u w h1 h2
    have hu : level (translate d u)=1 := by
      simp only [translate, Equiv.coe_fn_mk, d, level, s] at h1 ⊢
      omega
    have hw : level (translate d w)=0 := by
      simp only [translate, Equiv.coe_fn_mk, d, level, s] at h2 ⊢
      omega
    rw [lattice, down_iff (show level (translate d w) = level (translate d u)-1 by omega),
      down_iff (show level w = level u-1 by omega), hu, hw]
    simp only [translate, Equiv.coe_fn_mk, d, zero_ne_one, false_and, or_false, true_and]
    omega

set_option maxHeartbeats 900000 in
def Chart.rot {F : Finset Site} (G : Chart F) : Chart F where
  valid := G.valid
  m := ⟨G.m.y,G.m.z,G.m.x⟩
  s := G.s
  low := ⟨G.low.2.1,G.low.2.2,G.low.1⟩
  high := ⟨G.high.2.1,G.high.2.2,G.high.1⟩
  col := G.col
  color := G.color
  v := turn.trans G.v
  f := turn.trans G.f
  X := by
    intro u
    rw [Equiv.trans_apply, G.X]
    simp only [turn, Equiv.coe_fn_mk, level]
    omega
  Y := by
    intro u
    rw [Equiv.trans_apply, G.Y]
    simp only [turn, Equiv.coe_fn_mk, level]
    omega
  region := by
    intro p
    rw [Equiv.trans_apply, G.region]
    simp only [turn, Equiv.coe_fn_mk, level, inner]
    omega
  incident := by
    intro u p
    rw [Equiv.trans_apply, Equiv.trans_apply, G.incident]
    simp only [turn, Equiv.coe_fn_mk, under]
    tauto
  edge := by
    intro u w hu hw
    have h1 : level (turn u)=G.s := by simp only [turn, Equiv.coe_fn_mk, level] at *; omega
    have h2 : level (turn w)=G.s-1 := by simp only [turn, Equiv.coe_fn_mk, level] at *; omega
    rw [Equiv.trans_apply, Equiv.trans_apply, G.edge _ _ h1 h2,
      down_iff (show level (turn w) = level (turn u)-1 by omega),
      down_iff (show level w = level u-1 by omega)]
    simp only [turn, Equiv.coe_fn_mk]
    tauto

set_option maxHeartbeats 900000 in
def Chart.flip {F : Finset Site} (G : Chart F) : Chart F where
  valid := G.valid
  m := G.m
  s := level G.m-G.s+1
  low := by
    have h := G.high
    unfold wide at h
    unfold small level
    omega
  high := by
    have h := G.low
    unfold small at h
    unfold wide level
    omega
  col := 1-G.col
  color := by have := G.color; omega
  v := (mirror G.m).trans G.v
  f := (mirror ⟨G.m.x+1,G.m.y+1,G.m.z+1⟩).trans G.f
  X := by
    intro u
    rw [Equiv.trans_apply, G.Y]
    simp only [mirror, Equiv.coe_fn_mk, level]
    omega
  Y := by
    intro u
    rw [Equiv.trans_apply, show 1-(1-G.col)=G.col by omega, G.X]
    simp only [mirror, Equiv.coe_fn_mk, level]
    omega
  region := by
    intro p
    rw [Equiv.trans_apply, G.region]
    simp only [mirror, Equiv.coe_fn_mk, level, inner]
    omega
  incident := by
    intro u p
    rw [Equiv.trans_apply, Equiv.trans_apply, G.incident]
    simp only [mirror, Equiv.coe_fn_mk, under]
    omega
  edge := by
    intro u w hu hw
    have h1 : level (mirror G.m w)=G.s := by
      simp only [mirror, Equiv.coe_fn_mk, level] at hw ⊢
      omega
    have h2 : level (mirror G.m u)=G.s-1 := by
      simp only [mirror, Equiv.coe_fn_mk, level] at hu ⊢
      omega
    rw [Equiv.trans_apply, Equiv.trans_apply, show lattice (G.v (mirror G.m u)) (G.v (mirror G.m w)) ↔
      lattice (G.v (mirror G.m w)) (G.v (mirror G.m u)) from ⟨chain_symm,chain_symm⟩,
      G.edge _ _ h1 h2, down_iff (show level (mirror G.m u) = level (mirror G.m w)-1 by omega),
      down_iff (show level w = level u-1 by omega)]
    simp only [mirror, Equiv.coe_fn_mk]
    omega


def firstZero (u : Site) : Prop := u.x=0 ∨ u.y=0 ∨ u.z=0

theorem hit {F : Finset Site} (G : Chart F) (u p : Site)
    (hu : level u=G.s ∨ level u=G.s-1) (hp : G.f p ∈ F) :
    G.v u ∈ corners (G.f p) ↔ under u p := by
  have hl : level (G.v u)=1 ∨ level (G.v u)=0 := by
    have hcol := G.color
    rcases hu with h | h
    · have := (G.X u).mpr h
      omega
    · have := (G.Y u).mpr h
      omega
  exact ⟨fun h => (G.incident u p).mp (corner_under h),
    fun h => corner_of_under (G.valid _ hp) hl ((G.incident u p).mpr h)⟩

theorem fits_of_mem {F : Finset Site} (G : Chart F) {u : Site}
    (h : G.v u ∈ (benzenoid F).verts) : fits G.m u := by
  change G.v u ∈ F.biUnion corners at h
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp h
  obtain ⟨r,rfl⟩ := G.f.surjective p
  have h1 := (G.incident u r).mp (corner_under hv)
  have h2 := ((G.region r).mp hp).2
  unfold under at h1
  unfold inner at h2
  unfold fits
  omega

set_option maxHeartbeats 900000 in
theorem covering {m u : Site} {s : ℤ} (lo : small m s) (h : wide m s) (hu : level u=s) (hb : fits m u) :
    ∃ p, level p=s+1 ∧ inner m p ∧ under u p := by
  unfold small at lo
  unfold level at hu
  unfold wide at h
  unfold fits at hb
  by_cases hx : u.y ≥ 1 ∧ u.z ≥ 1 ∧ u.x < m.x
  · exact ⟨⟨u.x+1,u.y,u.z⟩, by simp only [level,inner,under]; omega⟩
  by_cases hy : u.x ≥ 1 ∧ u.z ≥ 1 ∧ u.y < m.y
  · exact ⟨⟨u.x,u.y+1,u.z⟩, by simp only [level,inner,under]; omega⟩
  exact ⟨⟨u.x,u.y,u.z+1⟩, by simp only [level,inner,under]; omega⟩

theorem Xmem {F : Finset Site} (G : Chart F) {u : Site}
    (hu : level u=G.s) (hb : fits G.m u) : G.v u ∈ (benzenoid F).verts := by
  obtain ⟨p,hl,hp,hi⟩ := covering G.low G.high hu hb
  have h := (G.region p).mpr ⟨hl,hp⟩
  change G.v u ∈ F.biUnion corners
  exact mem_biUnion.mpr ⟨G.f p,h,(hit G u p (Or.inl hu) h).mpr hi⟩

set_option maxHeartbeats 1800000 in
theorem Xtip {F : Finset Site} (G : Chart F) {u : Site}
    (hu : level u=G.s) (hb : fits G.m u) : tip F (G.v u) ↔ firstZero u := by
  rw [tip_single G.valid]
  constructor
  · intro ht
    by_contra hz
    have all (p : Site) (hp : level p=G.s+1 ∧ inner G.m p ∧ under u p) :
        G.f p ∈ F ∧ G.v u ∈ corners (G.f p) := by
      have h := (G.region p).mpr ⟨hp.1,hp.2.1⟩
      exact ⟨h,(hit G u p (Or.inl hu) h).mpr hp.2.2⟩
    have uniq (p q : Site)
        (hp : level p=G.s+1 ∧ inner G.m p ∧ under u p)
        (hq : level q=G.s+1 ∧ inner G.m q ∧ under u q) : p=q :=
      G.f.injective (ExistsUnique.unique ht (all p hp) (all q hq))
    have h := G.high
    unfold wide at h
    unfold level at hu
    unfold fits at hb
    unfold firstZero at hz
    by_cases hx : u.x = G.m.x
    · have he := uniq ⟨u.x,u.y+1,u.z⟩ ⟨u.x,u.y,u.z+1⟩
        (by simp only [level,inner,under]; omega) (by simp only [level,inner,under]; omega)
      simp only [Site.mk.injEq] at he
      omega
    by_cases hy : u.y = G.m.y
    · have he := uniq ⟨u.x+1,u.y,u.z⟩ ⟨u.x,u.y,u.z+1⟩
        (by simp only [level,inner,under]; omega) (by simp only [level,inner,under]; omega)
      simp only [Site.mk.injEq] at he
      omega
    have he := uniq ⟨u.x+1,u.y,u.z⟩ ⟨u.x,u.y+1,u.z⟩
      (by simp only [level,inner,under]; omega) (by simp only [level,inner,under]; omega)
    simp only [Site.mk.injEq] at he
    omega
  · intro hz
    obtain ⟨p,hl,hp,hi⟩ := covering G.low G.high hu hb
    have h := (G.region p).mpr ⟨hl,hp⟩
    refine ⟨G.f p, ⟨h,(hit G u p (Or.inl hu) h).mpr hi⟩, ?_⟩
    rintro q ⟨hq,hv⟩
    obtain ⟨r,rfl⟩ := G.f.surjective q
    have hr := (G.region r).mp hq
    have hru := (hit G u r (Or.inl hu) hq).mp hv
    simp only [under, inner, level, firstZero] at hz hl hp hi hu hr hru
    apply congrArg G.f
    apply site_ext <;> omega

theorem reverse_layer {F : Finset Site} (G : Chart F) {w : Site} (hw : level w=G.s-1) :
    level (mirror G.m w) = G.flip.s := by
  change level (mirror G.m w) = level G.m-G.s+1
  simp only [mirror, Equiv.coe_fn_mk, level] at hw ⊢
  omega

theorem reverse_box {m w : Site} (hb : fits m w) : fits m (mirror m w) := by
  simp only [fits, mirror, Equiv.coe_fn_mk] at hb ⊢
  omega

theorem reverse_v {F : Finset Site} (G : Chart F) (w : Site) :
    G.flip.v (mirror G.m w) = G.v w := by
  change G.v (mirror G.m (mirror G.m w)) = G.v w
  apply congrArg G.v
  exact (mirror G.m).left_inv w

theorem Ymem {F : Finset Site} (G : Chart F) {w : Site}
    (hw : level w=G.s-1) (hb : fits G.m w) : G.v w ∈ (benzenoid F).verts := by
  rw [← reverse_v G w]
  exact Xmem G.flip (reverse_layer G hw) (reverse_box hb)

theorem Ytip {F : Finset Site} (G : Chart F) {w : Site}
    (hw : level w=G.s-1) (hb : fits G.m w) :
    tip F (G.v w) ↔ w.x=G.m.x ∨ w.y=G.m.y ∨ w.z=G.m.z := by
  rw [← reverse_v G w, Xtip G.flip (reverse_layer G hw) (reverse_box hb)]
  simp only [firstZero, mirror, Equiv.coe_fn_mk]
  omega

set_option maxHeartbeats 1800000 in
theorem shared {m u w : Site} {s : ℤ} (lo : small m s) (h : wide m s)
    (hu : level u=s) (hb : fits m u) (hc : fits m w) (he : w ∈ down u) :
    ∃ p, level p=s+1 ∧ inner m p ∧ under u p ∧ under w p := by
  unfold small at lo
  simp only [down, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · simp only [level, wide, fits] at hu h hb hc
    by_cases hx : u.z ≥ 1 ∧ u.y < m.y
    · exact ⟨⟨u.x,u.y+1,u.z⟩, by simp only [level,inner,under]; omega⟩
    · exact ⟨⟨u.x,u.y,u.z+1⟩, by simp only [level,inner,under]; omega⟩
  · simp only [level, wide, fits] at hu h hb hc
    by_cases hx : u.z ≥ 1 ∧ u.x < m.x
    · exact ⟨⟨u.x+1,u.y,u.z⟩, by simp only [level,inner,under]; omega⟩
    · exact ⟨⟨u.x,u.y,u.z+1⟩, by simp only [level,inner,under]; omega⟩
  · simp only [level, wide, fits] at hu h hb hc
    by_cases hx : u.y ≥ 1 ∧ u.x < m.x
    · exact ⟨⟨u.x+1,u.y,u.z⟩, by simp only [level,inner,under]; omega⟩
    · exact ⟨⟨u.x,u.y+1,u.z⟩, by simp only [level,inner,under]; omega⟩

set_option maxHeartbeats 900000 in
theorem XYbond {F : Finset Site} (G : Chart F) {u w : Site}
    (hu : level u=G.s) (hb : fits G.m u) (hc : fits G.m w) (he : w ∈ down u) :
    bond F (G.v u) (G.v w) := by
  have hw : level w=G.s-1 := (down_level he).trans (by rw [hu])
  obtain ⟨p,hpl,hp,h1,h2⟩ := shared G.low G.high hu hb hc he
  have hh := (G.region p).mpr ⟨hpl,hp⟩
  exact ⟨(G.edge u w hu hw).mpr he, G.f p, hh, (hit G u p (Or.inl hu) hh).mpr h1,
    (hit G w p (Or.inr hw) hh).mpr h2⟩


set_option maxHeartbeats 900000 in
theorem neighborSum {F : Finset Site} (G : Chart F)
    (q : Site → ℝ) (hq : ∀ v, v ∉ (benzenoid F).verts → q v=0)
    (u : Site) (hu : level u=G.s) (hb : fits G.m u) :
    (∑ w ∈ neighbors (benzenoid F) (G.v u), q w) =
      q (G.v ⟨u.x-1,u.y,u.z⟩) +
        (q (G.v ⟨u.x,u.y-1,u.z⟩) + q (G.v ⟨u.x,u.y,u.z-1⟩)) := by
  classical
  have sub : neighbors (benzenoid F) (G.v u) ⊆ (down u).image G.v := by
    intro z hz
    obtain ⟨w,rfl⟩ := G.v.surjective z
    have he : bond F (G.v u) (G.v w) := (neighbor_iff.mp hz).2
    have hh := lattice_levels he.1
    have h1 := (G.X u).mpr hu
    have hw := (G.Y w).mp (by omega)
    exact mem_image.mpr ⟨w,(G.edge u w hu hw).mp he.1,rfl⟩
  have outside : ∀ z ∈ (down u).image G.v, z ∉ neighbors (benzenoid F) (G.v u) → q z=0 := by
    intro z hz hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    apply hq
    intro hm
    exact hn (neighbor_iff.mpr ⟨hm,XYbond G hu hb (fits_of_mem G hm) hw⟩)
  rw [sum_subset sub outside, sum_image G.v.injective.injOn]
  let a : Site := ⟨u.x-1,u.y,u.z⟩
  let b : Site := ⟨u.x,u.y-1,u.z⟩
  let c : Site := ⟨u.x,u.y,u.z-1⟩
  have ha : a ∉ ({b,c} : Finset Site) := by
    simp only [a,b,c,mem_insert,mem_singleton,Site.mk.injEq]
    omega
  have hbc : b ∉ ({c} : Finset Site) := by
    simp only [b,c,mem_singleton,Site.mk.injEq]
    omega
  change (∑ w ∈ ({a,b,c} : Finset Site), q (G.v w)) = _
  rw [sum_insert ha, sum_insert hbc, sum_singleton]

structure Shape (F : Finset Site) (a b c D : ℕ) where
  G : Chart F
  ha : 1 ≤ a
  hb : 1 ≤ b
  hc : 1 ≤ c
  lev : G.s = (a:ℤ)+b+c+D-1
  mx : G.m.x = (b:ℤ)+c+D-1
  my : G.m.y = (c:ℤ)+a+D-1
  mz : G.m.z = (a:ℤ)+b+D-1

def Shape.rot {F : Finset Site} {a b c D : ℕ} (P : Shape F a b c D) : Shape F b c a D where
  G := P.G.rot
  ha := P.hb
  hb := P.hc
  hc := P.ha
  lev := by
    change P.G.s = (b:ℤ)+c+a+D-1
    rw [P.lev]
    omega
  mx := P.my
  my := P.mz
  mz := P.mx

set_option maxHeartbeats 900000 in
theorem classify {F : Finset Site} (h : isBenzenoid F) (hc : isConvex F) :
    ∃ a b c D, Nonempty (Shape F a b c D) := by
  obtain ⟨G₀⟩ := initial h hc
  obtain ⟨G,hG⟩ : ∃ G : Chart F, 0 ≤ level G.m - 2*G.s + 1 := by
    by_cases h0 : 0 ≤ level G₀.m - 2*G₀.s + 1
    · exact ⟨G₀,h0⟩
    · exact ⟨G₀.flip, show 0 ≤ level G₀.m - 2*(level G₀.m-G₀.s+1)+1 by omega⟩
  have hl := G.low
  unfold small at hl
  unfold level at hG
  refine ⟨(G.s-G.m.x).toNat,(G.s-G.m.y).toNat,(G.s-G.m.z).toNat,
    (level G.m-2*G.s+1).toNat,⟨⟨G,by omega,by omega,by omega,?_,?_,?_,?_⟩⟩⟩ <;>
    unfold level <;> omega

end Geo


open Classical in
def colorTips (F : Finset Site) (color : ℤ) : Finset Site :=
  (benzenoid F).verts.filter fun u => level u=color ∧ tip F u

/- The data that a zero mode with nonzero entries on the spokes would give. -/
structure Source (F : Finset Site) where
  q : Site → ℝ
  E : Site → ℝ
  support : ∀ v, v ∉ (benzenoid F).verts → q v = 0
  equation : ∀ v ∈ (benzenoid F).verts, (∑ w ∈ neighbors (benzenoid F) v, q w) = E v
  vanishes : ∀ v, ¬tip F v → E v=0
  active : ∀ v, tip F v → E v ≠ 0
  signs : ∀ v w, tip F v → tip F w → consecutive F v w → E v + E w=0
  orthogonal : ∀ k, k=1 ∨ k=0 → (∑ v ∈ colorTips F k, E v*q v) = 0

namespace Geo.Shape

variable {F : Finset Site} {a b c D : ℕ} (P : Shape F a b c D)

theorem facts :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ P.G.s=(a:ℤ)+b+c+D-1 ∧
    P.G.m.x=(b:ℤ)+c+D-1 ∧ P.G.m.y=(c:ℤ)+a+D-1 ∧ P.G.m.z=(a:ℤ)+b+D-1 :=
  ⟨P.ha,P.hb,P.hc,P.lev,P.mx,P.my,P.mz⟩

def xp (t : ℕ) : Site := ⟨0,(c:ℤ)+t,P.G.m.z-t⟩
def yp (t : ℕ) : Site := ⟨P.G.m.x,t,(a:ℤ)-1-t⟩
def x (t : ℕ) : Site := P.G.v (P.xp t)
def y (t : ℕ) : Site := P.G.v (P.yp t)

theorem xloc {t : ℕ} (ht : t < a+D) : level (P.xp t)=P.G.s ∧ fits P.G.m (P.xp t) := by
  have h := P.facts
  simp only [xp,level,fits]
  omega

theorem yloc {t : ℕ} (ht : t < a) : level (P.yp t)=P.G.s-1 ∧ fits P.G.m (P.yp t) := by
  have h := P.facts
  simp only [yp,level,fits]
  omega

theorem xTip {t : ℕ} (ht : t < a+D) : tip F (P.x t) :=
  (Xtip P.G (P.xloc ht).1 (P.xloc ht).2).mpr (Or.inl rfl)

theorem yTip {t : ℕ} (ht : t < a) : tip F (P.y t) :=
  (Ytip P.G (P.yloc ht).1 (P.yloc ht).2).mpr (Or.inl rfl)

set_option maxHeartbeats 900000 in
theorem xPair {t : ℕ} (ht : t+1 < a+D) : consecutive F (P.x t) (P.x (t+1)) := by
  have h := P.facts
  have hl : t < a+D := by omega
  let w : Site := ⟨0,(c:ℤ)+t,P.G.m.z-t-1⟩
  have hw : level w=P.G.s-1 := by simp only [level,w]; omega
  have hw' : fits P.G.m w := by simp only [fits,w]; omega
  have hnt : ¬tip F (P.G.v w) := by
    rw [Ytip P.G hw hw']
    simp only [w]
    omega
  have e1 : w ∈ down (P.xp t) := by
    rw [down_iff (by simp only [level, w, xp]; omega)]
    simp only [w, xp]
    exact ⟨by omega, by omega, by omega⟩
  have e2 : w ∈ down (P.xp (t+1)) := by
    rw [down_iff (by simp only [level, w, xp]; omega)]
    simp only [w, xp]
    exact ⟨by omega, by omega, by omega⟩
  have ne : P.x t ≠ P.x (t+1) := by
    intro eq
    have hh := P.G.v.injective (show P.G.v (P.xp t) = P.G.v (P.xp (t+1)) from eq)
    simp only [xp, Site.mk.injEq] at hh
    omega
  exact ⟨ne, Or.inr ⟨P.G.v w,
    tip_rim P.G.valid (P.xTip hl) (XYbond P.G (P.xloc hl).1 (P.xloc hl).2 hw' e1), hnt,
    rim_symm (tip_rim P.G.valid (P.xTip ht) (XYbond P.G (P.xloc ht).1 (P.xloc ht).2 hw' e2))⟩⟩

set_option maxHeartbeats 900000 in
theorem yPair {t : ℕ} (ht : t+1 < a) : consecutive F (P.y t) (P.y (t+1)) := by
  have h := P.facts
  have hl : t < a := by omega
  let u : Site := ⟨P.G.m.x,(t:ℤ)+1,(a:ℤ)-1-t⟩
  have hu : level u=P.G.s := by simp only [level,u]; omega
  have hu' : fits P.G.m u := by simp only [fits,u]; omega
  have hnt : ¬tip F (P.G.v u) := by
    rw [Xtip P.G hu hu']
    simp only [firstZero,u]
    omega
  have e1 : P.yp t ∈ down u := by
    rw [down_iff (by simp only [level, yp, u]; omega)]
    simp only [yp, u]
    exact ⟨by omega, by omega, by omega⟩
  have e2 : P.yp (t+1) ∈ down u := by
    rw [down_iff (by simp only [level, yp, u]; omega)]
    simp only [yp, u]
    exact ⟨by omega, by omega, by omega⟩
  have ne : P.y t ≠ P.y (t+1) := by
    intro eq
    have hh := P.G.v.injective (show P.G.v (P.yp t) = P.G.v (P.yp (t+1)) from eq)
    simp only [yp, Site.mk.injEq] at hh
    omega
  exact ⟨ne, Or.inr ⟨P.G.v u,
    tip_rim P.G.valid (P.yTip hl) (bond_symm (XYbond P.G hu hu' (P.yloc hl).2 e1)), hnt,
    rim_symm (tip_rim P.G.valid (P.yTip ht) (bond_symm (XYbond P.G hu hu' (P.yloc ht).2 e2)))⟩⟩

theorem across (hf : faces F) {v w : Site} (ht : tip F v) (hb : bond F v w) : consecutive F v w := by
  have h := lattice_levels hb.1
  refine ⟨?_,Or.inl (tip_rim hf ht hb)⟩
  rintro rfl
  omega

theorem xSecond (t : ℕ) :
    P.rot.x t = P.G.v ⟨P.G.m.x-t,0,(a:ℤ)+t⟩ := rfl

theorem xThird (t : ℕ) :
    P.rot.rot.x t = P.G.v ⟨(b:ℤ)+t,P.G.m.y-t,0⟩ := rfl

theorem firstCorner : consecutive F (P.y 0) (P.rot.x 0) := by
  have h := P.facts
  have ha : 0 < a := P.ha
  apply across P.G.valid (P.yTip ha)
  rw [P.xSecond]
  apply bond_symm
  refine XYbond P.G ?_ ?_ (P.yloc ha).2 ?_
  all_goals simp only [level, fits, down, mem_insert, mem_singleton, yp, Site.mk.injEq] <;> omega

theorem lastCorner : consecutive F (P.y (a-1)) (P.rot.rot.x (c+D-1)) := by
  have h := P.facts
  have ha : a-1 < a := by omega
  apply across P.G.valid (P.yTip ha)
  rw [P.xThird]
  apply bond_symm
  refine XYbond P.G ?_ ?_ (P.yloc ha).2 ?_
  all_goals simp only [level, fits, down, mem_insert, mem_singleton, yp, Site.mk.injEq] <;> omega

variable (Q : Source F)

def anchor : ℝ := Q.E (P.x 0)

theorem anchor_ne : P.anchor Q ≠ 0 :=
  Q.active _ (P.xTip (show 0 < a+D by have := P.ha; omega))

theorem signX {t : ℕ} (ht : t < a+D) : Q.E (P.x t) = sgn t * P.anchor Q := by
  induction t with
  | zero => simp [sgn,anchor]
  | succ t ih =>
    have h := Q.signs _ _ (P.xTip (show t < a+D by omega)) (P.xTip ht) (P.xPair ht)
    rw [ih (by omega)] at h
    rw [sgn_succ]
    linarith only [h]

theorem signY {t : ℕ} (ht : t < a) : Q.E (P.y t) = -sgn t * P.rot.anchor Q := by
  induction t with
  | zero =>
    have h := Q.signs _ _ (P.yTip ht) (P.rot.xTip (show 0 < b+D by have := P.hb; omega)) P.firstCorner
    simp only [anchor,sgn,pow_zero,neg_one_mul]
    linarith only [h]
  | succ t ih =>
    have h := Q.signs _ _ (P.yTip (show t < a by omega)) (P.yTip ht) (P.yPair ht)
    rw [ih (by omega)] at h
    rw [sgn_succ]
    linarith only [h]

theorem coupled : P.rot.anchor Q = sgn (a+c+D) * P.rot.rot.anchor Q := by
  have h := P.facts
  have ha : a-1 < a := by omega
  have hc : c+D-1 < c+D := by omega
  have e := Q.signs _ _ (P.yTip ha) (P.rot.rot.xTip hc) P.lastCorner
  rw [P.signY Q ha, P.rot.rot.signX Q hc] at e
  have hs : sgn (a-1) * P.rot.anchor Q = sgn (c+D-1) * P.rot.rot.anchor Q := by
    linarith only [e]
  have hp : sgn (a-1) * sgn (c+D-1) = sgn (a+c+D) := by
    rw [← sgn_add, show a+c+D = (a-1+(c+D-1))+1+1 by omega, sgn_succ, sgn_succ, neg_neg]
  calc
    P.rot.anchor Q = sgn (a-1) * (sgn (a-1) * P.rot.anchor Q) := by
      rw [← mul_assoc, sgn_self, one_mul]
    _ = _ := by rw [hs, ← mul_assoc, hp]

theorem anchor2 : P.rot.anchor Q = sgn (b+c+D) * P.anchor Q := by
  have h := P.rot.rot.coupled Q
  change P.anchor Q = sgn (c+b+D) * P.rot.anchor Q at h
  rw [add_comm c b] at h
  rw [h, ← mul_assoc, sgn_self, one_mul]

theorem anchor3 : P.rot.rot.anchor Q = sgn (a+b) * P.anchor Q := by
  have h := P.coupled Q
  rw [P.anchor2 Q] at h
  have hs : sgn (a+c+D) * sgn (b+c+D) = sgn (a+b) := by
    rw [← sgn_add, show a+c+D+(b+c+D) = (a+b)+(c+D)+(c+D) by omega,
      sgn_add, sgn_add, mul_assoc, sgn_self, mul_one]
  calc
    _ = sgn (a+c+D)*(sgn (a+c+D)*P.rot.rot.anchor Q) := by
      rw [← mul_assoc, sgn_self, one_mul]
    _ = _ := by rw [← h, ← mul_assoc, hs]

theorem anchor_sq : P.rot.anchor Q * P.rot.anchor Q = P.anchor Q * P.anchor Q := by
  rw [P.anchor2 Q, mul_mul_mul_comm, sgn_self, one_mul]


def Xrow (i : ℕ) (j : ℤ) : Site := ⟨i,j,P.G.s-i-j⟩
def Yrow (i j : ℤ) : Site := ⟨i,j,P.G.s-1-i-j⟩
def valuesY (i j : ℤ) : ℝ := Q.q (P.G.v (P.Yrow i j))

theorem row_level (i : ℕ) (j : ℤ) : level (P.Xrow i j) = P.G.s := by
  simp only [level,Xrow]
  omega

set_option maxHeartbeats 1800000 in
theorem rowSign (i : ℕ) (j : ℤ) (hi : i < b+c+D)
    (hlo : (c:ℤ) ≤ i+j) (hhi : j < (c:ℤ)+a+D) (hb : fits P.G.m (P.Xrow i j)) :
    Q.E (P.G.v (P.Xrow i j)) = P.anchor Q * Sweep.forcing a c (a+b+c+D-1) i j := by
  have h := P.facts
  simp only [fits, Xrow] at hb
  by_cases hx : i=0
  · subst i
    have ht : j.toNat-c < a+D := by omega
    have e : P.G.v (P.Xrow 0 j) = P.x (j.toNat-c) := by
      unfold x
      apply congrArg P.G.v
      simp only [Xrow,xp,Site.mk.injEq]
      omega
    rw [e,P.signX Q ht]
    unfold Sweep.forcing
    rw [if_pos rfl, if_neg (show j ≠ 0 by omega),
      if_neg (show j ≠ (↑(a+b+c+D-1 : ℕ):ℤ)-(↑(0:ℕ):ℤ) by omega)]
    ring
  by_cases hy : j=0
  · subst j
    let t := b+c+D-1-i
    have ht : t < b+D := by unfold t; omega
    have e : P.G.v (P.Xrow i 0) = P.rot.x t := by
      rw [P.xSecond]
      apply congrArg P.G.v
      simp only [Xrow,t,Site.mk.injEq,true_and,and_true]
      exact ⟨by omega, by omega⟩
    rw [e,P.rot.signX Q ht, P.anchor2 Q, ← mul_assoc,
      sgn_pair (show t+(i+1) = b+c+D by unfold t; omega), sgn_succ]
    unfold Sweep.forcing
    rw [if_neg hx, if_pos rfl, if_neg (show (0:ℤ) ≠ (↑(a+b+c+D-1 : ℕ):ℤ)-i by omega)]
    ring
  by_cases hz : j = (↑(a+b+c+D-1 : ℕ):ℤ)-i
  · have ht : i-b < c+D := by omega
    have e : P.G.v (P.Xrow i j) = P.rot.rot.x (i-b) := by
      rw [P.xThird]
      apply congrArg P.G.v
      simp only [Xrow,Site.mk.injEq]
      omega
    rw [e,P.rot.rot.signX Q ht, P.anchor3 Q, ← mul_assoc,
      ← sgn_add, show i-b+(a+b)=i+a by omega]
    unfold Sweep.forcing
    rw [if_neg hx, if_neg hy, if_pos hz]
    ring
  · have hnt : ¬tip F (P.G.v (P.Xrow i j)) := by
      rw [Xtip P.G (P.row_level i j) hb]
      simp only [firstZero,Xrow]
      omega
    rw [Q.vanishes _ hnt]
    unfold Sweep.forcing
    rw [if_neg hx,if_neg hy,if_neg hz]
    ring

theorem field_zero (i j : ℤ) (h : ¬fits P.G.m (P.Yrow i j)) : P.valuesY Q i j = 0 := by
  apply Q.support
  exact fun hv => h (fits_of_mem P.G hv)

set_option maxHeartbeats 1800000 in
theorem fieldBoundary (i : ℕ) (j : ℤ) (hi : i < b+c+D)
    (hlo : (c:ℤ) ≤ i+j) (hhi : j < (c:ℤ)+a+D) :
    P.valuesY Q ((i:ℤ)-1) j + (P.valuesY Q i j + P.valuesY Q i (j-1)) =
      P.anchor Q * Sweep.forcing a c (a+b+c+D-1) i j := by
  have h := P.facts
  by_cases hb : fits P.G.m (P.Xrow i j)
  · have e := Q.equation _ (Xmem P.G (P.row_level i j) hb)
    rw [neighborSum P.G Q.q Q.support _ (P.row_level i j) hb, P.rowSign Q i j hi hlo hhi hb] at e
    have e1 : P.Yrow ((i:ℤ)-1) j = ⟨(P.Xrow i j).x-1,(P.Xrow i j).y,(P.Xrow i j).z⟩ := by
      simp only [Yrow,Xrow,Site.mk.injEq,true_and,and_true]
      omega
    have e2 : P.Yrow i (j-1) = ⟨(P.Xrow i j).x,(P.Xrow i j).y-1,(P.Xrow i j).z⟩ := by
      simp only [Yrow,Xrow,Site.mk.injEq,true_and,and_true]
      omega
    have e3 : P.Yrow i j = ⟨(P.Xrow i j).x,(P.Xrow i j).y,(P.Xrow i j).z-1⟩ := by
      simp only [Yrow,Xrow,Site.mk.injEq,true_and,and_true]
      omega
    unfold valuesY
    rw [e1,e2,e3, add_comm (Q.q (P.G.v ⟨(P.Xrow i j).x,(P.Xrow i j).y,(P.Xrow i j).z-1⟩))]
    exact e
  · simp only [fits, Xrow] at hb
    have hbad : j < 0 ∨ P.G.s - (i:ℤ) - j < 0 := by
      by_contra h'
      apply hb
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have f1 : ¬fits P.G.m (P.Yrow ((i:ℤ)-1) j) := by
      intro hf
      simp only [fits,Yrow] at hf
      rcases hbad with hbad | hbad <;> omega
    have f2 : ¬fits P.G.m (P.Yrow i j) := by
      intro hf
      simp only [fits,Yrow] at hf
      rcases hbad with hbad | hbad <;> omega
    have f3 : ¬fits P.G.m (P.Yrow i (j-1)) := by
      intro hf
      simp only [fits,Yrow] at hf
      rcases hbad with hbad | hbad <;> omega
    rw [P.field_zero Q _ _ f1, P.field_zero Q _ _ f2, P.field_zero Q _ _ f3]
    unfold Sweep.forcing
    rw [if_neg (show i ≠ 0 by rcases hbad with hbad | hbad <;> omega),
      if_neg (show j ≠ 0 by rcases hbad with hbad | hbad <;> omega),
      if_neg (show j ≠ (↑(a+b+c+D-1 : ℕ):ℤ)-i by rcases hbad with hbad | hbad <;> omega)]
    ring

def partSum : ℝ := ∑ t ∈ range a, Q.E (P.y t)*Q.q (P.y t)

set_option maxHeartbeats 900000 in
theorem string_value {d : ℕ} (hd : d ≤ D) :
    P.partSum Q = P.anchor Q * P.anchor Q * score a (b+D-d) (c+d) (sgn d) := by
  have h := P.facts
  have atStart (j : ℤ) : P.valuesY Q (-1) j = 0 := by
    apply P.field_zero
    simp only [Yrow,fits]
    omega
  have atEnd (t : ℤ) (ht : t < 0 ∨ (a:ℤ) ≤ t) : P.valuesY Q ((↑(b+c+D : ℕ):ℤ)-1) t=0 := by
    apply P.field_zero
    intro hf
    simp only [Yrow,fits] at hf
    rcases ht with ht | ht <;> omega
  have he := Sweep.result P.ha P.hb hd (P.anchor Q) (P.valuesY Q) atStart atEnd
    (fun i hi j hlo hhi => P.fieldBoundary Q i j hi hlo hhi)
  calc
    P.partSum Q = P.anchor Q * ∑ t ∈ range a, Sweep.endValues (b+c+D) (P.valuesY Q) t := by
      unfold partSum
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro t ht
      have hy : P.Yrow ((↑(b+c+D : ℕ):ℤ)-1) t = P.yp t := by
        simp only [Yrow,yp,Site.mk.injEq,true_and,and_true]
        exact ⟨by omega, by omega⟩
      rw [P.signY Q (mem_range.mp ht), P.anchor2 Q]
      unfold Sweep.endValues valuesY y
      rw [hy]
      ring
    _ = _ := by rw [he, mul_assoc]

def strip : Finset Site := (range a).image P.y

theorem injectY : Function.Injective P.y := by
  intro i j he
  have h := P.G.v.injective (show P.G.v (P.yp i) = P.G.v (P.yp j) from he)
  simp only [yp,Site.mk.injEq] at h
  omega

theorem memStrip (w : Site) : P.G.v w ∈ P.strip ↔
    level w=P.G.s-1 ∧ fits P.G.m w ∧ w.x=P.G.m.x := by
  have hh := P.facts
  constructor
  · intro he
    obtain ⟨t,ht,et⟩ := mem_image.mp he
    have ew := P.G.v.injective (show P.G.v (P.yp t) = P.G.v w from et)
    rw [← ew]
    exact ⟨(P.yloc (mem_range.mp ht)).1,(P.yloc (mem_range.mp ht)).2,rfl⟩
  · rintro ⟨hl,hb,hx⟩
    unfold level at hl
    unfold fits at hb
    refine mem_image.mpr ⟨w.y.toNat,mem_range.mpr (by omega),?_⟩
    unfold y
    apply congrArg P.G.v
    apply site_ext <;> simp only [yp] <;> omega

theorem memStrip2 (w : Site) : P.G.v w ∈ P.rot.strip ↔
    level w=P.G.s-1 ∧ fits P.G.m w ∧ w.y=P.G.m.y := by
  have h := P.rot.memStrip ⟨w.y,w.z,w.x⟩
  change P.G.v w ∈ P.rot.strip ↔
    level ⟨w.y,w.z,w.x⟩ = P.G.s-1 ∧ fits ⟨P.G.m.y,P.G.m.z,P.G.m.x⟩ ⟨w.y,w.z,w.x⟩ ∧
    w.y=P.G.m.y at h
  rw [h]
  simp only [level,fits]
  omega

theorem memStrip3 (w : Site) : P.G.v w ∈ P.rot.rot.strip ↔
    level w=P.G.s-1 ∧ fits P.G.m w ∧ w.z=P.G.m.z := by
  have h := P.rot.rot.memStrip ⟨w.z,w.x,w.y⟩
  change P.G.v w ∈ P.rot.rot.strip ↔
    level ⟨w.z,w.x,w.y⟩ = P.G.s-1 ∧ fits ⟨P.G.m.z,P.G.m.x,P.G.m.y⟩ ⟨w.z,w.x,w.y⟩ ∧
    w.z=P.G.m.z at h
  rw [h]
  simp only [level,fits]
  omega

set_option maxHeartbeats 900000 in
theorem allStrips : colorTips F (1-P.G.col) = P.strip ∪ P.rot.strip ∪ P.rot.rot.strip := by
  classical
  ext u
  obtain ⟨w,rfl⟩ := P.G.v.surjective u
  rw [colorTips, mem_filter, P.G.Y, mem_union, mem_union, P.memStrip, P.memStrip2, P.memStrip3]
  constructor
  · rintro ⟨hm,hl,ht⟩
    have hb := fits_of_mem P.G hm
    have hx := (Ytip P.G hl hb).mp ht
    tauto
  · intro h
    have hh : level w=P.G.s-1 ∧ fits P.G.m w ∧
        (w.x=P.G.m.x ∨ w.y=P.G.m.y ∨ w.z=P.G.m.z) := by tauto
    exact ⟨Ymem P.G hh.1 hh.2.1,hh.1,(Ytip P.G hh.1 hh.2.1).mpr hh.2.2⟩

set_option maxHeartbeats 900000 in
theorem strip_sums :
    P.partSum Q + P.rot.partSum Q + P.rot.rot.partSum Q = 0 := by
  have hw := P.G.high
  unfold wide at hw
  have h12 : Disjoint P.strip P.rot.strip := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨w,rfl⟩ := P.G.v.surjective u
    rw [P.memStrip] at hu
    rw [P.memStrip2] at hv
    unfold level fits at hu hv
    omega
  have h3 : Disjoint (P.strip ∪ P.rot.strip) P.rot.rot.strip := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨w,rfl⟩ := P.G.v.surjective u
    rw [mem_union,P.memStrip,P.memStrip2] at hu
    rw [P.memStrip3] at hv
    unfold level fits at hu hv
    omega
  have hcol := P.G.color
  have h := Q.orthogonal (1-P.G.col) (by omega)
  rw [P.allStrips, sum_union h3, sum_union h12] at h
  unfold strip at h
  rw [sum_image P.injectY.injOn, sum_image P.rot.injectY.injOn,
    sum_image P.rot.rot.injectY.injOn] at h
  exact h

include P Q in
theorem noSource : False := by
  have sum := P.strip_sums Q
  have hz (d : ℕ) (hd : d ≤ D) :
      score a (b+D-d) (c+d) (sgn d) + score b (c+D-d) (a+d) (sgn d) +
        score c (a+D-d) (b+d) (sgn d) = 0 := by
    rw [P.string_value Q hd, P.rot.string_value Q hd, P.rot.rot.string_value Q hd,
      P.rot.anchor_sq Q, P.anchor_sq Q, ← mul_add, ← mul_add] at sum
    exact (mul_eq_zero.mp sum).resolve_left (mul_ne_zero (P.anchor_ne Q) (P.anchor_ne Q))
  have ha := P.ha
  have hb := P.hb
  have hc := P.hc
  cases D with
  | zero =>
    apply score_ne ha hb hc
    simpa only [totalScore, sgn, pow_zero, Nat.add_zero, Nat.sub_zero] using hz 0 le_rfl
  | succ d =>
    have h := hz 1 (by omega)
    rw [show sgn 1 = -1 by simp [sgn]] at h
    have h1 := score_neg (a := a) (b := b+d.succ-1) (c := c+1) ha (by omega) (by omega)
    have h2 := score_neg (a := b) (b := c+d.succ-1) (c := a+1) hb (by omega) (by omega)
    have h3 := score_neg (a := c) (b := a+d.succ-1) (c := b+1) hc (by omega) (by omega)
    linarith only [h,h1,h2,h3]

end Geo.Shape


namespace Perimeter

variable {F : Finset Site} {h : ℕ} {H : Fin (h+2) → Site}

theorem space_iff {U : Type} {G : Graph U} {m : U → ℝ} :
    m ∈ zeroSpace G ↔ (∀ v, v ∉ G.verts → m v=0) ∧
      ∀ v ∈ G.verts, (∑ w ∈ neighbors G v, m w) = 0 := Iff.rfl

theorem finiteSpace {U : Type} (G : Graph U) : FiniteDimensional ℝ (zeroSpace G) := by
  classical
  let f : (zeroSpace G) →ₗ[ℝ] (↥(G.verts) → ℝ) :=
    { toFun := fun q v => q.val v.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective f
  intro q r e
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ G.verts
  · exact congrFun e ⟨v,hv⟩
  · rw [(space_iff.mp q.property).1 _ hv, (space_iff.mp r.property).1 _ hv]

theorem rotate_ne (i : Fin (h+2)) : finRotate (h+2) i ≠ i := by
  apply Equiv.Perm.mem_support.mp
  rw [support_finRotate]
  exact mem_univ _

theorem rotate_back_ne (i : Fin (h+2)) : i ≠ (finRotate (h+2)).symm i := by
  intro he
  apply rotate_ne i
  exact (congrArg (finRotate (h+2)) he).trans ((finRotate (h+2)).apply_symm_apply i)

theorem memH (ord : cyclicTips F H) (i : Fin (h+2)) : H i ∈ (benzenoid F).verts :=
  Geo.tip_mem ((ord.2.1 _).mpr ⟨i,rfl⟩)

open Classical in
theorem mem_neighbors_iff {U : Type} {G : Graph U} {v w : U} :
    w ∈ neighbors G v ↔ w ∈ G.verts ∧ G.adj v w := by
  unfold neighbors
  exact Finset.mem_filter

open Classical in
theorem sum_neighbors {U : Type} {G : Graph U} (v : U) (f : U → ℝ) :
    (∑ w ∈ neighbors G v, f w) = ∑ w ∈ G.verts, if G.adj v w then f w else 0 := by
  unfold neighbors
  rw [Finset.sum_filter]

theorem atOuter (F : Finset Site) (H : Fin (h+2) → Site) (i : Fin (h+2)) :
    neighbors (altan F H) (outer i) = {spoke i, spoke (finRotate _ i)} := by
  ext u
  rw [mem_neighbors_iff]
  rcases u with v | (j | j) <;>
    simp [altan,outer,spoke,altBond]

theorem atSpoke (ord : cyclicTips F H) (i : Fin (h+2)) :
    neighbors (altan F H) (spoke i) =
      {original (H i), outer i, outer ((finRotate _).symm i)} := by
  ext u
  rw [mem_neighbors_iff]
  rcases u with v | (j | j)
  · simp only [altan,spoke,outer,original,inl_mem_disjSum,altBond,
      mem_insert,mem_singleton,Sum.inl.injEq,Sum.inl_ne_inr,or_false]
    constructor
    · exact fun hv => hv.2.symm
    · rintro rfl
      exact ⟨memH ord i,rfl⟩
  · simp [altan,spoke,outer,original,altBond]
  · have hr : i=finRotate (h+2) j ↔ j=(finRotate (h+2)).symm i := by
      constructor
      · rintro rfl
        exact ((finRotate (h+2)).symm_apply_apply j).symm
      · rintro rfl
        exact ((finRotate (h+2)).apply_symm_apply i).symm
    simp only [altan,spoke,outer,original,inr_mem_disjSum,mem_univ,
      true_and,altBond,mem_insert,mem_singleton,Sum.inr.injEq,Sum.inr_ne_inl,false_or]
    rw [hr, show i=j ↔ j=i from eq_comm]

def old {n : ℕ} (m : AltSite n → ℝ) (v : Site) : ℝ := m (original v)
def signal (H : Fin (h+2) → Site) (m : AltSite (h+2) → ℝ) (v : Site) : ℝ :=
  -(∑ i, if H i = v then m (spoke i) else 0)

set_option maxHeartbeats 900000 in
theorem oldSum (F : Finset Site) (H : Fin (h+2) → Site) (m : AltSite (h+2) → ℝ) (v : Site) :
    (∑ w ∈ neighbors (altan F H) (original v), m w) =
      (∑ w ∈ neighbors (benzenoid F) v, old m w) - signal H m v := by
  unfold signal
  rw [sub_neg_eq_add, sum_neighbors, sum_neighbors]
  change (∑ w ∈ (benzenoid F).verts.disjSum (Finset.univ.disjSum Finset.univ), _) = _
  rw [Finset.sum_disjSum, Finset.sum_disjSum]
  rw [Finset.sum_eq_zero (fun j (_ : j ∈ (Finset.univ : Finset (Fin (h+2)))) =>
    if_neg (show ¬ (altan F H).adj (original v) (Sum.inr (Sum.inr j)) from id)), add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hb : bond F v w
    · rw [if_pos (show (altan F H).adj (original v) (Sum.inl w) from hb),
        if_pos (show (benzenoid F).adj v w from hb)]; rfl
    · rw [if_neg (show ¬ (altan F H).adj (original v) (Sum.inl w) from hb),
        if_neg (show ¬ (benzenoid F).adj v w from hb)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : H i = v
    · rw [if_pos (show (altan F H).adj (original v) (Sum.inr (Sum.inl i)) from hi),
        if_pos hi]; rfl
    · rw [if_neg (show ¬ (altan F H).adj (original v) (Sum.inr (Sum.inl i)) from hi),
        if_neg hi]

theorem signalAt (ord : cyclicTips F H) (m : AltSite (h+2) → ℝ) (i : Fin (h+2)) :
    signal H m (H i) = -m (spoke i) := by
  unfold signal
  rw [sum_eq_single_of_mem i (mem_univ i), if_pos rfl]
  intro j _ hne
  exact if_neg (fun e => hne (ord.1 e))

theorem silent (ord : cyclicTips F H) (m : AltSite (h+2) → ℝ) (v : Site)
    (hv : ¬tip F v) : signal H m v=0 := by
  unfold signal
  have hh (i : Fin (h+2)) : H i ≠ v := fun e => hv ((ord.2.1 v).mpr ⟨i,e⟩)
  simp [hh]

variable {m : AltSite (h+2) → ℝ}

theorem xEq (hm : m ∈ zeroSpace (altan F H)) (i : Fin (h+2)) :
    m (spoke i) + m (spoke (finRotate _ i)) = 0 := by
  have h' := (space_iff.mp hm).2 (outer i) (by simp [outer,altan])
  have hne : spoke i ∉ ({spoke (finRotate _ i)} : Finset (AltSite (h+2))) := by
    simp only [mem_singleton,spoke,Sum.inr.injEq,Sum.inl.injEq]
    exact (rotate_ne i).symm
  rw [atOuter, sum_insert hne, sum_singleton] at h'
  exact h'

theorem spokeEq (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H)) (i : Fin (h+2)) :
    old m (H i) + (m (outer i) + m (outer ((finRotate _).symm i)))=0 := by
  have e := (space_iff.mp hm).2 (spoke i) (by simp [spoke,altan])
  have h1 : original (H i) ∉ ({outer i,outer ((finRotate _).symm i)} : Finset (AltSite (h+2))) :=
    by simp [original,outer]
  have h2 : outer i ∉ ({outer ((finRotate _).symm i)} : Finset (AltSite (h+2))) := by
    simp only [mem_singleton,outer,Sum.inr.injEq]
    exact rotate_back_ne i
  rw [atSpoke ord, sum_insert h1, sum_insert h2, sum_singleton] at e
  exact e

theorem supported (hm : m ∈ zeroSpace (altan F H)) (v : Site)
    (hv : v ∉ (benzenoid F).verts) : old m v=0 :=
  (space_iff.mp hm).1 (original v) (by simpa [original,altan] using hv)

theorem originalEq (hm : m ∈ zeroSpace (altan F H)) (v : Site)
    (hv : v ∈ (benzenoid F).verts) :
    (∑ w ∈ neighbors (benzenoid F) v, old m w) = signal H m v := by
  have he := (space_iff.mp hm).2 (original v) (by simpa [original,altan] using hv)
  rw [oldSum, sub_eq_zero] at he
  exact he

theorem signalSigns (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H)) (v w : Site)
    (hv : tip F v) (hw : tip F w) (hvw : consecutive F v w) :
    signal H m v + signal H m w = 0 := by
  obtain ⟨i,rfl⟩ := (ord.2.1 v).mp hv
  obtain ⟨j,rfl⟩ := (ord.2.1 w).mp hw
  rw [signalAt ord, signalAt ord]
  rcases (ord.2.2 i j).mp hvw with h | h
  · subst j
    linarith only [xEq hm i]
  · subst i
    linarith only [xEq hm j]

set_option maxHeartbeats 900000 in
theorem wholeSum (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H)) :
    (∑ v ∈ (benzenoid F).verts, signal H m v * old m v) = 0 := by
  let r := finRotate (h+2)
  calc
    _ = ∑ v ∈ (benzenoid F).verts, ∑ i, -((if H i = v then m (spoke i) else 0) * old m v) := by
      refine sum_congr rfl ?_
      intro v _
      rw [signal, neg_mul, sum_mul, sum_neg_distrib]
    _ = ∑ i, -(m (spoke i)*old m (H i)) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_eq_single_of_mem (H i) (memH ord i), if_pos rfl]
      intro v _ hv
      rw [if_neg (Ne.symm hv), zero_mul, neg_zero]
    _ = ∑ i, (m (spoke i)*m (outer i) + m (spoke i)*m (outer (r.symm i))) := by
      refine sum_congr rfl ?_
      intro i _
      have he : old m (H i) + (m (outer i) + m (outer (r.symm i))) = 0 := spokeEq ord hm i
      linear_combination -m (spoke i) * he
    _ = ∑ i, (m (spoke i) + m (spoke (r i)))*m (outer i) := by
      simp only [add_mul, sum_add_distrib]
      have he := Equiv.sum_comp r (fun i => m (spoke i)*m (outer (r.symm i)))
      simp only [Equiv.symm_apply_apply] at he
      rw [he]
    _ = 0 := by
      apply sum_eq_zero
      intro i _
      rw [show m (spoke i) + m (spoke (r i)) = 0 from xEq hm i, zero_mul]


set_option maxHeartbeats 1800000 in
theorem oneColor (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H)) (k : ℤ)
    (hk : k=1 ∨ k=0) :
    (∑ v ∈ colorTips F k, signal H m v * old m v) = 0 := by
  classical
  let s := (benzenoid F).verts
  let f (v : Site) := signal H m v * old m v
  let g (v w : Site) := if bond F v w then old m w * old m v else 0
  have row (v : Site) (hv : v ∈ s) : f v = ∑ w ∈ s, g v w := by
    unfold f
    rw [← originalEq hm v hv, sum_mul, sum_neighbors]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : bond F v w <;> simp [g, benzenoid, h]
  have same (v w : Site) :
      (if level v=k then g v w else 0) = (if ¬level w=k then g w v else 0) := by
    by_cases e : bond F v w
    · have e' := Geo.bond_symm e
      have hcol := Geo.lattice_levels e.1
      have he : level v=k ↔ ¬level w=k := by omega
      by_cases hv : level v=k
      · rw [if_pos hv, if_pos (he.mp hv)]
        simp only [g, if_pos e, if_pos e', mul_comm]
      · rw [if_neg hv, if_neg (mt he.mpr hv)]
    · have e' : ¬bond F w v := fun h' => e (Geo.bond_symm h')
      simp only [g, if_neg e, if_neg e', ite_self]
  have expandSum (P : Site → Prop) [DecidablePred P] :
      (∑ v ∈ s with P v, f v) = ∑ v ∈ s, ∑ w ∈ s, if P v then g v w else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro v hv
    by_cases hp : P v
    · simp only [if_pos hp, row v hv]
    · simp only [if_neg hp, sum_const_zero]
  have half : (∑ v ∈ s with level v=k, f v) = (∑ v ∈ s with ¬level v=k, f v) := by
    rw [expandSum, expandSum, sum_comm]
    refine sum_congr rfl ?_
    intro w _
    exact sum_congr rfl fun v _ => same v w
  have total : (∑ v ∈ s, f v) = 0 := wholeSum ord hm
  rw [← sum_filter_add_sum_filter_not s (fun v => level v=k) f, ← half] at total
  have eq : (∑ v ∈ s with level v=k, f v) = 0 := by linarith only [total]
  refine Eq.trans ?_ eq
  apply sum_subset
  · intro v hv
    have he := mem_filter.mp hv
    exact mem_filter.mpr ⟨he.1,he.2.1⟩
  · intro v hv hn
    have he := mem_filter.mp hv
    have hnot : ¬tip F v := fun ht => hn (mem_filter.mpr ⟨he.1,he.2,ht⟩)
    change signal H m v * old m v = 0
    rw [silent ord m v hnot, zero_mul]

set_option maxHeartbeats 900000 in
theorem contract (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F H)
    (hm : m ∈ zeroSpace (altan F H)) (i : Fin (h+2)) : m (spoke i) = 0 := by
  by_contra hi
  have step (j : Fin (h+2)) : m (spoke j)=0 ↔ m (spoke (finRotate _ j))=0 := by
    have he := xEq hm j
    constructor <;> intro h' <;> linarith only [he,h']
  have active (v : Site) (hv : tip F v) : signal H m v ≠ 0 := by
    obtain ⟨j,rfl⟩ := (ord.2.1 v).mp hv
    rw [signalAt ord, neg_ne_zero]
    intro hj
    have all := Geo.around (n := h+1) (fun t => m (spoke t)=0) step
    exact hi ((all i).mpr ((all j).mp hj))
  let Q : Source F :=
    ⟨old m,signal H m,supported hm,originalEq hm,silent ord m,active,
      signalSigns ord hm,oneColor ord hm⟩
  obtain ⟨a,b,c,D,⟨P⟩⟩ := Geo.classify hF hc
  exact Geo.Shape.noSource P Q

theorem restrictMode (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F H)
    (hm : m ∈ zeroSpace (altan F H)) : old m ∈ zeroSpace (benzenoid F) := by
  apply space_iff.mpr
  refine ⟨supported hm, ?_⟩
  intro v hv
  rw [originalEq hm v hv]
  simp [signal, contract hF hc ord hm]

def contraction (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F H) :
    (zeroSpace (altan F H)) →ₗ[ℝ] ((zeroSpace (benzenoid F)) × ℝ) where
  toFun z := (⟨old z.val, restrictMode hF hc ord z.property⟩, z.val (outer 0))
  map_add' := by
    intro u v
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  map_smul' := by
    intro c u
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

set_option maxHeartbeats 900000 in
theorem contraction_injective (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F H) :
    Function.Injective (contraction hF hc ord) := by
  intro p q he
  have hx (i : Fin (h+2)) : p.val (spoke i) = q.val (spoke i) :=
    (contract hF hc ord p.property i).trans (contract hF hc ord q.property i).symm
  have hold : old p.val = old q.val := congrArg (fun z : (zeroSpace (benzenoid F)) × ℝ => z.1.val) he
  have hy0 : p.val (outer 0) = q.val (outer 0) := congrArg Prod.snd he
  have hy (i : Fin (h+2)) :
      p.val (outer i)=q.val (outer i) ↔
        p.val (outer (finRotate _ i)) = q.val (outer (finRotate _ i)) := by
    have ep := spokeEq ord p.property (finRotate _ i)
    have eq := spokeEq ord q.property (finRotate _ i)
    rw [Equiv.symm_apply_apply, hold] at ep
    rw [Equiv.symm_apply_apply] at eq
    constructor <;> intro h' <;> linarith only [ep,eq,h']
  apply Subtype.ext
  funext v
  rcases v with w | (j | j)
  · exact congrFun hold w
  · exact hx j
  · exact (Geo.around (n := h+1) (fun i => p.val (outer i) = q.val (outer i)) hy j).mpr hy0

theorem bound (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F H) :
    nullity (altan F H) ≤ nullity (benzenoid F) + 1 := by
  have : FiniteDimensional ℝ (zeroSpace (benzenoid F)) := finiteSpace _
  have hle := LinearMap.finrank_le_finrank_of_injective (contraction_injective hF hc ord)
  rw [Module.finrank_prod, Module.finrank_self] at hle
  exact hle

theorem length_at_least_two {n : ℕ} {L : Fin n → Site}
    (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F L) : 2 ≤ n := by
  obtain ⟨a,b,c,D,⟨P⟩⟩ := Geo.classify hF hc
  have hx : 0 < a+D := by have := P.ha; omega
  have hy : 0 < a := P.ha
  obtain ⟨i,hi⟩ := (ord.2.1 _).mp (P.xTip hx)
  obtain ⟨j,hj⟩ := (ord.2.1 _).mp (P.yTip hy)
  have h1 : level (P.x 0) = P.G.col := (P.G.X _).mpr (P.xloc hx).1
  have h2 : level (P.y 0) = 1-P.G.col := (P.G.Y _).mpr (P.yloc hy).1
  have hne : i.val ≠ j.val := by
    intro e
    have he := hi.symm.trans ((congrArg L (Fin.ext e)).trans hj)
    rw [he] at h1
    omega
  have ilt := i.isLt
  have jlt := j.isLt
  omega

theorem generalBound {n : ℕ} {L : Fin n → Site}
    (hF : isBenzenoid F) (hc : isConvex F) (ord : cyclicTips F L) :
    nullity (altan F L) ≤ nullity (benzenoid F) + 1 := by
  have hn := length_at_least_two hF hc ord
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  exact bound hF hc ord

end Perimeter

end

end OMA.S_altan_convex_benzenoid_excess_nullity

theorem OMA.solution : type_of% @OMA.S_altan_convex_benzenoid_excess_nullity.main := by
  intro F h H hF hc ord
  exact OMA.S_altan_convex_benzenoid_excess_nullity.Perimeter.generalBound hF hc ord

