import OMAReductions.R_oeis_a394258_R1_H1_R2
/-! Extends @xstreck1's short-gap bound (PR 222068) from six to twelve.
A prime-complete sum of two distinct powers of two has a positive smaller
exponent and exponent difference one or three. For a difference of two
powers a second obstruction follows by factoring 2^t−1 when t is two
modulo four. These exclusions eliminate every possible third member. -/

namespace OMA.FiberGap
open OMA.S_oeis_a394258

lemma three_residues (v : ℕ) :
    3^v%80=1 ∨ 3^v%80=3 ∨ 3^v%80=9 ∨ 3^v%80=27 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

lemma odd_two_residues (k : ℕ) : 2^(2*k+1)%5=2 ∨ 2^(2*k+1)%5=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega, pow_add, Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

/-- An odd power of two plus one cannot be a power of three above nine.
The order of three modulo 80 is four. -/
lemma two_succ_not_three {t v : ℕ} (ht : 4 ≤ t) : 2^t+1 ≠ 3^v := by
  have h16 : 16 ∣ 2^t := pow_dvd_pow 2 ht
  have h5 : ¬5 ∣ 2^t := fun hd =>
    (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  have h := Nat.mod_add_div (3^v) 80
  intro he
  rcases three_residues v with hh|hh|hh|hh <;> omega

/-- A prime-complete number cannot be a power of two times 2^t+1 when t is
odd and at least five. In particular this rules out a family of nearby
power-of-two neighbours in the problem's prime gaps. -/
theorem no_odd_power_neighbour {k t : ℕ} (ht : 4 ≤ t) (ho : Odd t)
    (hc : PrimeComplete (2^k*(2^t+1))) : False := by
  have h5 : ¬ 5 ∣ 2^k*(2^t+1) := by
    intro h
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h with h|h
    · exact (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
    · obtain ⟨z,hz⟩ := ho
      have he : t=2*z+1 := by omega
      rw [he] at h
      rcases odd_two_residues z with hz|hz <;> omega
  have even : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have odd : ¬ 2 ∣ 2^t+1 := by omega
  have unique : ∀ r : ℕ, r.Prime → r ∣ 2^t+1 → r=3 := by
    intro r hr hd
    have hm : r ∣ 2^k*(2^t+1) := dvd_mul_of_dvd_right hd _
    have br : r < 5 := by
      by_contra! hh
      exact h5 (hc.2 r 5 hr (by decide) hh hm)
    have := hr.two_le
    interval_cases r <;> first | rfl | contradiction | (exfalso; revert hr; decide)
  let v := (2^t+1).primeFactorsList.length
  have eq : 2^t+1=3^v := Nat.eq_prime_pow_of_unique_prime_dvd (by positivity) (fun hr hd => unique _ hr hd)
  exact two_succ_not_three ht eq
lemma even_two_residue (k : ℕ) : 2^(2*k)%3=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, pow_add, Nat.mul_mod, ih]
    decide

lemma binomial_shape {k t : ℕ} (ht : 0 < t) (hc : PrimeComplete (2^k*(2^t+1))) :
    0 < k ∧ (t=1 ∨ t=3) := by
  have h2 : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 2^t+1 := by omega
  have hbig : 1 < 2^t+1 := by
    have hp : 0 < 2^t := pow_pos (by decide) _
    omega
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (n := 2^t+1) (by omega)
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! hx
    obtain rfl : r=2 := by omega
    exact hodd hrd
  have hrm : r ∣ 2^k*(2^t+1) := dvd_mul_of_dvd_right hrd _
  have h3 := hc.2 r 3 hr Nat.prime_three hr3 hrm
  have h2m := hc.2 r 2 hr Nat.prime_two hr.two_le hrm
  have hkp : 0 < k := by
    by_contra! hz
    obtain rfl : k=0 := by omega
    simpa [hodd] using h2m
  have htodd : Odd t := by
    rcases Nat.even_or_odd t with ⟨w,hw⟩ | hh
    · exfalso
      have hw' : t = 2*w := by omega
      rcases Nat.prime_three.dvd_mul.mp h3 with h|h
      · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
      · rw [hw'] at h
        have := even_two_residue w
        omega
    · exact hh
  have hsmall : t < 4 := by
    by_contra! hh
    exact no_odd_power_neighbour hh htodd hc
  obtain ⟨w,hw⟩ := htodd
  exact ⟨hkp,by omega⟩

lemma two_three_product {k v : ℕ} (hk : 0 < k) (hv : 0 < v) :
    PrimeComplete (2^k*3^v) := by
  have h2p : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤k by omega)
  have h3p : 3 ≤ 3^v := by simpa using Nat.pow_le_pow_right (show 0<3 by decide) (show 1≤v by omega)
  refine ⟨by nlinarith, ?_⟩
  intro p q hp hq hqp hpm
  have pp : p=2 ∨ p=3 := by
    rcases hp.dvd_mul.mp hpm with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  have hq2 := hq.two_le
  have hq3 : q ≤ 3 := by omega
  rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k≠0)) _
  · exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : v≠0)) _

/-- Exact classification of prime-complete numbers whose binary expansion has
two nonzero digits. -/
theorem two_bit_iff {a b : ℕ} (hab : a < b) :
    PrimeComplete (2^a+2^b) ↔ 0 < a ∧ (b=a+1 ∨ b=a+3) := by
  let t := b-a
  have he : b=a+t := by dsimp [t];omega
  have hx : 2^a+2^b=2^a*(2^t+1) := by rw [he,pow_add]; ring
  constructor
  · intro hc
    rw [hx] at hc
    obtain ⟨ha,ht⟩ := binomial_shape (t:=t) (by omega) hc
    exact ⟨ha, by omega⟩
  · rintro ⟨ha, hh | hh⟩
    · have ht : t=1 := by omega
      rw [hx,ht]
      exact two_three_product (v:=1) ha (by decide)
    · have ht : t=3 := by omega
      rw [hx,ht]
      exact two_three_product (v:=2) ha (by decide)


lemma four_two_residue (k : ℕ) : 2^(4*k+2)%5=4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1)+2=4*k+2+4 by omega, pow_add, Nat.mul_mod, ih]
    decide

lemma mod_five_four {k : ℕ} (h : k%4=2) : 2^k%5=4 := by
  have hm := Nat.mod_add_div k 4
  have H : k=4*(k/4)+2 := by omega
  exact H ▸ four_two_residue (k/4)

lemma odd_factor_three {m s : ℕ} (hc : PrimeComplete m) (h5 : ¬5∣m)
    (hs : 1<s) (ho : ¬2∣s) (hd : s∣m) : 3∣s := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (n:=s) (by omega)
  have hl := hp.two_le
  have hu : p<5 := by
    by_contra! he
    exact h5 (hc.2 p 5 hp (by decide) he (hpd.trans hd))
  interval_cases p <;> first | assumption | contradiction | (exfalso; revert hp; decide)

/-- When t is two modulo four and t is at least four, neither odd factor
of 2^t−1 can introduce a prime larger than three without a factor of five.
Both factors being multiples of three contradicts their difference of two. -/
theorem minus_exclude {k t : ℕ} (ht : 4≤t) (hm : t%4=2) :
    ¬ PrimeComplete (2^k*(2^t-1)) := by
  intro hc
  have H5 := mod_five_four hm
  have hp : 0<2^t := pow_pos (by decide) _
  have h5 : ¬5∣2^k*(2^t-1) := by
    intro hd
    rcases (by decide : Nat.Prime 5).dvd_mul.mp hd with h|h
    · exact (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
    · omega
  let v := t/2
  have he : t = v+v := by dsimp [v];omega
  have hv : 2 ≤ v := by omega
  let x : ℕ := 2^v
  have hx : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0<2) hv
  have two : 2 ∣ x := dvd_pow_self 2 (by omega : v≠0)
  have hg : 2^t-1=(x-1)*(x+1) := by
    have e : 2^t=x*x := by rw [he,pow_add]
    have h1 := Nat.sub_add_cancel (by omega : 1≤x)
    have h2 := Nat.sub_add_cancel (by omega : 1≤2^t)
    nlinarith
  have hd : 2^t-1 ∣ 2^k*(2^t-1) := dvd_mul_left _ _
  have hsmall : x-1 ∣ 2^t-1 := hg ▸ dvd_mul_right _ _
  have hlarge : x+1 ∣ 2^t-1 := hg ▸ dvd_mul_left _ _
  have h1 := odd_factor_three hc h5 (s:=x-1) (by omega) (by omega) (hsmall.trans hd)
  have h2 := odd_factor_three hc h5 (s:=x+1) (by omega) (by omega) (hlarge.trans hd)
  omega

lemma minus_near {m a b : ℕ} (hal : b+4≤a) (hm : (a-b)%4=2)
    (he : m+2^b=2^a) (hc : PrimeComplete m) : False := by
  let t := a-b
  have ha : a=b+t := by dsimp [t];omega
  have hp : 0<2^t := pow_pos (by decide) _
  have hh : m=2^b*(2^t-1) := by
    rw [ha,pow_add] at he
    have ht := Nat.sub_add_cancel (by omega : 1≤2^t)
    rw [← ht, Nat.mul_add, Nat.mul_one] at he
    exact Nat.add_right_cancel he
  exact minus_exclude (by omega : 4≤t) hm (hh ▸ hc)


-- These gap bounds, divisibility alternatives and uniqueness of powers of two
-- follow @xstreck1's proof in lefttosolve2/open-math-agents PR 222068.
theorem fiber_bounds {q m r : ℕ} (hm : m ∈ fiber q) (hr : r.Prime) (hqr : q < r) :
    q < m ∧ m ≤ r := by
  obtain ⟨hm2, _, hprev⟩ := hm
  let S : Set ℕ := {p | p.Prime ∧ p < m}
  have eq : sSup S = q := hprev
  have bounded : BddAbove S := ⟨m, fun p hp => hp.2.le⟩
  have nonempty : S.Nonempty := ⟨2, Nat.prime_two,hm2⟩
  have lower : q ≤ m - 1 := eq ▸ csSup_le nonempty (fun p hp => by
    have := hp.2
    omega)
  refine ⟨by omega, ?_⟩
  by_contra! h
  have hh : r ≤ sSup S := le_csSup bounded (show r ∈ S from ⟨hr,h⟩)
  omega

theorem incomparable {q x y : ℕ} (hq : q.Prime) (hx : x ∈ fiber q)
    (hy : y ∈ fiber q) (hxy : x < y) : ¬ x ∣ y := by
  obtain ⟨r, hr, hqr, hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have ⟨hqx, _⟩ := fiber_bounds hx hr hqr
  have ⟨_, hyr⟩ := fiber_bounds hy hr hqr
  rintro ⟨k, rfl⟩
  have : 1 < k := by
    by_contra! hk
    have := Nat.mul_le_mul_left x hk
    omega
  have := Nat.mul_le_mul_left x (show 2 ≤ k by omega)
  omega

theorem power_two_or_six {m : ℕ} (hm : PrimeComplete m) :
    (∃ k : ℕ, m = 2 ^ k) ∨ 6 ∣ m := by
  obtain ⟨hm1, hc⟩ := hm
  have h2 := hc m.minFac 2 (Nat.minFac_prime (by omega)) Nat.prime_two
    (Nat.minFac_prime (by omega : m ≠ 1)).two_le (Nat.minFac_dvd m)
  by_cases h3 : 3 ∣ m
  · exact Or.inr ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3)
  left
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp hd
  have := hp.two_le
  by_contra hne
  exact h3 (hc p 3 hp Nat.prime_three (by omega) hd)

theorem powers_unique {q x y : ℕ} (hq : q.Prime) (hx : x ∈ fiber q)
    (hy : y ∈ fiber q) (hxp : ∃ k : ℕ, x = 2 ^ k) (hyp : ∃ k : ℕ, y = 2 ^ k) :
    x = y := by
  obtain ⟨i,rfl⟩ := hxp
  obtain ⟨j,rfl⟩ := hyp
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (incomparable hq hx hy (Nat.pow_lt_pow_right (by decide) hij)
      (pow_dvd_pow _ hij.le))
  · rfl
  · exact False.elim (incomparable hq hy hx (Nat.pow_lt_pow_right (by decide) hji)
      (pow_dvd_pow _ hji.le))


lemma odd_mod_primes {p : ℕ} (hp : p.Prime) (h : 3 < p) : ¬ 2 ∣ p ∧ ¬ 3 ∣ p := by
  constructor
  · intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  · intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega

set_option maxHeartbeats 1400000 in
/-- If a short prime gap contains two multiples of six, the only possible
third even member is two or four places below the larger multiple. -/
lemma short_positions {q r x y z : ℕ} (hq3 : 3 < q) (hq : q.Prime) (hr : r.Prime)
    (hqr : q < r) (hw : r ≤ q+12) (hx : q<x ∧ x≤r) (hy : q<y ∧ y≤r) (hz : q<z ∧ z≤r)
    (hxy : x < y) (hzx : z≠x) (hzy : z≠y) (hdx : 6 ∣ x) (hdy : 6 ∣ y) (hdz : 2 ∣ z) :
    x=z+2 ∨ x=z+4 ∨ y=z+2 ∨ y=z+4 ∨
      (z=y+2 ∧ z=x+8) ∨ (z=y+4 ∧ r=z+1) := by
  obtain ⟨hq2,hqmod⟩ := odd_mod_primes hq hq3
  obtain ⟨hr2,hrmod⟩ := odd_mod_primes hr (by omega)
  have rem := Nat.mod_add_div q 6
  have lim := Nat.mod_lt q (by decide : 0 < 6)
  have span : r-q ≤ 12 := by omega
  interval_cases hh : q%6 <;> interval_cases hj : r-q <;> omega

lemma six_outside {q : ℕ} (hq : q.Prime) (hb : q ≤ 64) : ∃ r : ℕ, r.Prime ∧ q<r ∧ r≤q+6 := by
  have chk : ∀ i : Fin 65, Nat.Prime i.val →
      (Finset.Icc (i.val+1) (i.val+6)).Nonempty ∧
      ∃ j ∈ Finset.Icc (i.val+1) (i.val+6), Nat.Prime j := by decide +kernel
  obtain ⟨j,hj,hp⟩ := (chk ⟨q,by omega⟩ hq).2
  exact ⟨j,hp,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩

lemma forbid {q r x y z : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q<r) (hw : r≤q+12)
    (hx : x∈fiber q) (hy : y∈fiber q) (hz : z∈fiber q) (hxy : x≠y)
    (hzx : z≠x) (hzy : z≠y) (hdx : 6∣x) (hdy : 6∣y) (hpz : ∃ k : ℕ, z=2^k) : False := by
  have sx := fiber_bounds hx hr hqr
  have sy := fiber_bounds hy hr hqr
  have sz := fiber_bounds hz hr hqr
  by_cases small : q≤64
  · obtain ⟨s,hs,hqs,hb⟩ := six_outside hq small
    have b1 := fiber_bounds hx hs hqs
    have b2 := fiber_bounds hy hs hqs
    omega
  obtain ⟨k,hk⟩ := hpz
  have high : 6<k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    change 2^k ≤ 64 at this
    omega
  have hzd : 2∣z := hk ▸ dvd_pow_self 2 (by omega : k≠0)
  have bad {u : ℕ} (hc : PrimeComplete u) (hu : u=z+2 ∨ u=z+4) : False := by
    rcases hu with h|h
    · have h1 : u=2^1+2^k := by omega
      rw [h1] at hc
      obtain ⟨_, hh⟩ := (two_bit_iff (a:=1) (by omega : 1<k)).mp hc
      omega
    · have h1 : u=2^2+2^k := by omega
      rw [h1] at hc
      obtain ⟨_, hh⟩ := (two_bit_iff (a:=2) (by omega : 2<k)).mp hc
      omega
  have exclude {u v : ℕ} (huc : PrimeComplete u) (hvc : PrimeComplete v)
      (hu6 : 6∣u) (hv6 : 6∣v) (ps : u=z+2 ∨ u=z+4 ∨ v=z+2 ∨ v=z+4 ∨
        (z=v+2 ∧ z=u+8) ∨ (z=v+4 ∧ r=z+1)) : False := by
    rcases ps with h|h|h|h|⟨h1,h2⟩|⟨h1,h2⟩
    · exact bad huc (Or.inl h)
    · exact bad huc (Or.inr h)
    · exact bad hvc (Or.inl h)
    · exact bad hvc (Or.inr h)
    · have ho : Odd k := by
        rcases Nat.even_or_odd k with ⟨w,hw'⟩|ho
        · exfalso
          have keq : k=2*w := by omega
          have residue := even_two_residue w
          rw [←keq] at residue
          omega
        · exact ho
      obtain ⟨w,hw'⟩ := ho
      by_cases h : k%4=3
      · exact minus_near (a:=k) (b:=1) (by omega) (by omega) (by omega) hvc
      · exact minus_near (a:=k) (b:=3) (by omega) (by omega) (by omega) huc
    · have ke : Even k := by
        rcases Nat.even_or_odd k with he|⟨w,hw'⟩
        · exact he
        · exfalso
          have keq : k=2*w+1 := by omega
          have res : 2^k%3=2 := by
            rw [keq,pow_succ,Nat.mul_mod, even_two_residue]
          omega
      obtain ⟨w,hw'⟩ := ke
      by_cases h : k%4=0
      · exact minus_near (a:=k) (b:=2) (by omega) (by omega) (by omega) hvc
      · have res := mod_five_four (k:=k) (by omega)
        have hr5 : 5∣r := by omega
        have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hr).mp hr5
        omega
  rcases lt_or_gt_of_ne hxy with h|h
  · exact exclude hx.2.1 hy.2.1 hdx hdy
      (short_positions (by omega) hq hr hqr hw sx sy sz h hzx hzy hdx hdy hzd)
  · exact exclude hy.2.1 hx.2.1 hdy hdx
      (short_positions (by omega) hq hr hqr hw sy sx sz h hzy hzx hdy hdx hzd)

theorem no_short_triple {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q<r)
    (hw : r≤q+12) : (fiber q).ncard ≤ 2 := by
  have fin : (fiber q).Finite := (Set.finite_Iic r).subset fun _ h => (fiber_bounds h hr hqr).2
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff fin).mp h
  have qa := fiber_bounds ha hr hqr
  have qb := fiber_bounds hb hr hqr
  have qc := fiber_bounds hc hr hqr
  rcases power_two_or_six ha.2.1 with hpa|hsa <;>
    rcases power_two_or_six hb.2.1 with hpb|hsb <;>
    rcases power_two_or_six hc.2.1 with hpc|hsc
  all_goals first
    | exact hab (powers_unique hq ha hb hpa hpb)
    | exact hac (powers_unique hq ha hc hpa hpc)
    | exact hbc (powers_unique hq hb hc hpb hpc)
    | exact forbid hq hr hqr hw ha hb hc hab (Ne.symm hac) (Ne.symm hbc) hsa hsb hpc
    | exact forbid hq hr hqr hw ha hc hb hac (Ne.symm hab) hbc hsa hsc hpb
    | exact forbid hq hr hqr hw hb hc ha hbc hab hac hsb hsc hpa
    | omega
end OMA.FiberGap

theorem OMA.solution : OMA.R_oeis_a394258_R1_H1_R2.H1 := by
  intro q r hq hr hqr hw
  exact OMA.FiberGap.no_short_triple hq hr hqr hw
