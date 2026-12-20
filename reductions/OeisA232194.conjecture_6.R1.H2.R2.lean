import OMAReductions.R_OeisA232194_conjecture_6_R1
import Mathlib

-- Credit: @William7743
/-
Sun's conjecture (iv) in A232194, open tail from @prathameshnium.
Use the full von Mangoldt weight of F(q) = n*q^2+1 for prime n-q.

The square gap uses the Pell determinant idea from @HBreitkreutz
(PR #182180, sibling R1). Here the split at q^2 = n costs at most
log(n^3) in total. For all remaining composite prime powers, charge
log r to the base r. H1, proved by odd_unique, shows there is no
multiplicity loss even between different odd exponents. The test
for charged bases in H2 ignores whether (r^e-1)/n is a square.

Theorem threshold_bound gives a size estimate independent of searching
for powers. For cubes, partition twice by divisors of n. In each final
class, any two roots x and y satisfy 9*x = 9*y modulo n. All higher
odd exponents use bases below the fifth root of n^3. Thus the threshold
is at most (3 + 9*tau(n)^2 + B)*log n whenever B^5 >= n^3.

H2 is an open sufficient estimate. An integer product comparison for
1001 through 10000 is numerical evidence only.
-/

namespace OMA.R_OeisA232194_conjecture_6_R1_H2_R2
open Finset ArithmeticFunction
open scoped Classical

/-- A base cannot occur twice among the odd powers congruent to 1
modulo n strictly between 1 and n cubed. -/
def H1 : Prop :=
  ∀ n r i j : ℕ, 1 < n → 1 < r → Odd i → Odd j →
    r^i ≡ 1 [MOD n] → r^j ≡ 1 [MOD n] → r^i < n^3 → r^j < n^3 → i = j

/-- An open lower bound on a sum over prime complementary summands.
The error set uses only the modulus and size, with no square test on
the quotient and no primality requirement on the complement. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let R := (Ico 2 n).filter fun r => r.Prime ∧
      ∃ e : ℕ, 3 ≤ e ∧ Odd e ∧ r^e ≡ 1 [MOD n] ∧ r^e < n^3
    Real.log ((n^3 : ℕ) : ℝ) + (∑ r ∈ R, Real.log (r : ℝ)) <
      ∑ q ∈ Ico 1 n with (n-q).Prime, Λ (n*q^2+1)

theorem large_power {n r e : ℕ} (hn : 1 < n) (hr : 1 < r) (he : 0 < e)
    (h : r^e ≡ 1 [MOD n]) : n ≤ r^e := by
  by_contra! hlt
  have h1 := h.eq_of_lt_of_lt hlt hn
  exact (one_lt_pow₀ hr he.ne').ne' h1

theorem gap_power {n r i j : ℕ} (h : i ≤ j)
    (hi : r^i ≡ 1 [MOD n]) (hj : r^j ≡ 1 [MOD n]) : r^(j-i) ≡ 1 [MOD n] := by
  have h' := hi.mul_right (r^(j-i))
  rw [← pow_add, Nat.add_sub_of_le h, one_mul] at h'
  exact h'.symm.trans hj

theorem odd_unique : H1 := by
  intro n r i j hn hr hi hj ei ej bi bj
  wlog lt : i ≤ j generalizing i j
  · exact (this j i hj hi ej ei bj bi (by omega)).symm
  by_contra ne
  have gi := large_power hn hr hi.pos ei
  have gap := large_power hn hr (show 0 < j-i by omega) (gap_power lt ei ej)
  have twice : r^(i+i) ≡ 1 [MOD n] := by simpa only [pow_add, one_mul] using ei.mul ei
  have diff : j ≠ i+i := by obtain ⟨w,hw⟩ := hj; omega
  apply bj.not_ge
  rcases lt_or_gt_of_ne diff with h | h
  · have small := large_power hn hr (show 0 < i+i-j by omega) (gap_power h.le ej twice)
    calc
      n^3 = n*n*n := by ring
      _ ≤ r^(j-i)*r^(j-i)*r^(i+i-j) := Nat.mul_le_mul (Nat.mul_le_mul gap gap) small
      _ = r^j := by rw [← pow_add, ← pow_add]; congr 1; omega
  · have rest := large_power hn hr (show 0 < j-(i+i) by omega) (gap_power h.le twice ej)
    calc
      n^3 = n*n*n := by ring
      _ ≤ r^i*r^i*r^(j-(i+i)) := Nat.mul_le_mul (Nat.mul_le_mul gi gi) rest
      _ = r^j := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le h.le]

theorem value_lt {n q : ℕ} (hn : 1 < n) (hq : q < n) : n*q^2+1 < n^3 := by
  have h := Nat.mul_le_mul_left n (show q^2+1 ≤ n^2 from Nat.pow_lt_pow_left hq (by decide))
  nlinarith only [h, hn]

theorem square_gap {n u v : ℕ} (hu : 0 < u) (huv : u < v)
    (a : IsSquare (n*u^2+1)) (b : IsSquare (n*v^2+1)) : n*u^2 < v^2 := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have e : (x*v)^2+u^2 = (y*u)^2+v^2 := by
    nlinarith only [congrArg (· * v^2) hx, congrArg (· * u^2) hy]
  have lt : y*u < x*v := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by nlinarith only [e, Nat.pow_lt_pow_left huv (by decide : 2 ≠ 0)])
  have le : x*v ≤ v*v := by
    nlinarith only [e, Nat.mul_le_mul_left (x*v) lt, Nat.mul_le_mul_left (y*u) lt,
      Nat.zero_le (u^2)]
  have xv : x ≤ v := le_of_mul_le_mul_right le (hu.trans huv)
  nlinarith only [hx, Nat.pow_le_pow_left xv 2]

theorem square_count {n : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, 0 < q ∧ q < n ∧ IsSquare (n*q^2+1)) : S.card ≤ 2 := by
  let f := fun q : ℕ => decide (q^2 ≤ n)
  have sep {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (lt : u < v) : f u ≠ f v := by
    obtain ⟨a,_,b⟩ := hs u hu
    obtain ⟨_,c,d⟩ := hs v hv
    have gap := square_gap a lt b d
    have vn : n < v^2 := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right n (pow_pos a 2)) gap
    have un : u^2 ≤ n := by
      by_contra! h
      have g := Nat.mul_le_mul_left n h.le
      nlinarith only [gap, g, Nat.pow_lt_pow_left c (by decide : 2 ≠ 0)]
    simp [f, un, vn.not_ge]
  have inj : Set.InjOn f ↑S := by
    intro u hu v hv e
    rcases lt_trichotomy u v with h | h | h
    · exact absurd e (sep hu hv h)
    · exact h
    · exact absurd e.symm (sep hv hu h)
  simpa using card_le_card_of_injOn (t := (univ : Finset Bool)) f
    (fun _ _ => mem_univ _) inj

theorem square_mass {n : ℕ} (hn : 1 < n) {S : Finset ℕ}
    (hs : ∀ q ∈ S, 0 < q ∧ q < n ∧ IsSquare (n*q^2+1) ∧ ¬ (n*q^2+1).Prime) :
    (∑ q ∈ S, Λ (n*q^2+1)) ≤ Real.log ((n^3 : ℕ) : ℝ) := by
  have c := square_count (n := n) (S := S) (fun q h =>
    ⟨(hs q h).1,(hs q h).2.1,(hs q h).2.2.1⟩)
  have pos : 0 ≤ Real.log ((n^3 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n^3 from pow_pos (by omega : 0 < n) 3))
  have z : (∑ q ∈ S, 2 * Λ (n*q^2+1)) ≤ ∑ _q ∈ S, Real.log ((n^3 : ℕ) : ℝ) := by
    apply sum_le_sum
    intro q h
    obtain ⟨_,hu,_,bad⟩ := hs q h
    by_cases w : IsPrimePow (n*q^2+1)
    · obtain ⟨r,k,hr,hk,e⟩ := (isPrimePow_nat_iff _).mp w
      have h2 : 2 ≤ k := by
        by_contra! g
        rw [show k = 1 by omega, pow_one] at e
        exact bad (e ▸ hr)
      have m := (Nat.pow_le_pow_right hr.pos h2).trans (e.le.trans (value_lt hn hu).le)
      rw [← e, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hr]
      have log := Real.log_le_log (by exact_mod_cast pow_pos hr.pos 2 : (0:ℝ) < ((r^2 : ℕ) : ℝ))
        (show ((r^2 : ℕ) : ℝ) ≤ ((n^3 : ℕ) : ℝ) by exact_mod_cast m)
      rwa [Nat.cast_pow r, Real.log_pow, Nat.cast_ofNat] at log
    · simpa only [vonMangoldt_apply, if_neg w, mul_zero] using pos
  rw [← mul_sum, sum_const, nsmul_eq_mul] at z
  have z' := z.trans (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 2 by exact_mod_cast c) pos)
  linarith

theorem split_factor {n a b : ℕ} (hn : 0 < n) (hab : n ∣ a*b) :
    n / n.gcd a ∣ b := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.cancel_left_div_gcd (c := a) hn
  rw [mul_zero]
  exact hab.modEq_zero_nat

theorem combine_factors {g h x : ℕ} (hg : g ∣ x) (hh : h ∣ x)
    (small : g.gcd h ∣ 3) : g*h ∣ 3*x := by
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul small (Nat.lcm_dvd hg hh)

theorem first_split {n r g h : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (e : r^3 ≡ 1 [MOD n]) (eg : n.gcd (r-1) = g) (eh : h = n/g) :
    1 ≡ r [MOD g] ∧ h ∣ r^2+r+1 ∧ g.gcd h ∣ 3 := by
  have a : 1 ≡ r [MOD g] := Nat.modEq_of_dvd' hr (eg ▸ Nat.gcd_dvd_right n (r-1))
  have b : h ∣ r^2+r+1 := by
    have prod : (r-1)*(r^2+r+1) = r^3-1 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [Nat.add_sub_cancel_left, Nat.eq_sub_of_add_eq (by ring : i*((1+i)^2+(1+i)+1)+1 = (1+i)^3)]
    rw [eh, ← eg]
    exact split_factor hn (prod.symm ▸ e.symm.dvd')
  refine ⟨a,b,?_⟩
  have u := a.of_dvd (Nat.gcd_dvd_left g h)
  have v := (Nat.gcd_dvd_right g h).trans b
  exact Nat.modEq_zero_iff_dvd.mp ((((u.pow 2).add u).add_right 1).trans v.modEq_zero_nat)

theorem second_split {h s r d : ℕ} (hh : 0 < h) (hs : h ∣ s^2+s+1)
    (hr : h ∣ r^2+r+1) (le : s ≤ r) (ed : h.gcd (r-s) = d) :
    s ≡ r [MOD d] ∧ h/d ∣ r+s+1 ∧ d.gcd (h/d) ∣ 3 := by
  have a : s ≡ r [MOD d] := Nat.modEq_of_dvd' le (ed ▸ Nat.gcd_dvd_right h (r-s))
  have b : h/d ∣ r+s+1 := by
    rw [← ed]
    apply split_factor hh
    have eq : (r-s)*(r+s+1) + (s^2+s+1) = r^2+r+1 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [Nat.add_sub_cancel_left]; ring
    exact (Nat.dvd_add_iff_left hs).mpr (by rw [eq]; exact hr)
  refine ⟨a,b,?_⟩
  let w := d.gcd (h/d)
  have t : w ∣ 2*r+1 := by
    have z := a.of_dvd (Nat.gcd_dvd_left d (h/d))
    rw [two_mul]
    exact Nat.modEq_zero_iff_dvd.mp (((z.symm.add_left r).add_right 1).trans
      ((Nat.gcd_dvd_right d (h/d)).trans b).modEq_zero_nat)
  have v : w ∣ 4*(r^2+r+1) :=
    dvd_mul_of_dvd_right ((Nat.gcd_dvd_right d (h/d)).trans ((Nat.div_dvd_of_dvd
      (ed ▸ Nat.gcd_dvd_left h (r-s))).trans hr)) _
  rw [show 4*(r^2+r+1) = 3+(2*r+1)*(2*r+1) by ring] at v
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left t (2*r+1))).mpr v

theorem cube_count {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hs : ∀ r ∈ S, 1 ≤ r ∧ r < n ∧ r^3 ≡ 1 [MOD n]) :
    S.card ≤ 9 * n.divisors.card ^ 2 := by
  let G (r : ℕ) := n.gcd (r-1)
  rw [sq, ← mul_assoc]
  apply card_le_mul_card_image_of_maps_to (f := G) (t := n.divisors)
    (fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hn.ne'⟩)
  intro g hg
  have gn := (Nat.mem_divisors.mp hg).1
  let h := n / g
  have gh : g*h = n := Nat.mul_div_cancel' gn
  have hp : 0 < h := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd gn) hn
  let T := S.filter fun r => G r = g
  change T.card ≤ _
  by_cases ht : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ht]
  let s := T.min' ht
  have first (r : ℕ) (hr : r ∈ T) := first_split hn (hs r (mem_filter.mp hr).1).1
    (hs r (mem_filter.mp hr).1).2.2 (mem_filter.mp hr).2 (rfl : h = n/g)
  have fs := first s (min'_mem T ht)
  let D (r : ℕ) := h.gcd (r-s)
  apply card_le_mul_card_image_of_maps_to (f := D) (t := n.divisors)
    (fun r _ => Nat.mem_divisors.mpr
      ⟨(Nat.gcd_dvd_left h _).trans (Nat.div_dvd_of_dvd gn),hn.ne'⟩)
  intro d _
  let U := T.filter fun r => D r = d
  have second (r : ℕ) (hr : r ∈ U) := second_split hp fs.2.1
    (first r (mem_filter.mp hr).1).2.1 (min'_le _ _ (mem_filter.mp hr).1) (mem_filter.mp hr).2
  have same (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) (xy : x ≤ y) :
      9*x ≡ 9*y [MOD n] := by
    have fx := first x (mem_filter.mp hx).1
    have fy := first y (mem_filter.mp hy).1
    have u := second x hx
    have v := second y hy
    have dg : g ∣ y-x := (fx.1.symm.trans fy.1).dvd'
    have dd : d ∣ y-x := (u.1.symm.trans v.1).dvd'
    have dl : h/d ∣ y-x := by
      have con := u.2.1.modEq_zero_nat.trans v.2.1.zero_modEq_nat
      exact ((con.add_right_cancel' 1).add_right_cancel' s).dvd'
    have dh := combine_factors dd dl u.2.2
    have dh' : d ∣ h := (mem_filter.mp hx).2 ▸ Nat.gcd_dvd_left h (x-s)
    rw [Nat.mul_div_cancel' dh'] at dh
    have all := combine_factors (dvd_mul_of_dvd_right dg 3) dh fx.2.2
    rw [gh, ← mul_assoc] at all
    apply Nat.modEq_of_dvd' (Nat.mul_le_mul_left 9 xy)
    rw [← Nat.mul_sub]
    exact all
  have inj : Set.InjOn (fun x => 9*x/n) ↑U := by
    intro x hx y hy eq
    have md : 9*x ≡ 9*y [MOD n] := (le_total x y).elim (same x hx y hy)
      (fun hyx => (same y hy x hx hyx).symm)
    change 9*x/n = 9*y/n at eq
    have z := Nat.div_add_mod (9*x) n
    rw [eq, show 9*x%n = 9*y%n from md, Nat.div_add_mod] at z
    omega
  rw [← card_range 9]
  refine card_le_card_of_injOn (fun x => 9*x/n) (fun r hr => mem_range.mpr ?_) inj
  exact (Nat.div_lt_iff_lt_mul hn).mpr
    (Nat.mul_lt_mul_of_pos_left (hs r (mem_filter.mp (mem_filter.mp hr).1).1).2.1 (by decide))

theorem threshold_bound {n B : ℕ} (hn : 1 < n) (hb : n^3 ≤ B^5) :
    let R := (Ico 2 n).filter fun r => r.Prime ∧
      ∃ e : ℕ, 3 ≤ e ∧ Odd e ∧ r^e ≡ 1 [MOD n] ∧ r^e < n^3
    R.card ≤ 9 * n.divisors.card ^ 2 + B ∧
    Real.log ((n^3 : ℕ) : ℝ) + (∑ r ∈ R, Real.log (r : ℝ)) ≤
      (3 + ((9 * n.divisors.card ^ 2 + B : ℕ) : ℝ)) * Real.log (n : ℝ) := by
  intro R
  let C := R.filter fun r => r^3 ≡ 1 [MOD n]
  have cubes := cube_count (n := n) (S := C) (by omega) (by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    obtain ⟨c,d⟩ := mem_Ico.mp (mem_filter.mp a).1
    exact ⟨by omega,d,b⟩)
  have sub : R ⊆ C ∪ range B := by
    intro r hr
    obtain ⟨_,hp,e,low,odd,con,bound⟩ := mem_filter.mp hr
    by_cases h : e = 3
    · subst e
      exact mem_union_left _ (mem_filter.mpr ⟨hr,con⟩)
    · have he : 5 ≤ e := by obtain ⟨i,hi⟩ := odd; omega
      have t := (Nat.pow_le_pow_right hp.pos he).trans_lt (bound.trans_le hb)
      exact mem_union_right _ (mem_range.mpr ((Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp t))
  have size := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add cubes (card_range B).le))
  refine ⟨size,?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, add_mul]
  apply add_le_add_right
  calc
    (∑ r ∈ R, Real.log (r : ℝ)) ≤ ∑ _r ∈ R, Real.log (n : ℝ) := by
      apply sum_le_sum
      intro r hr
      have hi := mem_Ico.mp (mem_filter.mp hr).1
      exact Real.log_le_log (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast hi.2.le)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size)
        (Real.log_nonneg (by exact_mod_cast hn.le))

theorem odd_mass (unique : H1) {n : ℕ} (hn : 1 < n) {S : Finset ℕ}
    (hs : ∀ q ∈ S, q < n ∧ ¬ IsSquare (n*q^2+1) ∧
      ¬ (n*q^2+1).Prime ∧ IsPrimePow (n*q^2+1)) :
    let R := (Ico 2 n).filter fun r => r.Prime ∧
      ∃ e : ℕ, 3 ≤ e ∧ Odd e ∧ r^e ≡ 1 [MOD n] ∧ r^e < n^3
    (∑ q ∈ S, Λ (n*q^2+1)) ≤ ∑ r ∈ R, Real.log (r : ℝ) := by
  intro R
  let f := fun q : ℕ => (n*q^2+1).minFac
  have rep (q : ℕ) (h : q ∈ S) : f q ∈ R ∧ ∃ k : ℕ, Odd k ∧ f q ^ k = n*q^2+1 := by
    obtain ⟨lt,ns,np,hp⟩ := hs q h
    obtain ⟨r,k,hr,hk,e⟩ := (isPrimePow_nat_iff _).mp hp
    have odd : Odd k := by
      rcases Nat.even_or_odd k with ⟨w,hw⟩ | ho
      · rw [hw, pow_add] at e
        exact (ns ⟨r^w,e.symm⟩).elim
      · exact ho
    have k3 : 3 ≤ k := by
      by_contra! low
      rw [show k = 1 by obtain ⟨w,hw⟩ := odd; omega, pow_one] at e
      exact np (e ▸ hr)
    have fr : f q = r := by unfold f; rw [← e, hr.pow_minFac hk.ne']
    rw [fr]
    have bound := e.trans_lt (value_lt hn lt)
    have rn := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      ((Nat.pow_le_pow_right hr.pos k3).trans_lt bound)
    exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hr.two_le,rn⟩,hr,k,k3,odd,
      by rw [e]; exact Nat.ModEq.modulus_mul_add, bound⟩, k, odd, e⟩
  have inj : Set.InjOn f ↑S := by
    intro u hu v hv eq
    obtain ⟨hru,i,hi,ei⟩ := rep u hu
    obtain ⟨_,j,hj,ej⟩ := rep v hv
    rw [← eq] at ej
    have h : i = j := unique n (f u) i j hn (mem_filter.mp hru).2.1.one_lt hi hj
      (by rw [ei]; exact Nat.ModEq.modulus_mul_add)
      (by rw [ej]; exact Nat.ModEq.modulus_mul_add)
      (ei.trans_lt (value_lt hn (hs u hu).1)) (ej.trans_lt (value_lt hn (hs v hv).1))
    rw [h] at ei
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) (Nat.eq_of_mul_eq_mul_left
      (by omega : 0 < n) (Nat.add_right_cancel (ei.symm.trans ej)))
  calc
    (∑ q ∈ S, Λ (n*q^2+1)) = ∑ r ∈ S.image f, Real.log (r : ℝ) := by
      rw [sum_image inj]
      exact sum_congr rfl fun q h => by
        rw [vonMangoldt_apply, if_pos (hs q h).2.2.2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
        exact (rep q hq).1
      · intro r hr _
        exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hr).2.1.one_lt.le)

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_6_R1.H2 := by
  intro unique low n hn
  have hn' : 1 < n := by omega
  let S := (Ico 1 n).filter fun q => (n-q).Prime
  let U := S.filter fun q => IsSquare (n*q^2+1)
  let V := S.filter fun q => ¬ IsSquare (n*q^2+1) ∧ IsPrimePow (n*q^2+1)
  by_contra fail
  have mem (q : ℕ) (h : q ∈ S) := mem_Ico.mp (mem_filter.mp h).1
  have bad (q : ℕ) (h : q ∈ S) : ¬ (n*q^2+1).Prime := fun he =>
    fail ⟨n-q,q,(mem q h).1,Nat.sub_add_cancel (mem q h).2.le,(mem_filter.mp h).2,he⟩
  have sq := square_mass hn' (S := U) (by
    intro q h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact ⟨(mem q a).1,(mem q a).2,b,bad q a⟩)
  have odd := odd_mass unique hn' (S := V) (by
    intro q h
    obtain ⟨a,b,c⟩ := mem_filter.mp h
    exact ⟨(mem q a).2,b,bad q a,c⟩)
  apply not_lt_of_ge _ (low n hn)
  refine le_trans ?_ (add_le_add sq odd)
  have dis : Disjoint U V := disjoint_left.mpr fun _ hu hv =>
    (mem_filter.mp hv).2.1 (mem_filter.mp hu).2
  rw [← sum_union dis]
  apply le_of_eq
  symm
  apply sum_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  intro q h hnq
  by_contra he
  apply hnq
  by_cases hs : IsSquare (n*q^2+1)
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hs⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h,hs,vonMangoldt_ne_zero_iff.mp he⟩)

end OMA.R_OeisA232194_conjecture_6_R1_H2_R2

